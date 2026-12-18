/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Model.Inductive.RecRows
meta import Model.ProofParts

/-!
# Recursor telescope builders

The renaming and context-equivalence lemmas transport readings from a small telescope to the
recursor prefix. The builders restore parameters, indices, the major premise, motives, constructor
fields and recursive hypotheses for both primary and auxiliary members of `blockOf P b syn bev`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (head_map_trans CtxEquivNoRec ctx_lam_wkClosed_apps_beta_R)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  FormerEv EntryEv ExitEv CtorEv PubCtorEv CtxEquiv RowFieldExchange posFields
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  teleTake teleAt closedTele sigsPrefix_eq)
open Leap.SessionTheory (ctxEquiv_refl typeEq_map_ctx ctxEquiv_get_eq ctxEquiv_toRight ctxEquiv_toLeft ctxEquiv_wf_right ctxEquiv_wf_left ctxEquiv_symm subst_lift_inst canonicalProjTerm_typing_inv ctxEquiv_trans)

/-! ### 1. Generic `Reads`/`TeleReads` renaming and `CtxEquiv` helpers -/

section ReadsRename

/-- Renaming a `Reads` judgment on a `ClosedAt d` term along an arbitrary `r : Ren a b` via
`LocalTeleSubst` (generalizing `reads_wk_closedAt`). -/
theorem reads_rename_closedAt {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {a b : Nat} (r : Ren a b) {φ₁ : Nat → Option (Var a)} {φ₂ : Nat → Option (Var b)}
    (hφ : ∀ y v, φ₁ y = some v → φ₂ y = some (r v)) :
    ∀ {t : Term} {d m₁ m₂ : Nat}
      {Ξ₁ : LocalContext ζ ps.length (a + d) m₁}
      {Ξ₂ : LocalContext ζ ps.length (b + d) m₂}
      {τ : Subst ζ ps.length m₁ m₂}
      {e : Expr ζ ps.length (a + d)} {T : Expr ζ ps.length m₁},
      t.toOpen.ClosedAt d →
      (E[Ξ₁.toCtx] ⊢ ok) →
      LocalTeleSubst E Ξ₁ Ξ₂
        (fun v : Var (a + d) => .var (Ren.liftN r d v)) τ →
      Reads E .all ρ ps hnd Ξ₁ (fun y => (φ₁ y).map (Fin.castAdd d)) t e →
      (E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) →
      Reads E .all ρ ps hnd Ξ₂ (fun y => (φ₂ y).map (Fin.castAdd d)) t
        (e.rename (Ren.liftN r d)) := by
  have hRenSubst : ∀ {p q : Nat} (ρ' : Ren p q) (x : Expr ζ ps.length p),
      x.subst (fun v => .var (ρ' v)) = x.rename ρ' := fun ρ' x => by
    rw [← Expr.subst_id (e := x.rename ρ'), Expr.rename_subst]; rfl
  have hLiftRen : ∀ (d : Nat),
      (Subst.lift fun v : Var (a + d) =>
        (Expr.var (Ren.liftN r d v) : Expr ζ ps.length (b + d))) =
      (fun v : Var (a + (d + 1)) => .var (Ren.liftN r (d + 1) v)) := by
    intro d; funext v; cases v using Fin.lastCases with
    | last =>
      simp only [Subst.lift_last]
      exact congrArg Expr.var (Fin.ext (by simp [Ren.liftN, Ren.lift]))
    | cast v =>
      simp only [Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.rename.var]
      exact congrArg Expr.var (Fin.ext (by
        simp [Ren.liftN, Ren.lift, Ren.wkFrom, (Ren.liftN r d v).isLt]))
  have hRenLiftCast : ∀ {p q : Nat} (ρ' : Ren p q) (k : Nat) (v : Fin p),
      Ren.liftN ρ' k (v.castAdd k) = (ρ' v).castAdd k := by
    intro p q ρ' k; induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      change (Ren.liftN ρ' k).lift (v.castAdd k).castSucc = _
      rw [Ren.lift_castSucc, ih v]; rfl
  have hRenLiftNat : ∀ {p q : Nat} (ρ' : Ren p q) (k : Nat) (j : Fin k),
      Ren.liftN ρ' k (Fin.natAdd p j) = Fin.natAdd q j := by
    intro p q ρ' k; induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j; cases j using Fin.lastCases with
      | last =>
        have h1 : Fin.natAdd p (Fin.last k) = Fin.last (p + k) := Fin.ext (by simp)
        have h2 : Fin.natAdd q (Fin.last k) = Fin.last (q + k) := Fin.ext (by simp)
        change (Ren.liftN ρ' k).lift (Fin.natAdd p (Fin.last k)) = _
        rw [h1, h2, Ren.lift_last]
      | cast j =>
        have h1 : Fin.natAdd p j.castSucc = (Fin.natAdd p j).castSucc := Fin.ext (by simp)
        change (Ren.liftN ρ' k).lift (Fin.natAdd p j.castSucc) = _
        rw [h1, Ren.lift_castSucc, ih j]; exact Fin.ext (by simp)
  intro t
  induction t with
  | bound i =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T hcl _ _ hrd _
    simp only [Term.toOpen, OpenTermH.ClosedAt] at hcl
    cases hrd with
    | bound hlt =>
      have hv : (⟨a + d - 1 - i, by omega⟩ : Var (a + d)) =
          Fin.natAdd a ⟨d - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
      simp only [Expr.rename.var, hv, hRenLiftNat]
      have hv2 : Fin.natAdd b (⟨d - 1 - i, by omega⟩ : Fin d) =
          ⟨b + d - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
      rw [hv2]
      exact .bound (by omega)
  | free y =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T _ _ _ hrd _
    cases hrd with
    | free hφ₁ =>
      cases hy : φ₁ y with
      | none => simp [hy] at hφ₁
      | some v =>
        simp only [hy, Option.map_some, Option.some.injEq] at hφ₁
        subst hφ₁
        simp only [Expr.rename.var, hRenLiftCast]
        exact .free (by simp [hφ y v hy])
  | sort l =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with | sort hu => exact .sort hu
  | const c us =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | const hls hhd => rw [Expr.wkClosed_rename]; exact .const hls hhd
  | natLit k =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | natLit hl => rw [Expr.wkClosed_rename]; exact .natLit hl
  | strLit s =>
    intro _ _ _ _ _ _ _ _ _ _ _ hrd _
    cases hrd with
    | strLit hl => rw [Expr.wkClosed_rename]; exact .strLit hl
  | app f arg ihf iha =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨hfCl, haCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | app hf ha =>
      obtain ⟨_, _, hfTy, haTy, _⟩ := Defeq.app_inv hty
      exact .app (ihf hfCl hΓ₁ hsub hf hfTy) (iha haCl hΓ₁ hsub ha haTy)
  | lam ty bd iht ihb =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨htCl, hbCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | lam ht hb =>
      rename_i t' b'
      obtain ⟨B₀, hbTy, hEq⟩ := Defeq.lam_inv hty hΓ₁
      have ⟨_, hPiTy⟩ := hEq.right
      have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ =
          (t'.rename (Ren.liftN r d)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.rename (Ren.liftN r d)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, by rw [hRenSubst]; exact htSort2⟩
      rw [hLiftRen, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ₁ y).map (Fin.castAdd d)) =
          (fun y => (φ₁ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ₂ y).map (Fin.castAdd d)) =
          (fun y => (φ₂ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .lam (iht htCl hΓ₁ hsub ht htSort) ?_
      rw [hlift2]
      exact ihb (d := d + 1) (Ξ₁ := Ξ₁.snocVar t') hbCl (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hb hbTy
  | pi ty bd iht ihb =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨htCl, hbCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | pi ht hb =>
      rename_i t' b'
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have hcomm_t : (t'.subst Ξ₁.letSubst).subst τ =
          (t'.rename (Ren.liftN r d)).subst Ξ₂.letSubst := by
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · t') (funext hsub.comm)
      have htSort2 : E[Ξ₂.toCtx] ⊢ (t'.rename (Ren.liftN r d)).subst Ξ₂.letSubst : .sort uD := by
        rw [← hcomm_t]; exact htSort.substitution hsub.ctx_wf
      have hsub' := hsub.snocVar t' ⟨uD, by rw [hRenSubst]; exact htSort2⟩
      rw [hLiftRen, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ₁ y).map (Fin.castAdd d)) =
          (fun y => (φ₁ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ₂ y).map (Fin.castAdd d)) =
          (fun y => (φ₂ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .pi (iht htCl hΓ₁ hsub ht htSort) ?_
      rw [hlift2]
      exact ihb (d := d + 1) (Ξ₁ := Ξ₁.snocVar t') hbCl (hΓ₁.snoc ⟨uD, htSort⟩) hsub' hb hbSort
  | letE ty v bd iht ihv ihb =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T ⟨htCl, hvCl, hbCl⟩ hΓ₁ hsub hrd hty
    cases hrd with
    | letE ht hv hb =>
      rename_i t' v' b'
      obtain ⟨ret, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ₁
      have hbSub : E[Ξ₁.toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : ret := by
        simpa [LocalContext.letSubst, subst_lift_inst] using hbInst
      have hsub' := hsub.snocLet t' v'
      rw [hLiftRen, hRenSubst, hRenSubst] at hsub'
      have hlift1 : liftFree (fun y => (φ₁ y).map (Fin.castAdd d)) =
          (fun y => (φ₁ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      have hlift2 : liftFree (fun y => (φ₂ y).map (Fin.castAdd d)) =
          (fun y => (φ₂ y).map (Fin.castAdd (d + 1))) := by
        funext y; simp [liftFree, Option.map_map]; congr 1
      rw [hlift1] at hb
      refine .letE (iht htCl hΓ₁ hsub ht htSort) (ihv hvCl hΓ₁ hsub hv hvTy) ?_
      rw [hlift2]
      exact ihb (d := d + 1) hbCl hΓ₁ hsub' hb hbSub
  | proj o i s ihs =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ e T hsCl hΓ₁ hsub hrd hty
    cases hrd with
    | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
      rw [← hRenSubst, canonicalProjTerm_subst]
      rw [canonicalProjTerm_subst] at hty
      obtain ⟨_, hsTy⟩ := canonicalProjTerm_typing_inv hE hty
      have hsty2 := hsty.substitution hsub.ctx_wf
      have hcomm : ∀ x : Expr ζ ps.length (a + d),
          (x.subst Ξ₁.letSubst).subst τ = (x.rename (Ren.liftN r d)).subst Ξ₂.letSubst := by
        intro x
        rw [Expr.subst_subst, Expr.rename_subst]
        exact congrArg (Expr.subst · x) (funext hsub.comm)
      rw [hcomm s'] at hsty2
      have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim).subst τ =
          .ind η sSort ls (fun p => ((ps_raw p).rename (Ren.liftN r d)).subst Ξ₂.letSubst) hi.elim := by
        simp only [Expr.subst_ind]
        congr 1
        · funext p; exact hcomm (ps_raw p)
        · funext j; exact hi.elim j
      rw [hpsEq] at hsty2
      have hhs := ihs hsCl hΓ₁ hsub hs hsTy
      simpa only [hRenSubst] using
        Reads.proj hco hdec huniq hlt hfi hhs hsty2 (fun _ => trivial) hgp

/-- Direct `LocalTele.ofCtx` specialization of `reads_rename_closedAt` (`d = 0`). -/
theorem reads_rename_ofCtx {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {a b : Nat} (r : Ren a b)
    {Γ₁ : Ctx ζ ps.length 0 a} {Γ₂ : Ctx ζ ps.length 0 b}
    {φ₁ : Nat → Option (Var a)} {φ₂ : Nat → Option (Var b)}
    {t : Term} {e T : Expr ζ ps.length a}
    (hcl : t.toOpen.ClosedAt 0)
    (hΓ₁ : E[Γ₁] ⊢ ok)
    (hr : E[Γ₂] ⊢ (fun v => .var (r v)) ⊣ Γ₁)
    (hφ : ∀ y v, φ₁ y = some v → φ₂ y = some (r v))
    (hrd : Reads E .all ρ ps hnd (LocalContext.ofCtx Γ₁) φ₁ t e)
    (hty : E[Γ₁] ⊢ e : T) :
    Reads E .all ρ ps hnd (LocalContext.ofCtx Γ₂) φ₂ t (e.rename r) := by
  have hsub : LocalTeleSubst E (LocalContext.ofCtx Γ₁) (LocalContext.ofCtx Γ₂)
      (fun v : Var (a + 0) => .var (Ren.liftN r 0 v)) (fun v => .var (r v)) := by
    refine ⟨?_, fun v => ?_⟩
    · simpa [localTele_ofCtx_toCtx] using hr
    · simp only [localTele_ofCtx_letSubst, Ren.liftN]
      rw [Expr.subst_id]; rfl
  have hφ1 : (fun y => (φ₁ y).map (Fin.castAdd 0)) = φ₁ := by
    funext y; cases φ₁ y <;> rfl
  have hφ2 : (fun y => (φ₂ y).map (Fin.castAdd 0)) = φ₂ := by
    funext y; cases φ₂ y <;> rfl
  have h1 := reads_rename_closedAt hE r hφ (d := 0) (Ξ₁ := LocalContext.ofCtx Γ₁)
    (Ξ₂ := LocalContext.ofCtx Γ₂) (τ := fun v => .var (r v))
    hcl (by simpa [localTele_ofCtx_toCtx] using hΓ₁) hsub
    (by rw [hφ1]; exact hrd)
    (by simpa [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] using hty)
  simpa only [hφ2, Ren.liftN] using h1

/-- Identity substitution `fun v => .var v` is well-formed across `CtxEquiv`. -/
theorem ctxEquiv_id_substWF {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} (hEq : CtxEquiv E Γ₁ Γ₂) (hΓ₁ : E[Γ₁] ⊢ ok) :
    E[Γ₂] ⊢ (fun v : Var n => .var v) ⊣ Γ₁ := by
  have hΓ₂ : E[Γ₂] ⊢ ok := ctxEquiv_wf_right hEq hΓ₁
  intro v
  have hv := hΓ₂.var v
  have hget : E[Γ₂] ⊢ Γ₂.get v ≡ Γ₁.get v typ :=
    typeEq_map_ctx (ctxEquiv_toRight hEq) (ctxEquiv_get_eq hEq v).symm
  have hv' := hget.conv hv
  have hid : (Γ₁.get v).subst (fun w => .var w) = Γ₁.get v := Expr.subst_id _
  rwa [hid]

/-- Transport `Reads` across `CtxEquiv` on a `ClosedAt 0` term. -/
theorem reads_of_ctxEquiv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n : Nat} {Γ₁ Γ₂ : Ctx ζ ps.length 0 n} {φ : Nat → Option (Var n)}
    {t : Term} {e T : Expr ζ ps.length n}
    (hcl : t.toOpen.ClosedAt 0) (hEq : CtxEquiv E Γ₁ Γ₂) (hΓ₁ : E[Γ₁] ⊢ ok)
    (hrd : Reads E .all ρ ps hnd (LocalContext.ofCtx Γ₁) φ t e) (hty : E[Γ₁] ⊢ e : T) :
    Reads E .all ρ ps hnd (LocalContext.ofCtx Γ₂) φ t e := by
  have h := reads_rename_ofCtx hE Ren.id hcl hΓ₁ (ctxEquiv_id_substWF hEq hΓ₁)
    (fun _ _ hv => hv) hrd hty
  rwa [Expr.rename_id] at h

/-- Prefix of a well-formed appended context is well-formed. -/
theorem ctxWF_prefix_rb {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b} (h : E[Γ ++ Δ] ⊢ ok) : E[Γ] ⊢ ok := by
  induction Δ with
  | nil => exact h
  | snoc _ _ ih => cases h with | snoc h' _ => exact ih h'

/-- Lift `SubstWF` across an appended substituted telescope. -/
theorem substWF_liftN_rb {ζ : Sigs} {E : Env ζ} {ℓ a b k : Nat}
    {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b} {Δ : Ctx ζ ℓ a (a + k)} {σ : Subst ζ ℓ a b}
    (hσ : E[Γ] ⊢ σ ⊣ Γ₀) (hwf : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok) :
    E[Γ ++ Ctx.substN σ k Δ] ⊢ σ.liftN k ⊣ (Γ₀ ++ Δ) := by
  induction Δ using Tele.addInduction with
  | nil => exact hσ
  | snoc m' Δ' A ih =>
    cases hwf with
    | snoc hwf' hA =>
      have hprev := ih hwf'
      intro v; cases v using Fin.lastCases with
      | last =>
        change E[(Γ ++ Ctx.substN σ m' Δ').snoc (A.subst (σ.liftN m'))] ⊢
          (σ.liftN m').lift (Fin.last (a + m')) :
          (((Γ₀ ++ Δ').snoc A).get (Fin.last (a + m'))).subst (σ.liftN m').lift
        rw [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift]
        have hwfNext : E[(Γ ++ Ctx.substN σ m' Δ').snoc (A.subst (σ.liftN m'))] ⊢ ok := hwf'.snoc hA
        have hv := hwfNext.var (Fin.last (b + m'))
        simpa [Ctx.get_last, Ctx.substN, Tele.append_snoc] using hv
      | cast w =>
        change E[(Γ ++ Ctx.substN σ m' Δ').snoc (A.subst (σ.liftN m'))] ⊢
          (σ.liftN m').lift w.castSucc :
          (((Γ₀ ++ Δ').snoc A).get w.castSucc).subst (σ.liftN m').lift
        rw [Subst.lift_castSucc, Ctx.get_castSucc, Expr.wk_subst_lift]
        exact (hprev w).wk (A.subst (σ.liftN m'))

/-- Lifting a variable-renaming substitution by one binder. -/
theorem substWF_lift_var {ζ : Sigs} {E : Env ζ} {ℓ n₁ n₂ : Nat}
    {Γ₁ : Ctx ζ ℓ 0 n₁} {Γ₂ : Ctx ζ ℓ 0 n₂} {r : Ren n₁ n₂} {A : Expr ζ ℓ n₁}
    (hr : E[Γ₂] ⊢ (fun v => .var (r v)) ⊣ Γ₁)
    (hA : E[Γ₁] ⊢ A typ) (hΓ₂ : E[Γ₂] ⊢ ok) :
    E[Γ₂.snoc (A.rename r)] ⊢ (fun v => .var (r.lift v)) ⊣ (Γ₁.snoc A) := by
  obtain ⟨uA, hAt⟩ := hA
  have hAr : E[Γ₂] ⊢ A.rename r : .sort uA := by
    have h1 := hAt.substitution hr
    rwa [Expr.subst_vars] at h1
  have hΓ₂' : E[Γ₂.snoc (A.rename r)] ⊢ ok := hΓ₂.snoc ⟨uA, hAr⟩
  intro v
  cases v using Fin.lastCases with
  | last =>
    have hvar := hΓ₂'.var (Fin.last n₂)
    have hget1 : (Γ₂.snoc (A.rename r)).get (Fin.last n₂) = (A.rename r).wk := by simp [Ctx.get_last]
    have hget2 : ((Γ₁.snoc A).get (Fin.last n₁)).subst (fun w => .var (r.lift w)) = (A.rename r).wk := by
      rw [Ctx.get_last, Expr.subst_vars, Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom,
        Expr.rename_rename, Expr.rename_rename]
      congr 1; funext w
      simp [Ren.comp, Ren.lift, Ren.wkFrom, w.isLt, (r w).isLt]
    rw [hget1] at hvar; rw [hget2]
    simpa [Ren.lift_last] using hvar
  | cast w =>
    have hw := (hr w).wk (A.rename r)
    have hget : ((Γ₁.snoc A).get w.castSucc).subst (fun u => .var (r.lift u)) =
        ((Γ₁.get w).subst (fun u => .var (r u))).wk := by
      rw [Ctx.get_castSucc, Expr.subst_vars, Expr.subst_vars, Expr.wk, Expr.wkFrom,
        Expr.wk, Expr.wkFrom, Expr.rename_rename, Expr.rename_rename]
      congr 1; funext u
      simp [Ren.comp, Ren.lift, Ren.wkFrom, u.isLt, (r u).isLt]
    rw [hget]
    simpa only [Ren.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom, (r w).isLt, ↓reduceDIte] using hw

/-- `Ctx.renameN r` distributes over `Tele.snoc .nil A ++ Δ`. -/
private theorem ctx_renameN_snoc_nil {ζ : Sigs} {ℓ a b k : Nat}
    (r : Ren a b) (A : Expr ζ ℓ a) (Δ : Ctx ζ ℓ (a + 1) (a + 1 + k)) :
    Ctx.renameN r ((Tele.snoc .nil A ++ Δ).castEnd (show a + 1 + k = a + (k + 1) by omega)) =
      (Tele.snoc .nil (A.rename r) ++ Ctx.renameN r.lift Δ).castEnd (show b + 1 + k = b + (k + 1) by omega) := by
  have hcastSnoc : ∀ {c m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx ζ ℓ c m₁) (B : Expr ζ ℓ m₁),
      (Θ.castEnd hm).snoc (B.rename (Fin.cast hm)) = (Θ.snoc B).castEnd (congrArg (· + 1) hm) := by
    intro _ _ _ hm Θ B; subst hm
    change Θ.snoc (B.rename Ren.id) = _; rw [Expr.rename_id]; rfl
  have hcastRen : ∀ {m : Nat} (hm : a + 1 + m = a + (m + 1)) (u : Fin (a + 1 + m)),
      (Ren.liftN r (m + 1) (u.cast hm)).val = (Ren.liftN r.lift m u).val := by
    intro m; induction m with
    | zero => intro _ u; rfl
    | succ m ihm =>
      intro hm u; cases u using Fin.lastCases with
      | last =>
        have h1 : (Fin.last (a + 1 + m)).cast hm = Fin.last (a + (m + 1)) := Fin.ext (by simp; omega)
        change (Ren.liftN r (m + 1 + 1) ((Fin.last (a + 1 + m)).cast hm)).val =
          (Ren.liftN r.lift (m + 1) (Fin.last (a + 1 + m))).val
        rw [h1]
        have h2 : (Ren.liftN r (m + 1 + 1) (Fin.last (a + (m + 1)))).val = b + (m + 1) := by
          change ((Ren.liftN r (m + 1)).lift (Fin.last (a + (m + 1)))).val = _
          rw [Ren.lift_last]; simp
        have h3 : (Ren.liftN r.lift (m + 1) (Fin.last (a + 1 + m))).val = b + 1 + m := by
          change ((Ren.liftN r.lift m).lift (Fin.last (a + 1 + m))).val = _
          rw [Ren.lift_last]; simp
        rw [h2, h3]; omega
      | cast u' =>
        have hm' : a + 1 + m = a + (m + 1) := by omega
        have h1 : u'.castSucc.cast hm = (u'.cast hm').castSucc := Fin.ext (by simp)
        change (Ren.liftN r (m + 1 + 1) (u'.castSucc.cast hm)).val =
          (Ren.liftN r.lift (m + 1) u'.castSucc).val
        rw [h1]
        change ((Ren.liftN r (m + 1)).lift (u'.cast hm').castSucc).val =
          ((Ren.liftN r.lift m).lift u'.castSucc).val
        rw [Ren.lift_castSucc, Ren.lift_castSucc]
        simp only [Fin.val_castSucc]
        exact ihm hm' u'
  induction Δ using Tele.addInduction with
  | nil =>
    change (Ctx.renameN r .nil).snoc (A.rename (r.liftN 0)) = _
    rfl
  | snoc m Δ' B ih =>
    have hm1 : a + 1 + m = a + (m + 1) := by omega
    have hm2 : b + 1 + m = b + (m + 1) := by omega
    have hL : (Tele.snoc .nil A ++ Δ'.snoc B).castEnd (show a + 1 + (m + 1) = a + (m + 1 + 1) by omega) =
        ((Tele.snoc .nil A ++ Δ').castEnd hm1).snoc (B.rename (Fin.cast hm1)) :=
      (hcastSnoc hm1 (Tele.snoc .nil A ++ Δ') B).symm
    have hR : Tele.castEnd (show b + 1 + (m + 1) = b + (m + 1 + 1) by omega)
          (Tele.snoc .nil (A.rename r) ++ (Ctx.renameN r.lift Δ').snoc (B.rename (r.lift.liftN m))) =
        ((Tele.snoc .nil (A.rename r) ++ Ctx.renameN r.lift Δ').castEnd hm2).snoc
          ((B.rename (r.lift.liftN m)).rename (Fin.cast hm2)) :=
      (hcastSnoc hm2 (Tele.snoc .nil (A.rename r) ++ Ctx.renameN r.lift Δ') (B.rename (r.lift.liftN m))).symm
    change Ctx.renameN r (Tele.castEnd (show a + 1 + (m + 1) = a + (m + 1 + 1) by omega) (Tele.snoc .nil A ++ Δ'.snoc B)) =
      Tele.castEnd (show b + 1 + (m + 1) = b + (m + 1 + 1) by omega)
        (Tele.snoc .nil (A.rename r) ++ (Ctx.renameN r.lift Δ').snoc (B.rename (r.lift.liftN m)))
    rw [hL, hR]
    change (Ctx.renameN r ((Tele.snoc .nil A ++ Δ').castEnd hm1)).snoc
        ((B.rename (Fin.cast hm1)).rename (Ren.liftN r (m + 1))) = _
    rw [ih, Expr.rename_rename, Expr.rename_rename]
    congr 1; congr 1; funext u
    exact Fin.ext (by simpa [Ren.comp] using hcastRen hm1 u)

/-- `GenTerm.toTerm?` preserves `ClosedAt d`. -/
theorem genTerm_toTerm?_closedAt_rb :
    ∀ {g : GenTerm} {t : Term} {d : Nat},
      GenTerm.toTerm? g = some t → g.ClosedAt d → t.toOpen.ClosedAt d := by
  intro g; induction g with
  | bound i => intro t d ht hcl; cases ht; exact hcl
  | free _ | sort _ | natLit _ | strLit _ => intro t d ht _; cases ht; trivial
  | const hd us =>
    cases hd with
    | name _ => intro t d ht _; cases ht; trivial
    | privFam _ | privCtor _ _ | privRec _ => intro _ _ ht _; cases ht
  | app f a ihf iha =>
    intro t d ht ⟨hf, ha⟩
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨tf, htf, ta, hta, rfl⟩ := ht
    exact ⟨ihf htf hf, iha hta ha⟩
  | lam a b iha ihb =>
    intro t d ht ⟨ha, hb⟩
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨ta, hta, tb, htb, rfl⟩ := ht
    exact ⟨iha hta ha, ihb htb hb⟩
  | pi a b iha ihb =>
    intro t d ht ⟨ha, hb⟩
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨ta, hta, tb, htb, rfl⟩ := ht
    exact ⟨iha hta ha, ihb htb hb⟩
  | letE a v b iha ihv ihb =>
    intro t d ht ⟨ha, hv, hb⟩
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ht
    obtain ⟨ta, hta, tv, htv, tb, htb, rfl⟩ := ht
    exact ⟨iha hta ha, ihv htv hv, ihb htb hb⟩
  | proj hd i s ihs =>
    cases hd with
    | name _ =>
      intro t d ht hs
      cases hts : GenTerm.toTerm? s with
      | none => simp [GenTerm.toTerm?, hts] at ht
      | some ts =>
        simp only [GenTerm.toTerm?, hts, Bind.bind, Option.bind_some, pure, Option.some.injEq] at ht
        subst ht; exact ihs (t := ts) hts hs
    | privFam _ | privCtor _ _ | privRec _ => intro _ _ ht _; cases ht

/-- Renaming a `TeleReads` judgment along any well-formed variable renaming `r : Ren n₁ n₂`. -/
theorem TeleReads.rename {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n₁ m₁ : Nat} {pref₁ : List Nat} {hlen₁ : pref₁.length = n₁}
    {Γ₁ : Ctx ζ ps.length 0 n₁} {bs : List (OpenBinderH GenHead)} {Δ : Ctx ζ ps.length n₁ m₁}
    (h : TeleReads E .all ρ ps hnd pref₁ hlen₁ Γ₁ bs Δ) :
    ∀ {n₂ : Nat} (r : Ren n₁ n₂) {pref₂ : List Nat} (hlen₂ : pref₂.length = n₂)
      {Γ₂ : Ctx ζ ps.length 0 n₂},
      (E[Γ₁ ++ Δ] ⊢ ok) →
      (E[Γ₂] ⊢ ok) →
      (E[Γ₂] ⊢ (fun v => .var (r v)) ⊣ Γ₁) →
      (∀ x v, localMapT pref₁ n₁ x = some v → localMapT pref₂ n₂ x = some (r v)) →
      (∀ b ∈ bs, b.1 ∉ pref₂) →
      TeleReads E .all ρ ps hnd pref₂ hlen₂ Γ₂ bs (Ctx.renameN r (Δ.castEnd h.length_eq)) := by
  have hcastTR : ∀ {a₀ m₁' m₂' : Nat} (hm : m₁' = m₂') {p₀ : List Nat} {hl₀ : p₀.length = a₀}
      {G₀ : Ctx ζ ps.length 0 a₀} {l₀ : List (OpenBinderH GenHead)} {D₀ : Ctx ζ ps.length a₀ m₁'},
      TeleReads E .all ρ ps hnd p₀ hl₀ G₀ l₀ D₀ →
      TeleReads E .all ρ ps hnd p₀ hl₀ G₀ l₀ (D₀.castEnd hm) := by
    intro _ _ _ hm _ _ _ _ _ ht; subst hm; exact ht
  induction h with
  | nil pref₁ hlen₁ Γ₁ =>
    intro n₂ r pref₂ hlen₂ Γ₂ _ _ _ _ _
    exact TeleReads.nil (n := n₂) pref₂ hlen₂ Γ₂
  | @cons n₁ pref₁ hlen₁ Γ₁ x A bs m₁ A' Δ' hx hclA tA htA hrA hrest ih =>
    intro n₂ r pref₂ hlen₂ Γ₂ hΓ₁Full hΓ₂ hr hφ hfresh
    have hΓeq : Γ₁ ++ (Tele.snoc .nil A' ++ Δ') = Γ₁.snoc A' ++ Δ' := by
      rw [← Tele.append_assoc]; rfl
    rw [hΓeq] at hΓ₁Full
    have hΓ₁Snoc : E[Γ₁.snoc A'] ⊢ ok := ctxWF_prefix_rb hΓ₁Full
    cases hΓ₁Snoc with
    | snoc hΓ₁ hA =>
      obtain ⟨uA, hA'Ty⟩ := hA
      have htACl : tA.toOpen.ClosedAt 0 := genTerm_toTerm?_closedAt_rb htA hclA
      have hrA' : Reads E .all ρ ps hnd (LocalContext.ofCtx Γ₂) (localMapT pref₂ n₂) tA (A'.rename r) :=
        reads_rename_ofCtx hE r htACl hΓ₁ hr hφ hrA hA'Ty
      have hArTy : E[Γ₂] ⊢ A'.rename r : .sort uA := by
        have h1 := hA'Ty.substitution hr; rwa [Expr.subst_vars] at h1
      have hΓ₂Snoc : E[Γ₂.snoc (A'.rename r)] ⊢ ok := hΓ₂.snoc ⟨uA, hArTy⟩
      have hrLift : E[Γ₂.snoc (A'.rename r)] ⊢ (fun v => .var (r.lift v)) ⊣ (Γ₁.snoc A') :=
        substWF_lift_var hr ⟨uA, hA'Ty⟩ hΓ₂
      have hx₂ : x ∉ pref₂ := hfresh (x, A) List.mem_cons_self
      have hφLift : ∀ y v, localMapT (pref₁ ++ [x]) (n₁ + 1) y = some v →
          localMapT (pref₂ ++ [x]) (n₂ + 1) y = some (r.lift v) := by
        intro y v hy
        subst hlen₁ hlen₂
        rw [localMapT_append_singleton hx] at hy
        rw [localMapT_append_singleton hx₂]
        by_cases hyx : y = x
        · subst hyx
          simp only [↓reduceIte, Option.some.injEq] at hy ⊢
          subst hy; exact (Ren.lift_last r).symm
        · simp only [hyx, ↓reduceIte, liftFree, Option.map_eq_some_iff] at hy ⊢
          obtain ⟨v₀, hv₀, rfl⟩ := hy
          exact ⟨r v₀, hφ y v₀ hv₀, (Ren.lift_castSucc r v₀).symm⟩
      have hfresh' : ∀ b ∈ bs, b.1 ∉ pref₂ ++ [x] := by
        intro b hb hmem
        rcases List.mem_append.mp hmem with h1 | h1
        · exact hfresh b (List.mem_cons_of_mem _ hb) h1
        · simp only [List.mem_singleton] at h1
          have hnot : ∀ {n₀ m₀ : Nat} {p₀ : List Nat} {hl₀ : p₀.length = n₀}
              {G₀ : Ctx ζ ps.length 0 n₀} {l₀ : List (OpenBinderH GenHead)} {D₀ : Ctx ζ ps.length n₀ m₀},
              TeleReads E .all ρ ps hnd p₀ hl₀ G₀ l₀ D₀ → ∀ b' ∈ l₀, b'.1 ∉ p₀ := by
            intro _ _ _ _ _ _ _ ht; induction ht with
            | nil _ _ _ => intro _ hb'; cases hb'
            | cons _ _ _ y _ _ _ hy _ _ _ _ iht =>
              intro b' hb'
              rcases List.mem_cons.mp hb' with rfl | hb''
              · exact hy
              · intro hm; exact iht b' hb'' (List.mem_append_left _ hm)
          exact hnot hrest b hb (by rw [h1]; exact List.mem_append_right _ List.mem_cons_self)
      have hrest' := ih r.lift (by simp [hlen₂]) hΓ₁Full hΓ₂Snoc hrLift hφLift hfresh'
      have hcons := TeleReads.cons pref₂ hlen₂ Γ₂ x A bs (A'.rename r) hx₂ hclA htA hrA' hrest'
      have hstep : Ctx.renameN r ((Tele.snoc .nil A' ++ Δ').castEnd
            (show m₁ = n₁ + ((x, A) :: bs).length by have := hrest.length_eq; simp; omega)) =
          ((Tele.snoc .nil (A'.rename r) ++ Ctx.renameN r.lift (Δ'.castEnd hrest.length_eq)).castEnd
            (by simp; omega)) := by
        have hlen1 : m₁ = n₁ + 1 + bs.length := hrest.length_eq
        have hcastApp : (Tele.snoc .nil A' ++ Δ').castEnd (show m₁ = n₁ + (bs.length + 1) by omega) =
            (Tele.snoc .nil A' ++ Δ'.castEnd hlen1).castEnd (by omega) := by
          subst hlen1; rfl
        have hEq1 : Ctx.renameN r ((Tele.snoc .nil A' ++ Δ').castEnd (show m₁ = n₁ + (bs.length + 1) by omega)) =
            (Tele.snoc .nil (A'.rename r) ++ Ctx.renameN r.lift (Δ'.castEnd hlen1)).castEnd (by omega) := by
          rw [hcastApp]; exact ctx_renameN_snoc_nil r A' (Δ'.castEnd hlen1)
        exact hEq1
      rw [hstep]
      exact hcastTR _ hcons

/-- Substituting a well-formed substitution preserves `CtxEquiv` on the tail telescope. -/
theorem ctxEquiv_substN {ζ : Sigs} {E : Env ζ} {ℓ a b k : Nat}
    {Γ₁ : Ctx ζ ℓ 0 a} {Γ₂ : Ctx ζ ℓ 0 b} {σ : Subst ζ ℓ a b}
    {Δ₁ Δ₂ : Ctx ζ ℓ a (a + k)}
    (hΓ₂ : E[Γ₂] ⊢ ok) (hσ : E[Γ₂] ⊢ σ ⊣ Γ₁)
    (hEq : CtxEquiv E (Γ₁ ++ Δ₁) (Γ₁ ++ Δ₂))
    (hwf : E[Γ₂ ++ Ctx.substN σ k Δ₁] ⊢ ok) :
    CtxEquiv E (Γ₂ ++ Ctx.substN σ k Δ₁) (Γ₂ ++ Ctx.substN σ k Δ₂) := by
  have hteleLe : ∀ {α : Nat → Type _} {x y : Nat}, Tele α x y → x ≤ y := by
    intro _ _ _ t; induction t with | nil => exact Nat.le_refl _ | snoc _ _ ih => exact Nat.le_succ_of_le ih
  induction Δ₁ using Tele.addInduction with
  | nil =>
    cases Δ₂ with
    | nil => exact ctxEquiv_refl hΓ₂
    | snoc Δ₂' _ => exact absurd (hteleLe Δ₂') (Nat.not_le_of_gt (Nat.lt_succ_self _))
  | snoc m Δ₁' A₁ ih =>
    cases Δ₂ with
    | snoc Δ₂' A₂ =>
      cases hEq with | snoc hEq' hA =>
      cases hwf with | snoc hwf' _ =>
      have hprev := ih hEq' hwf'
      have hσLift : E[Γ₂ ++ Ctx.substN σ m Δ₁'] ⊢ σ.liftN m ⊣ (Γ₁ ++ Δ₁') :=
        substWF_liftN_rb hσ hwf'
      have hAs : E[Γ₂ ++ Ctx.substN σ m Δ₁'] ⊢ A₁.subst (σ.liftN m) ≡ A₂.subst (σ.liftN m) typ := by
        induction hA with
        | single hd => obtain ⟨u, hd⟩ := hd; exact .single ⟨u, hd.substitution hσLift⟩
        | tail _ hd ih2 => obtain ⟨u, hd⟩ := hd; exact .tail ih2 ⟨u, hd.substitution hσLift⟩
      exact .snoc hprev hAs

theorem ctxWF_substN_rb {ζ : Sigs} {E : Env ζ} {ℓ a b k : Nat}
    {Γ₁ : Ctx ζ ℓ 0 a} {Γ₂ : Ctx ζ ℓ 0 b} {σ : Subst ζ ℓ a b} {Δ : Ctx ζ ℓ a (a + k)}
    (hΓ₂ : E[Γ₂] ⊢ ok) (hσ : E[Γ₂] ⊢ σ ⊣ Γ₁) (hΔ : E[Γ₁ ++ Δ] ⊢ ok) :
    E[Γ₂ ++ Ctx.substN σ k Δ] ⊢ ok := by
  induction Δ using Tele.addInduction with
  | nil => exact hΓ₂
  | snoc m Δ' A ih =>
    cases hΔ with | snoc hΔ' hA =>
    have hp := ih hΔ'
    obtain ⟨uA, hA⟩ := hA
    exact hp.snoc ⟨uA, hA.substitution (substWF_liftN_rb hσ hp)⟩

theorem ctxEquiv_append_same_right {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (hEq : CtxEquiv E Γ₁ Γ₂) (hwf : E[Γ₁ ++ Δ] ⊢ ok) :
    CtxEquiv E (Γ₁ ++ Δ) (Γ₂ ++ Δ) := by
  induction Δ with
  | nil => exact hEq
  | snoc Δ' A ih =>
    cases hwf with | snoc hwf' hA =>
    obtain ⟨uA, hA⟩ := hA
    exact .snoc (ih hwf') (.single ⟨uA, hA⟩)

/-- `Ctx.substN (fun v => .var (r v)) k Δ = Ctx.renameN r Δ`. -/
theorem ctx_substN_var_eq_renameN {ζ : Sigs} {ℓ a b k : Nat}
    (r : Ren a b) (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN (fun v => (.var (r v) : Expr ζ ℓ b)) k Δ = Ctx.renameN r Δ := by
  have hrenCast : ∀ (m : Nat) (q : Fin a), Ren.liftN r m (q.castAdd m) = (r q).castAdd m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro q; change (Ren.liftN r m).lift (q.castAdd m).castSucc = _; rw [Ren.lift_castSucc, ih q]; rfl
  have hrenNat : ∀ (m : Nat) (j : Fin m), Ren.liftN r m (Fin.natAdd a j) = Fin.natAdd b j := by
    intro m; induction m with
    | zero => intro j; exact Fin.elim0 j
    | succ m ih =>
      intro j; cases j using Fin.lastCases with
      | last =>
        have h1 : Fin.natAdd a (Fin.last m) = Fin.last (a + m) := Fin.ext (by simp)
        have h2 : Fin.natAdd b (Fin.last m) = Fin.last (b + m) := Fin.ext (by simp)
        change (Ren.liftN r m).lift (Fin.natAdd a (Fin.last m)) = _
        rw [h1, h2, Ren.lift_last]
      | cast j =>
        have h1 : Fin.natAdd a j.castSucc = (Fin.natAdd a j).castSucc := Fin.ext (by simp)
        change (Ren.liftN r m).lift (Fin.natAdd a j.castSucc) = _
        rw [h1, Ren.lift_castSucc, ih j]; exact Fin.ext (by simp)
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc m Δ' A ih =>
    change (Ctx.substN (fun v => .var (r v)) m Δ').snoc
        (A.subst (Subst.liftN (fun v => (.var (r v) : Expr ζ ℓ b)) m)) =
      (Ctx.renameN r Δ').snoc (A.rename (r.liftN m))
    rw [ih, ← Expr.subst_vars]
    congr 1; congr 1
    funext v; cases v using Fin.addCases with
    | left q => rw [Subst.liftN_castAdd, hrenCast, Expr.wkN_eq_rename, Expr.rename.var]; rfl
    | right j => rw [Subst.liftN_var, hrenNat]

/-- Generic `Ctx.ofTypes` telescope builder: if `bs.length = K` and each binder `k : Fin K` has
domain reading in any context `CtxEquiv` to `Γ_tgt ++ teleTake (Ctx.ofTypes f) k` as `A_k ≡ (f k).wkN k`,
then `bs` reads via `TeleReads` as `Δ` with `CtxEquiv E (Γ ++ Δ) (Γ_tgt ++ Ctx.ofTypes f)`. -/
theorem teleReads_ofTypes_ctxEquiv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n K : Nat} {pref : List Nat} {hlen : pref.length = n}
    {Γ Γ_tgt : Ctx ζ ps.length 0 n}
    {bs : List (OpenBinderH GenHead)} {f : Fin K → Expr ζ ps.length n}
    (hbsLen : bs.length = K)
    (hndAll : (pref ++ bs.map Prod.fst).Nodup)
    (hEq0 : CtxEquiv E Γ Γ_tgt)
    (hstep : ∀ (k : Fin K) (Δ_k : Ctx ζ ps.length n (n + k.val)),
      CtxEquiv E (Γ ++ Δ_k) (Γ_tgt ++ Ctx.ofTypes (fun j : Fin k.val => f ⟨j.val, by omega⟩)) →
      ∃ (tA : Term) (A' : Expr ζ ps.length (n + k.val)),
        (bs[k.val]'(by omega)).2.ClosedAt 0 ∧
        GenTerm.toTerm? (bs[k.val]'(by omega)).2 = some tA ∧
        Reads E .all ρ ps hnd (LocalContext.ofCtx (Γ ++ Δ_k))
          (localMapT (pref ++ (bs.take k.val).map Prod.fst) (n + k.val)) tA A' ∧
        (E[Γ ++ Δ_k] ⊢ A' ≡ (f k).wkN k.val typ)) :
    ∃ Δ : Ctx ζ ps.length n (n + K),
      TeleReads E .all ρ ps hnd pref hlen Γ bs Δ ∧
      CtxEquiv E (Γ ++ Δ) (Γ_tgt ++ Ctx.ofTypes f) := by
  have hgo : ∀ (m : Nat) (hm : m ≤ K),
      ∃ Δ : Ctx ζ ps.length n (n + m),
        TeleReads E .all ρ ps hnd pref hlen Γ (bs.take m) Δ ∧
        CtxEquiv E (Γ ++ Δ) (Γ_tgt ++ Ctx.ofTypes (fun j : Fin m => f ⟨j.val, by omega⟩)) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨.nil, TeleReads.nil (n := n) pref hlen Γ, ?_⟩
      simpa [Ctx.ofTypes] using hEq0
    | succ m ihm =>
      intro hm
      obtain ⟨Δ_m, htr_m, hEq_m⟩ := ihm (Nat.le_of_succ_le hm)
      obtain ⟨tA, A', hclA, htA, hrA, hAeq⟩ := hstep ⟨m, hm⟩ Δ_m hEq_m
      have hxNot : (bs[m]'(by omega)).1 ∉ pref ++ (bs.take m).map Prod.fst := by
        have htake : bs.take (m + 1) = bs.take m ++ [bs[m]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
        have hsub : ((pref ++ (bs.take m).map Prod.fst) ++ [(bs[m]'(by omega)).1]).Sublist (pref ++ bs.map Prod.fst) := by
          rw [List.append_assoc, ← List.map_singleton, ← List.map_append, ← htake]
          exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.map _ (List.take_sublist _ _))
        have hnd' := hndAll.sublist hsub
        rw [List.nodup_append] at hnd'
        intro hmem
        exact hnd'.2.2 _ hmem _ List.mem_cons_self rfl
      have htakeSucc : bs.take (m + 1) = bs.take m ++ [bs[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      refine ⟨Δ_m.snoc A', ?_, ?_⟩
      · rw [htakeSucc]
        exact htr_m.snoc hxNot hclA htA hrA
      · exact .snoc hEq_m hAeq
  obtain ⟨Δ, htr, hEq⟩ := hgo K (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at htr
  exact ⟨Δ, htr, hEq⟩

/-- On a `genTermNoPriv` term, `GenTerm.toTerm? g = some (GenTerm.close priv g)`. -/
theorem genTerm_toTerm?_eq_close_of_noPriv (priv : Nat → Name) :
    ∀ {g : GenTerm}, genTermNoPriv g → GenTerm.toTerm? g = some (GenTerm.close priv g) := by
  intro g; induction g with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => intro _; rfl
  | const hd us =>
    cases hd with
    | name _ => intro _; rfl
    | privFam _ | privCtor _ _ | privRec _ => intro h; cases h
  | app f a ihf iha =>
    intro ⟨hf, ha⟩
    change (GenTerm.toTerm? f).bind (fun f' => (GenTerm.toTerm? a).bind fun a' => some (Term.app f' a')) = _
    rw [ihf hf, iha ha]; rfl
  | lam t b iht ihb =>
    intro ⟨ht, hb⟩
    change (GenTerm.toTerm? t).bind (fun t' => (GenTerm.toTerm? b).bind fun b' => some (Term.lam t' b')) = _
    rw [iht ht, ihb hb]; rfl
  | pi t b iht ihb =>
    intro ⟨ht, hb⟩
    change (GenTerm.toTerm? t).bind (fun t' => (GenTerm.toTerm? b).bind fun b' => some (Term.pi t' b')) = _
    rw [iht ht, ihb hb]; rfl
  | letE t v b iht ihv ihb =>
    intro ⟨ht, hv, hb⟩
    change (GenTerm.toTerm? t).bind (fun t' => (GenTerm.toTerm? v).bind fun v' =>
      (GenTerm.toTerm? b).bind fun b' => some (Term.letE t' v' b')) = _
    rw [iht ht, ihv hv, ihb hb]; rfl
  | proj hd i s ihs =>
    cases hd with
    | name nm =>
      intro hs
      change (GenTerm.toTerm? s).bind (fun s' => some (Term.proj nm i s')) = _
      rw [ihs hs]; rfl
    | privFam _ | privCtor _ _ | privRec _ => intro h; cases h

end ReadsRename

/-! ### 2. Shared recursor-prefix builders (`P`, `indices`, `major`, `M`, fields and recursive hypotheses) -/

section PrefixBuilders

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

/-- Prefix of `Γ ++ Φ` truncated by `teleTake` is well-formed. -/
private theorem ctxWF_teleTake_rb {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ : Ctx ζ ℓ 0 a} {Φ : Ctx ζ ℓ a (a + n)}
    (h : E[Γ ++ Φ] ⊢ ok) (k : Nat) (hk : k ≤ n) : E[Γ ++ teleTake Φ k hk] ⊢ ok := by
  have hcast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Δ : Ctx ζ ℓ a m₁),
      (E[Γ ++ Δ] ⊢ ok) → (E[Γ ++ Δ.castEnd hm] ⊢ ok) := by
    intro _ _ hm _ h'; subst hm; exact h'
  have hsp : (Tele.split (Nat.le_add_right a k) (n - k) (Φ.castEnd (by omega : a + n = a + k + (n - k)))).1 ++
      (Tele.split (Nat.le_add_right a k) (n - k) (Φ.castEnd (by omega : a + n = a + k + (n - k)))).2 =
      Φ.castEnd (by omega : a + n = a + k + (n - k)) :=
    Tele.append_split (Nat.le_add_right a k) (Φ.castEnd (by omega : a + n = a + k + (n - k)))
  have h1 : E[Γ ++ ((Tele.split (Nat.le_add_right a k) (n - k) (Φ.castEnd (by omega))).1 ++
      (Tele.split (Nat.le_add_right a k) (n - k) (Φ.castEnd (by omega))).2)] ⊢ ok := by
    rw [hsp]; exact hcast _ Φ h
  rw [← Tele.append_assoc] at h1
  exact ctxWF_prefix_rb h1

/-- `teleTake` commutes with `Ctx.map` and `Ctx.instL`. -/
private theorem teleTake_map_instL_rb {ζ₁ ζ₂ : Sigs} {ℓ₁ ℓ₂ a n : Nat}
    (pre : ζ₁ ⟶ ζ₂) (ls : Param ℓ₁ → Level ℓ₂) (Φ : Ctx ζ₁ ℓ₁ a (a + n))
    (k : Nat) (hk : k ≤ n) :
    ((teleTake Φ k hk).map pre){ls} = teleTake ((Φ.map pre){ls}) k hk := by
  induction k with
  | zero => rw [teleTake_zero, teleTake_zero]; rfl
  | succ k ihk =>
    rw [teleTake_succ Φ ⟨k, hk⟩, teleTake_succ ((Φ.map pre){ls}) ⟨k, hk⟩]
    change (((teleTake Φ k (Nat.le_of_succ_le hk)).map pre){ls}).snoc (((teleAt Φ ⟨k, hk⟩).map pre){ls}) = _
    rw [ihk (Nat.le_of_succ_le hk)]
    congr 1
    rw [teleTake_entry, teleTake_entry, ← Ctx.entry_instL, ← Ctx.entry_map]

/-- **Parameters telescope (`restore_genP_tele`):** `syn.genP` reads in `E₁` at `syn.recUniverses`
as a context `Γ_P` with `CtxEquiv E₁ Γ_P ((E₁.get .here).block.params{rLs})`. -/
theorem restore_genP_tele {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    ∃ Γ_P : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 bev.fe.np,
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil syn.genP Γ_P ∧
      CtxEquiv E₁ Γ_P ((E₁.get .here).block.params{rLs}) := by
  intro I E₁ ρ₁ rLs hnd_rec
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hext := blockRoles_extends P b syn bev
  let stepE : P.E.as ⟶ E₁.as := Env.Prefix.step (entry := .inductive I) .refl
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hstepPre : stepE.sigs = stepSig := sigsPrefix_eq _ _
  have ⟨hPlen, hPreads⟩ := bev.reads.2.2.2.2.2.2.1
  have hPnp := (genSort_noPriv P b syn bev hlay).1
  have hgen : GenRestoreOK P.rows b syn rs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hgen, _, _, _⟩ := hlay
    exact hgen
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hPnd : (syn.genP.map Prod.fst).Nodup :=
    hgenWF.1.sublist (List.sublist_append_left _ _)
  have hPcl : ∀ x ∈ syn.genP, x.2.ClosedAt 0 := binderScopeG_closedAt hgenWF.2.1
  have hFullWF : E₁[(.nil : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 0) ++
      ((Ctx.map stepSig (closedTele bev.fe.params)){rLs})] ⊢ ok := by
    have h0 := (bev.fe.params_wf.map stepE).instLevel (Q := fun _ => True) rLs fun _ => trivial
    rw [hstepPre] at h0
    have h1 : E₁[(Ctx.map stepSig bev.fe.params){rLs}] ⊢ ok := by simpa using h0.appendCtxWF .nil
    have hcast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Δ : Ctx P.ζ syn.universes.length 0 m₁),
        (E₁[(Ctx.map stepSig Δ){rLs}] ⊢ ok) →
        (E₁[(.nil : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 0) ++
          ((Ctx.map stepSig (Δ.castEnd hm)){rLs})] ⊢ ok) := by
      intro _ _ hm _ h; subst hm; simpa using h
    exact hcast (Nat.zero_add _).symm bev.fe.params h1
  have hgo : ∀ (k : Nat) (hk : k ≤ bev.fe.np),
      ∃ Γ_k : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 (0 + k),
        TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil (syn.genP.take k) Γ_k ∧
        CtxEquiv E₁ Γ_k (((teleTake (closedTele bev.fe.params) k hk).map stepSig){rLs}) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨.nil, TeleReads.nil (n := 0) List.nil rfl .nil, ?_⟩
      rw [teleTake_zero]; exact .nil
    | succ k ihk =>
      intro hk
      obtain ⟨Γ_k, htr_k, hEq_k⟩ := ihk (Nat.le_of_succ_le hk)
      obtain ⟨D, u, hDread, hDeq⟩ := hPreads ⟨k, hk⟩ hnd_rec rLs (recLs_denotes P b syn bev hlay)
      have hmem : syn.genP[k]'(by omega) ∈ syn.genP := List.getElem_mem _
      have htD : GenTerm.toTerm? (syn.genP[k]'(by omega)).2 =
          some (GenTerm.close bev.priv (syn.genP[k]'(by omega)).2) :=
        genTerm_toTerm?_eq_close_of_noPriv bev.priv (hPnp _ hmem)
      have hDinst : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
          (LocalContext.ofCtx (((teleTake (closedTele bev.fe.params) k (Nat.le_of_succ_le hk)).map stepSig){rLs}))
          (localMapT ((syn.genP.take k).map Prod.fst) (0 + k))
          (GenTerm.close bev.priv (syn.genP[k]'(by omega)).2) (D.map stepSig) := by
        have h1 := hDread.1.map hext
        rwa [hstepPre, localTeleMap_ofCtx, Ctx.map_instL] at h1
      have hDeq1 : E₁[((teleTake (closedTele bev.fe.params) k (Nat.le_of_succ_le hk)).map stepSig){rLs}] ⊢
          D.map stepSig ≡ ((teleAt (closedTele bev.fe.params) ⟨k, hk⟩).map stepSig){rLs} : .sort u := by
        have h1 := hDeq.map stepE
        rwa [hstepPre, Ctx.map_instL, Expr.map_instL] at h1
      have hTkWF : E₁[((teleTake (closedTele bev.fe.params) k (Nat.le_of_succ_le hk)).map stepSig){rLs}] ⊢ ok := by
        have h1 := ctxWF_teleTake_rb hFullWF k (Nat.le_of_succ_le hk)
        rw [Tele.nil_append, ← teleTake_map_instL_rb] at h1
        exact h1
      have htDCl : (GenTerm.close bev.priv (syn.genP[k]'(by omega)).2).toOpen.ClosedAt 0 :=
        genTerm_toTerm?_closedAt_rb htD (hPcl _ hmem)
      have hDreadΓ : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
          (LocalContext.ofCtx ((Ctx.nil : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 0) ++ Γ_k))
          (localMapT ([] ++ (syn.genP.take k).map Prod.fst) (0 + k))
          (GenTerm.close bev.priv (syn.genP[k]'(by omega)).2) (D.map stepSig) := by
        have h := reads_of_ctxEquiv hE₁ htDCl (ctxEquiv_symm hEq_k) hTkWF hDinst hDeq1.left
        simpa only [List.nil_append, Tele.nil_append] using h
      have hxNot : (syn.genP[k]'(by omega)).1 ∉ [] ++ (syn.genP.take k).map Prod.fst := by
        simp only [List.nil_append]
        have htake : syn.genP.take (k + 1) = syn.genP.take k ++ [syn.genP[k]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hsub : ((syn.genP.take k).map Prod.fst ++ [(syn.genP[k]'(by omega)).1]).Sublist (syn.genP.map Prod.fst) := by
          rw [← List.map_singleton, ← List.map_append, ← htake]
          exact List.Sublist.map _ (List.take_sublist _ _)
        have hnd' := hPnd.sublist hsub
        rw [List.nodup_append] at hnd'
        intro hm; exact hnd'.2.2 _ hm _ List.mem_cons_self rfl
      have htakeSucc : syn.genP.take (k + 1) = syn.genP.take k ++ [syn.genP[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      refine ⟨Γ_k.snoc (D.map stepSig), ?_, ?_⟩
      · rw [htakeSucc]
        exact htr_k.snoc hxNot (hPcl _ hmem) htD hDreadΓ
      · rw [teleTake_succ (closedTele bev.fe.params) ⟨k, hk⟩]
        exact .snoc hEq_k (.ofDefEq (ctxEquiv_toLeft hEq_k hDeq1))
  obtain ⟨Γ_P0, htr0, hEq0⟩ := hgo bev.fe.np (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at htr0
  have hcastTR : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (G : Ctx _ syn.recUniverses.length 0 m₁),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil syn.genP G →
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil syn.genP (G.castEnd hm) := by
    intro _ _ hm _ h; subst hm; exact h
  have hcastCE : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (G₁ G₂ : Ctx _ syn.recUniverses.length 0 m₁),
      CtxEquiv E₁ G₁ G₂ → CtxEquiv E₁ (G₁.castEnd hm) (G₂.castEnd hm) := by
    intro _ _ hm _ _ h; subst hm; exact h
  have hfull : (((teleTake (closedTele bev.fe.params) bev.fe.np (Nat.le_refl _)).map stepSig){rLs}).castEnd (Nat.zero_add _) =
      (E₁.get .here).block.params{rLs} := by
    rw [teleTake_full]
    unfold closedTele
    have h1 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Δ : Ctx P.ζ syn.universes.length 0 m₁),
        ((Ctx.map stepSig (Δ.castEnd hm)){rLs}).castEnd hm.symm = (Ctx.map stepSig Δ){rLs} := by
      intro _ _ hm _; subst hm; rfl
    exact h1 _ bev.fe.params
  refine ⟨Γ_P0.castEnd (Nat.zero_add _), hcastTR _ Γ_P0 htr0, ?_⟩
  rw [← hfull]
  exact hcastCE (Nat.zero_add _) _ _ hEq0

/-- **Indices telescope at parameter base (`restore_indices_tele_base`):** for any sort `j`
(`sSort = toSortIdx p r j`), `(syn.genSorts j).indices` reads over `(E₁.get .here).block.params{rLs}`
as `Δ_idx` with `CtxEquiv` to `params{rLs} ++ E₁.allIndexTele .here rLs sSort .var`. -/
theorem restore_indices_tele_base {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let sSort := toSortIdx b.types.length syn.registry.length j
    have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
      simp [bev.reads.2.2.2.2.2.2.1.1]
    ∃ Δ_idx : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
        bev.fe.np (bev.fe.np + (blockSig P b syn bev).allNindices sSort),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
        ((E₁.get .here).block.params{rLs}) (syn.genSorts j).indices Δ_idx ∧
      CtxEquiv E₁
        ((E₁.get .here).block.params{rLs} ++ Δ_idx)
        ((E₁.get .here).block.params{rLs} ++ E₁.allIndexTele .here rLs sSort .var) := by
  intro I E₁ ρ₁ rLs hnd_rec sSort hPlen
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hext := blockRoles_extends P b syn bev
  let stepE : P.E.as ⟶ E₁.as := Env.Prefix.step (entry := .inductive I) .refl
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hstepPre : stepE.sigs = stepSig := sigsPrefix_eq _ _
  have ⟨hIlen, hIreads⟩ := bev.reads.2.2.2.2.2.2.2 j
  have hInp := (genSort_noPriv P b syn bev hlay).2 j
  have hgen : GenRestoreOK P.rows b syn rs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hgen, _, _, _⟩ := hlay
    exact hgen
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hPIndNd : (syn.genP.map Prod.fst ++ (syn.genSorts j).indices.map Prod.fst).Nodup := by
    have hsubFlat : ∀ {α β : Type} (f : α → List β) {l : List α} {a : α}, a ∈ l → (f a).Sublist (l.flatMap f) := by
      intro _ _ f l a hm; induction l with
      | nil => cases hm
      | cons x xs ih =>
        simp only [List.flatMap_cons]
        rcases List.mem_cons.mp hm with rfl | hr
        · exact List.sublist_append_left _ _
        · exact (ih hr).trans (List.sublist_append_right _ _)
    have hsub : (syn.genP.map Prod.fst ++ (syn.genSorts j).indices.map Prod.fst).Sublist
        (genBinderIdsG syn.genP syn.genSorts) := by
      unfold genBinderIdsG
      apply List.Sublist.append (List.Sublist.refl _)
      have h1 := hsubFlat (fun j' =>
        (syn.genSorts j').indices.map Prod.fst ++ [(syn.genSorts j').majorId, (syn.genSorts j').motiveId] ++
        (syn.genSorts j').ctors.flatMap fun c => c.fields.map Prod.fst ++
          (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]) (List.mem_finRange j)
      exact ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans h1
    exact hgenWF.1.sublist hsub
  have hIcl : ∀ x ∈ (syn.genSorts j).indices, x.2.ClosedAt 0 :=
    binderScopeG_closedAt (hgenWF.2.2 j).2.1
  have hParamsEq : (E₁.get .here).block.params = bev.fe.params.map stepSig := rfl
  have hFullWF : E₁[(E₁.get .here).block.params{rLs} ++ ((bev.fe.indices j).map stepSig){rLs}] ⊢ ok := by
    have h1 := (bev.fe.params_wf.map stepE).instLevel (Q := fun _ => True) rLs fun _ => trivial
    have h2 := ((bev.fe.indices_wf j).map stepE).instLevel (Q := fun _ => True) rLs fun _ => trivial
    rw [hstepPre] at h1 h2
    exact h2.appendCtxWF (by simpa [hParamsEq] using h1.appendCtxWF .nil)
  have hgo : ∀ (k : Nat) (hk : k ≤ bev.fe.nidx j),
      ∃ Δ_k : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + k),
        TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
          ((E₁.get .here).block.params{rLs}) ((syn.genSorts j).indices.take k) Δ_k ∧
        CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_k)
          ((E₁.get .here).block.params{rLs} ++ ((teleTake (bev.fe.indices j) k hk).map stepSig){rLs}) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨.nil, TeleReads.nil (n := bev.fe.np) (syn.genP.map Prod.fst) hPlen _, ?_⟩
      rw [teleTake_zero]
      exact ctxEquiv_refl (ctxWF_prefix_rb hFullWF)
    | succ k ihk =>
      intro hk
      obtain ⟨Δ_k, htr_k, hEq_k⟩ := ihk (Nat.le_of_succ_le hk)
      obtain ⟨D, u, hDread, hDeq⟩ := hIreads ⟨k, hk⟩ hnd_rec rLs (recLs_denotes P b syn bev hlay)
      have hmem : (syn.genSorts j).indices[k]'(by omega) ∈ (syn.genSorts j).indices := List.getElem_mem _
      have htD : GenTerm.toTerm? ((syn.genSorts j).indices[k]'(by omega)).2 =
          some (GenTerm.close bev.priv ((syn.genSorts j).indices[k]'(by omega)).2) :=
        genTerm_toTerm?_eq_close_of_noPriv bev.priv (hInp _ hmem)
      have hDinst : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
          (LocalContext.ofCtx ((E₁.get .here).block.params{rLs} ++ ((teleTake (bev.fe.indices j) k (Nat.le_of_succ_le hk)).map stepSig){rLs}))
          (localMapT (syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take k).map Prod.fst) (bev.fe.np + k))
          (GenTerm.close bev.priv ((syn.genSorts j).indices[k]'(by omega)).2) (D.map stepSig) := by
        have h1 := hDread.1.map hext
        rwa [hstepPre, localTeleMap_ofCtx, Ctx.instL_append, Ctx.map_append, Ctx.map_instL, Ctx.map_instL] at h1
      have hDeq1 : E₁[(E₁.get .here).block.params{rLs} ++ ((teleTake (bev.fe.indices j) k (Nat.le_of_succ_le hk)).map stepSig){rLs}] ⊢
          D.map stepSig ≡ ((teleAt (bev.fe.indices j) ⟨k, hk⟩).map stepSig){rLs} : .sort u := by
        have h1 := hDeq.map stepE
        rwa [hstepPre, Ctx.instL_append, Ctx.map_append, Ctx.map_instL, Ctx.map_instL, Expr.map_instL] at h1
      have hTkWF : E₁[(E₁.get .here).block.params{rLs} ++ ((teleTake (bev.fe.indices j) k (Nat.le_of_succ_le hk)).map stepSig){rLs}] ⊢ ok := by
        have h1 := ctxWF_teleTake_rb hFullWF k (Nat.le_of_succ_le hk)
        rwa [← teleTake_map_instL_rb] at h1
      have htDCl : (GenTerm.close bev.priv ((syn.genSorts j).indices[k]'(by omega)).2).toOpen.ClosedAt 0 :=
        genTerm_toTerm?_closedAt_rb htD (hIcl _ hmem)
      have hDreadΓ : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
          (LocalContext.ofCtx ((E₁.get .here).block.params{rLs} ++ Δ_k))
          (localMapT (syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take k).map Prod.fst) (bev.fe.np + k))
          (GenTerm.close bev.priv ((syn.genSorts j).indices[k]'(by omega)).2) (D.map stepSig) :=
        reads_of_ctxEquiv hE₁ htDCl (ctxEquiv_symm hEq_k) hTkWF hDinst hDeq1.left
      have hxNot : ((syn.genSorts j).indices[k]'(by omega)).1 ∉
          syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take k).map Prod.fst := by
        have htake : (syn.genSorts j).indices.take (k + 1) =
            (syn.genSorts j).indices.take k ++ [(syn.genSorts j).indices[k]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hsub : ((syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take k).map Prod.fst) ++
            [((syn.genSorts j).indices[k]'(by omega)).1]).Sublist
            (syn.genP.map Prod.fst ++ (syn.genSorts j).indices.map Prod.fst) := by
          rw [List.append_assoc, ← List.map_singleton, ← List.map_append, ← htake]
          exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.map _ (List.take_sublist _ _))
        have hnd' := hPIndNd.sublist hsub
        rw [List.nodup_append] at hnd'
        intro hm; exact hnd'.2.2 _ hm _ List.mem_cons_self rfl
      have htakeSucc : (syn.genSorts j).indices.take (k + 1) =
          (syn.genSorts j).indices.take k ++ [(syn.genSorts j).indices[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      refine ⟨Δ_k.snoc (D.map stepSig), ?_, ?_⟩
      · rw [htakeSucc]
        exact htr_k.snoc hxNot (hIcl _ hmem) htD hDreadΓ
      · rw [teleTake_succ (bev.fe.indices j) ⟨k, hk⟩]
        exact .snoc hEq_k (.ofDefEq (ctxEquiv_toLeft hEq_k hDeq1))
  obtain ⟨Δ_raw, htr_raw, hEq_raw⟩ := hgo (bev.fe.nidx j) (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at htr_raw
  rw [teleTake_full] at hEq_raw
  -- Align `((bev.fe.indices j).map stepSig){rLs}` with `E₁.allIndexTele .here rLs sSort .var`:
  have hnidx : bev.fe.nidx j = (blockSig P b syn bev).allNindices sSort :=
    (blockSig_allNindices_toSortIdx P b syn bev j).symm
  have hcastTR : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (D : Ctx _ syn.recUniverses.length bev.fe.np m₁),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
        ((E₁.get .here).block.params{rLs}) (syn.genSorts j).indices D →
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
        ((E₁.get .here).block.params{rLs}) (syn.genSorts j).indices (D.castEnd hm) := by
    intro _ _ hm _ h; subst hm; exact h
  have hcastCE : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D₁ D₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₁),
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ D₁) ((E₁.get .here).block.params{rLs} ++ D₂) →
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ D₁.castEnd hm) ((E₁.get .here).block.params{rLs} ++ D₂.castEnd hm) := by
    intro _ _ hm _ _ h; subst hm; exact h
  refine ⟨Δ_raw.castEnd (congrArg (bev.fe.np + ·) hnidx), hcastTR _ Δ_raw htr_raw, ?_⟩
  have hEq_cast := hcastCE (congrArg (bev.fe.np + ·) hnidx) _ _ hEq_raw
  have hIdxAlignAux : ∀ (sS : Fin b.types.length ⊕ Fin syn.registry.length)
      (_ : j = fromSortIdx b.types.length syn.registry.length sS)
      (hn : bev.fe.nidx j = (blockSig P b syn bev).allNindices sS),
      CtxEquiv E₁
        ((E₁.get .here).block.params{rLs} ++ (((bev.fe.indices j).map stepSig){rLs}).castEnd (congrArg (bev.fe.np + ·) hn))
        ((E₁.get .here).block.params{rLs} ++ E₁.allIndexTele .here rLs sS .var) := by
    intro sS hjFrom hn
    cases sS with
    | inl s =>
      have hjEq : j = Fin.castAdd syn.registry.length s := hjFrom
      subst hjEq
      have hsubId : ∀ {k : Nat} (Θ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + k)),
          Ctx.substN (fun v => .var v) k Θ = Θ := by
        intro k Θ; induction Θ using Tele.addInduction with
        | nil => rfl
        | snoc m Θ' A ih =>
          change (Ctx.substN (fun v => .var v) m Θ').snoc (A.subst (Subst.liftN Subst.id m)) = Θ'.snoc A
          rw [ih, Subst.liftN_id, Expr.subst_id]
      have hEqTele : E₁.allIndexTele .here rLs (.inl s) .var =
          (((bev.fe.indices (Fin.castAdd syn.registry.length s)).map stepSig){rLs}) := by
        change Ctx.substN (fun v => .var v) _ (((bev.fe.indices (Fin.castAdd syn.registry.length s)).map stepSig){rLs}) = _
        exact hsubId _
      rw [hEqTele]
      exact ctxEquiv_refl hFullWF
    | inr a =>
      have hjEq : j = Fin.natAdd b.types.length a := hjFrom
      subst hjEq
      let e := bev.entry a
      have h0 := primMap_ctxEquiv P b syn bev (auxIdxEq_pub_ctxEquiv P b syn bev hlay a)
      have hNoRecToAll : ∀ {m : Nat} {G₁ G₂ : Ctx _ syn.universes.length 0 m},
          CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
        intro m G₁ G₂ h; induction h with
        | nil => exact .nil
        | snoc _ hA ih => exact .snoc ih (hA.mono (K₂ := .all) (fun _ _ _ => trivial))
      have h1 := ctxEquiv_instL rLs (hNoRecToAll h0)
      have hL1 : (primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++
            (bev.fe.indices (Fin.natAdd b.types.length a)).map
              (famAxPrefix P.ζ syn.universes.length b.types.length))){rLs} =
          (E₁.get .here).block.params{rLs} ++ ((bev.fe.indices (Fin.natAdd b.types.length a)).map stepSig){rLs} := by
        rw [primMapCtx, axMapCtx_append, Ctx.instL_append]
        congr 1
        · exact congrArg (InstLevel.inst rLs) (axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params)
        · exact congrArg (InstLevel.inst rLs) (axMapCtx_of_prefix stepSig (primTerm P b syn bev) _)
      have hR1 : (primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++
            (((((P.E.get e.η).block.indices e.sort).map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}).substN e.d (e.J.nindices e.sort)
              |>.castEnd (by rw [e.nidx_eq])))){rLs} =
          (E₁.get .here).block.params{rLs} ++ E₁.allIndexTele .here rLs (.inr a) .var := by
        have hcastAx : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length bev.fe.np m₁),
            axMapCtx stepSig (primTerm P b syn bev) (Θ.castEnd hm) =
              (axMapCtx stepSig (primTerm P b syn bev) Θ).castEnd hm := by
          intro _ _ hm _; subst hm; rfl
        have hcastInst : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Θ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np m₁),
            (Θ.castEnd hm){rLs} = (Θ{rLs}).castEnd hm := by
          intro _ _ hm _; subst hm; rfl
        have hAxSubstN : ∀ {a₁ b₁ k : Nat} (σ : Subst (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length a₁ b₁)
            (Θ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length a₁ (a₁ + k)),
            axMapCtx stepSig (primTerm P b syn bev) (Ctx.substN σ k Θ) =
              Ctx.substN (fun v => axMap stepSig (primTerm P b syn bev) (σ v)) k
                (axMapCtx stepSig (primTerm P b syn bev) Θ) := by
          intro a₁ b₁ k σ Θ; induction Θ using Tele.addInduction with
          | nil => rfl
          | snoc m Θ' A ih =>
            change (axMapCtx stepSig (primTerm P b syn bev) (Ctx.substN σ m Θ')).snoc
                (axMap stepSig (primTerm P b syn bev) (A.subst (σ.liftN m))) =
              (Ctx.substN (fun v => axMap stepSig (primTerm P b syn bev) (σ v)) m
                (axMapCtx stepSig (primTerm P b syn bev) Θ')).snoc
                ((axMap stepSig (primTerm P b syn bev) A).subst
                  (Subst.liftN (fun v => axMap stepSig (primTerm P b syn bev) (σ v)) m))
            rw [ih, ← axMap_subst]; congr 1; congr 1; funext v
            cases v using Fin.addCases with
            | left u => rw [Subst.liftN_castAdd, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.wkN_eq_rename, axMap_rename]
            | right r => rw [Subst.liftN_var, Subst.liftN_var]; rfl
        have hLiftNInstL : ∀ {a₁ b₁ : Nat} (σ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length a₁ b₁) (m : Nat) (v : Var (a₁ + m)),
            (Subst.liftN σ m v){rLs} = Subst.liftN (fun u => (σ u){rLs}) m v := by
          intro a₁ b₁ σ m; induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro v; cases v using Fin.lastCases with
            | last => simp [Subst.liftN, Subst.lift_last]
            | cast v => simp only [Subst.liftN, Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.instL_rename, ihm]
        have hSubstNInstL : ∀ {a₁ b₁ k : Nat} (σ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length a₁ b₁)
            (Θ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length a₁ (a₁ + k)),
            (Ctx.substN σ k Θ){rLs} = Ctx.substN (fun v => (σ v){rLs}) k Θ{rLs} := by
          intro a₁ b₁ k σ Θ; induction Θ using Tele.addInduction with
          | nil => rfl
          | snoc m Θ' A ih =>
            change (Ctx.substN σ m Θ'){rLs}.snoc ((A.subst (σ.liftN m)){rLs}) =
              (Ctx.substN (fun v => (σ v){rLs}) m Θ'{rLs}).snoc (A{rLs}.subst (Subst.liftN (fun v => (σ v){rLs}) m))
            rw [ih, Expr.instL_subst]; congr 1; congr 1; funext v; exact hLiftNInstL σ m v
        rw [primMapCtx, axMapCtx_append, Ctx.instL_append]
        congr 1
        · exact congrArg (InstLevel.inst rLs) (axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params)
        · rw [hcastAx, hcastInst]
          have hAuxP : (E₁.get .here).block.auxParams .here a rLs .var =
              fun q => (auxParams P b syn bev a q){rLs} := by
            funext q
            have h := Layered.Check.auxParams_here_var P.E I a rLs Subst.id q
            rwa [Expr.subst_id] at h
          change Tele.castEnd _
              ((axMapCtx stepSig (primTerm P b syn bev) (Ctx.substN e.d (e.J.nindices e.sort)
                ((((P.E.get e.η).block.indices e.sort).map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}))){rLs}) =
            Tele.castEnd _
              (Ctx.substN ((E₁.get .here).block.auxParams .here a rLs .var) (e.J.nindices e.sort)
                (((E₁.get (.there e.η)).block.indices e.sort){fun k : Fin e.J.nlevels => (e.us k){rLs}}))
          congr 1
          rw [hAxSubstN, hSubstNInstL, hAuxP, ← Ctx.map_instL, axMapCtx_of_prefix, Ctx.map_instL, Ctx.instL_instL]
          congr 1
          change (((P.E.get e.η).block.indices e.sort).map stepSig){fun k : Fin e.J.nlevels => (e.us k){rLs}} =
            (((P.E.get e.η).map stepSig).block.indices e.sort){fun k : Fin e.J.nlevels => (e.us k){rLs}}
          rw [Entry.block_map]; rfl
      rw [hL1, hR1] at h1
      exact h1
  exact ctxEquiv_trans hEq_cast (hIdxAlignAux sSort (fromSortIdx_toSortIdx b.types.length syn.registry.length j).symm hnidx)

/-! ### 2a. `blockRoles` lookups and `localMapT`/`Reads` utilities -/

theorem blockRoles_indDecor_here (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    (blockRoles P b syn bev).indDecor .here = some (blockDecor P b syn bev) := rfl

theorem blockRoles_coord_of_mem (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n : Name} {rc : RoleCoord (ζ := P.ζ.snoc (.inductive (blockSig P b syn bev)))}
    (hmem : (n, rc) ∈ blockCoords P b syn bev) :
    (blockRoles P b syn bev).coord n = some rc := by
  have hnd : ((blockCoords P b syn bev).map Prod.fst).Nodup := by
    rw [blockCoords_map_fst]; exact blockRowNames_nodup hlay
  have hlk : blockBind P b syn bev n = some rc := list_lookup_of_mem_nodup hnd hmem
  simp [blockRoles, Roles.snocInd, hlk, Option.orElse]

theorem blockRoles_coord_former (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (s : Fin b.types.length) :
    (blockRoles P b syn bev).coord (b.types[s]).sig.name = some (.ind .here s) := by
  apply blockRoles_coord_of_mem P b syn bev hlay
  simp only [blockCoords, List.mem_append, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inl ⟨s, rfl⟩))

theorem blockRoles_coord_ctor (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    (blockRoles P b syn bev).coord ((b.types[s]).ctors[c]).sig.name = some (.ctor .here s c) := by
  apply blockRoles_coord_of_mem P b syn bev hlay
  simp only [blockCoords, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨s, c, rfl⟩))

theorem blockRoles_coord_primRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (s : Fin b.types.length) :
    (blockRoles P b syn bev).coord (.str (b.types[s]).sig.name "rec") = some (.recr .here (.inl s)) := by
  apply blockRoles_coord_of_mem P b syn bev hlay
  simp only [blockCoords, List.mem_append, List.mem_ofFn]
  exact Or.inl (Or.inr ⟨s, rfl⟩)

theorem blockRoles_coord_auxRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (h0 : 0 < b.types.length) (a : Fin syn.registry.length) :
    (blockRoles P b syn bev).coord (.str (b.types[0]'h0).sig.name s!"rec_{a.val + 1}") =
      some (.recr .here (.inr a)) := by
  apply blockRoles_coord_of_mem P b syn bev hlay
  have h0some : b.types[0]? = some (b.types[0]'h0) := List.getElem?_eq_getElem h0
  simp only [blockCoords, h0some, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨a, rfl⟩

theorem headSpec_saturate_beta {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (H : HeadSpec ζ ℓ) (xs : Fin H.arity → Expr ζ ℓ n)
    (hTele : E[H.tele] ⊢ ok) (hBody : E[H.tele] ⊢ H.body : H.ret)
    (hxs : E[Γ] ⊢ xs ⊣ H.tele) :
    E[Γ] ⊢ H.term.wkClosed.apps xs ≡ H.body.subst xs : H.ret.subst xs := by
  have htwf : TeleWF E (fun _ => True) .nil H.tele := by
    have hgo : ∀ {k : Nat} (Δ : Ctx ζ ℓ 0 k), (E[Δ] ⊢ ok) → TeleWF E (fun _ => True) .nil Δ := by
      intro k Δ; induction Δ with
      | nil => intro _; exact .nil
      | snoc Δ' A ih =>
        intro h; cases h with | snoc h' hA =>
        obtain ⟨u, hA⟩ := hA; exact .snoc (ih h') ⟨u, trivial, by simpa using hA⟩
    exact hgo H.tele hTele
  obtain ⟨u, hRet⟩ := hBody.regular
  exact ctx_lam_wkClosed_apps_beta_R H.tele H.body H.ret xs htwf hRet hBody hxs

theorem localMapT_prefix_le {xs₁ xs₂ : List Nat} {n₁ n₂ : Nat}
    (h₁ : xs₁.length = n₁) (h₂ : xs₂.length = n₂) (hle : n₁ ≤ n₂)
    (hpref : ∃ rest, xs₂ = xs₁ ++ rest) :
    ∀ x v, localMapT xs₁ n₁ x = some v → localMapT xs₂ n₂ x = some (Fin.castLE hle v) := by
  obtain ⟨rest, rfl⟩ := hpref
  intro x v hv
  simp only [localMapT] at hv ⊢
  cases hidx : xs₁.idxOf? x with
  | none => simp [hidx] at hv
  | some i =>
    simp only [hidx] at hv
    split at hv
    · rename_i hi
      cases hv
      obtain ⟨hi1, hget, hfirst⟩ := List.idxOf?_eq_some_iff.mp hidx
      have hidx2 : (xs₁ ++ rest).idxOf? x = some i := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨by simp; omega, by rw [List.getElem_append_left hi1]; exact hget, fun j hj => ?_⟩
        rw [List.getElem_append_left (Nat.lt_trans hj hi1)]
        exact hfirst j hj
      have hi2 : i < n₂ := Nat.lt_of_lt_of_le hi hle
      simp [hidx2, hi2]
    · cases hv

/-- Transport `TypeEq` across `CtxEquiv` from left to right. -/
theorem ctxEquiv_typeEq_toRight {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n}
    (hEq : CtxEquiv E Γ₁ Γ₂) (h : E[Γ₁] ⊢ A ≡ B typ) : E[Γ₂] ⊢ A ≡ B typ := by
  have hgo : ∀ {X Y : Expr ζ ℓ n}, (E[Γ₁] ⊢ X ≡ Y typ) → E[Γ₂] ⊢ X ≡ Y typ := by
    intro X Y hXY; induction hXY with
    | single h1 => obtain ⟨u, hd⟩ := h1; exact .single ⟨u, ctxEquiv_toRight hEq hd⟩
    | tail _ h1 ih => obtain ⟨u, hd⟩ := h1; exact .tail ih ⟨u, ctxEquiv_toRight hEq hd⟩
  exact hgo h

/-- Transport `TypeEq` across `CtxEquiv` from right to left. -/
theorem ctxEquiv_typeEq_toLeft {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n}
    (hEq : CtxEquiv E Γ₁ Γ₂) (h : E[Γ₂] ⊢ A ≡ B typ) : E[Γ₁] ⊢ A ≡ B typ :=
  ctxEquiv_typeEq_toRight (ctxEquiv_symm hEq) h

/-- Specialization of `teleReads_ofTypes_ctxEquiv` when each binder `k : Fin K` already reads in
the base context `Γ` as `e_k ≡ f k` (weakening automatically across `Δ_k` via `reads_rename_ofCtx`). -/
theorem teleReads_ofTypes_ctxEquiv_wk {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n K : Nat} {pref : List Nat} (hlen : pref.length = n)
    {Γ Γ_tgt : Ctx ζ ps.length 0 n}
    {bs : List (OpenBinderH GenHead)} {f : Fin K → Expr ζ ps.length n}
    (hbsLen : bs.length = K)
    (hndAll : (pref ++ bs.map Prod.fst).Nodup)
    (hEq0 : CtxEquiv E Γ Γ_tgt)
    (hΓ : E[Γ] ⊢ ok)
    (hTgtWF : E[Γ_tgt ++ Ctx.ofTypes f] ⊢ ok)
    (hbase : ∀ k : Fin K,
      ∃ (tA : Term) (A' : Expr ζ ps.length n),
        (bs[k.val]'(by omega)).2.ClosedAt 0 ∧
        GenTerm.toTerm? (bs[k.val]'(by omega)).2 = some tA ∧
        Reads E .all ρ ps hnd (LocalContext.ofCtx Γ) (localMapT pref n) tA A' ∧
        (E[Γ_tgt] ⊢ A' ≡ f k typ)) :
    ∃ Δ : Ctx ζ ps.length n (n + K),
      TeleReads E .all ρ ps hnd pref hlen Γ bs Δ ∧
      CtxEquiv E (Γ ++ Δ) (Γ_tgt ++ Ctx.ofTypes f) := by
  have hOfTakeWF : ∀ (m : Nat) (hm : m ≤ K),
      E[Γ_tgt ++ Ctx.ofTypes (fun j : Fin m => f ⟨j.val, by omega⟩)] ⊢ ok := by
    have hgo : ∀ (d m : Nat) (hdm : m + d = K),
        E[Γ_tgt ++ Ctx.ofTypes (fun j : Fin m => f ⟨j.val, by omega⟩)] ⊢ ok := by
      intro d; induction d with
      | zero =>
        intro m hdm; subst hdm; simpa using hTgtWF
      | succ d ih =>
        intro m hdm
        have h1 := ih (m + 1) (by omega)
        cases h1 with
        | snoc h' _ => exact h'
    intro m hm; exact hgo (K - m) m (by omega)
  refine teleReads_ofTypes_ctxEquiv (hlen := hlen) hbsLen hndAll hEq0 (fun k Δ_k hEq_k => ?_)
  obtain ⟨tA, A', hcl, htA, hrd, hconv⟩ := hbase k
  have hΔkWF : E[Γ ++ Δ_k] ⊢ ok := ctxEquiv_wf_left hEq_k (hOfTakeWF k.val k.isLt.le)
  have hconvΓ : E[Γ] ⊢ A' ≡ f k typ := ctxEquiv_typeEq_toLeft hEq0 hconv
  have hA'Ty : ∃ u, E[Γ] ⊢ A' : .sort u := by
    have hgo : ∀ {X Y : Expr ζ ps.length n}, (E[Γ] ⊢ X ≡ Y typ) → ∃ u, E[Γ] ⊢ X : .sort u := by
      intro X Y hXY; induction hXY with
      | single h => obtain ⟨u, hd⟩ := h; exact ⟨u, hd.left⟩
      | tail _ _ ih => exact ih
    exact hgo hconvΓ
  obtain ⟨uA, hA'Ty⟩ := hA'Ty
  let r : Ren n (n + k.val) := Fin.castLE (Nat.le_add_right n k.val)
  have hrWF : E[Γ ++ Δ_k] ⊢ (fun v => .var (r v)) ⊣ Γ := by
    intro v
    have hv := hΔkWF.var (r v)
    have hget : (Γ ++ Δ_k).get (r v) = (Γ.get v).rename r := by
      have hL := Ctx.get_eq_entry_rename (Γ ++ Δ_k) (r v) v.val (by have := v.isLt; omega) rfl
      have hR := Ctx.get_eq_entry_rename Γ v v.val v.isLt rfl
      rw [hL, hR, Ctx.entry_append_left _ _ (Nat.zero_le _) v.isLt, Expr.rename_rename]; congr 1
    rw [hget, ← Expr.subst_vars] at hv
    exact hv
  have hlenK : (pref ++ (bs.take k.val).map Prod.fst).length = n + k.val := by
    simp [hlen, List.length_take, hbsLen, k.isLt.le]
  have hrdWk : Reads E .all ρ ps hnd (LocalContext.ofCtx (Γ ++ Δ_k))
      (localMapT (pref ++ (bs.take k.val).map Prod.fst) (n + k.val)) tA (A'.rename r) :=
    reads_rename_ofCtx hE r (genTerm_toTerm?_closedAt_rb htA hcl) hΓ hrWF
      (localMapT_prefix_le hlen hlenK (Nat.le_add_right n k.val) ⟨(bs.take k.val).map Prod.fst, rfl⟩)
      hrd hA'Ty
  have hconvWk : E[Γ ++ Δ_k] ⊢ A'.rename r ≡ (f k).wkN k.val typ := by
    have hwkEq : (f k).wkN k.val = (f k).rename r := by
      rw [Expr.wkN_eq_rename]; congr 1
    rw [hwkEq]
    have hgo : ∀ {X Y : Expr ζ ps.length n}, (E[Γ] ⊢ X ≡ Y typ) →
        E[Γ ++ Δ_k] ⊢ X.rename r ≡ Y.rename r typ := by
      intro X Y hXY; induction hXY with
      | single h =>
        obtain ⟨u, hd⟩ := h
        have h1 := hd.substitution hrWF
        rw [Expr.subst_vars, Expr.subst_vars] at h1
        exact .single ⟨u, h1⟩
      | tail _ h ih =>
        obtain ⟨u, hd⟩ := h
        have h1 := hd.substitution hrWF
        rw [Expr.subst_vars, Expr.subst_vars] at h1
        exact .tail ih ⟨u, h1⟩
    exact hgo hconvΓ
  exact ⟨tA, A'.rename r, hcl, htA, hrdWk, hconvWk⟩

theorem localMapT_getElem_nodup {xs : List Nat} {n : Nat} (hnd : xs.Nodup) (hlen : xs.length = n)
    (i : Fin n) :
    localMapT xs n (xs[i.val]'(by omega)) = some i := by
  have hi : i.val < xs.length := by omega
  have hidx : xs.idxOf? (xs[i.val]'hi) = some i.val := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hi, rfl, fun j hj hEq => ?_⟩
    have := (List.Nodup.getElem_inj_iff hnd).mp hEq
    omega
  simp [localMapT, hidx, i.isLt]

theorem reads_apps_fin {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m k : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {tf : Term} {ef : Expr ζ ps.length n} {ts : List Term} {es : Fin k → Expr ζ ps.length n}
    (hts : ts.length = k)
    (hf : Reads E R ρ ps hnd Ξ φ tf ef)
    (hargs : ∀ i : Fin k, Reads E R ρ ps hnd Ξ φ (ts[i.val]'(by omega)) (es i)) :
    Reads E R ρ ps hnd Ξ φ (ts.foldl Term.app tf) (ef.apps es) := by
  induction k generalizing ts ef tf with
  | zero =>
    cases ts with
    | nil => simpa [Expr.apps_zero] using hf
    | cons _ _ => simp at hts
  | succ k ih =>
    have hne : ts ≠ [] := by intro h; subst h; simp at hts
    have hts' : ts = ts.dropLast ++ [ts.getLast hne] := (List.dropLast_append_getLast hne).symm
    have hdlLen : ts.dropLast.length = k := by simp [hts]
    rw [hts', List.foldl_append, List.foldl_cons, List.foldl_nil, Expr.apps_last]
    refine .app (ih hdlLen hf (fun i => ?_)) ?_
    · have h1 := hargs i.castSucc
      have hget : ts.dropLast[i.val]'(by omega) = ts[i.val]'(by omega) :=
        List.getElem_dropLast (by omega)
      rwa [hget]
    · have h1 := hargs (Fin.last k)
      have hget : ts.getLast hne = ts[k]'(by omega) := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      rwa [hget]

theorem openTerm_spine_apps_rb {Hd : Type} (hd : OpenTermH Hd)
    (hhd : hd.spine = (hd, List.nil)) :
    ∀ xs : List (OpenTermH Hd), (hd.apps xs).spine = (hd, xs) := by
  have hgo : ∀ (f : OpenTermH Hd) (xs : List (OpenTermH Hd)),
      (f.apps xs).spine = (f.spine.1, f.spine.2 ++ xs) := by
    intro f xs; induction xs generalizing f with
    | nil => simp [OpenTermH.apps]
    | cons x xs ih =>
      simp only [OpenTermH.apps, List.foldl_cons] at ih ⊢
      rw [ih]; simp [OpenTermH.spine, List.append_assoc]
  intro xs; rw [hgo, hhd]; rfl

theorem genTerm_toTerm?_free_vars (bs : List (OpenBinderH GenHead)) :
    List.Forall₂ (fun g t => GenTerm.toTerm? g = some t)
      (OpenTermH.vars bs) (bs.map fun p => Term.free p.1) := by
  induction bs with
  | nil => exact .nil
  | cons p bs ih => exact .cons rfl ih

theorem genTerm_toTerm?_mapM_free_vars (bs : List (OpenBinderH GenHead)) :
    (OpenTermH.vars bs).mapM GenTerm.toTerm? = some (bs.map fun p => Term.free p.1) := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    simp only [OpenTermH.vars, List.map_cons, List.mapM_cons, GenTerm.toTerm?, Bind.bind,
      Option.bind_some]
    rw [show List.map (fun b : OpenBinderH GenHead => OpenTermH.free b.1) bs = OpenTermH.vars bs from rfl, ih]
    rfl

theorem restoreExprT_free_vars (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (bs : List (OpenBinderH GenHead)) :
    (OpenTermH.vars bs).mapM (restoreExprT P template recName) = some (OpenTermH.vars bs) := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    simp only [OpenTermH.vars, List.map_cons, List.mapM_cons, restoreExprT_free, Bind.bind,
      Option.bind_some]
    rw [show List.map (fun b : OpenBinderH GenHead => OpenTermH.free b.1) bs = OpenTermH.vars bs from rfl, ih]
    rfl

/-! ### 2b. `restore_indices_tele` and `restore_major_term` -/

/-- Restore `(syn.genSorts j).indices` in any well-formed context `Γ` whose first `np` binders
are equivalent to `params{rLs}`. -/
theorem restore_indices_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry))
    {n_ctx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∃ rest, pref = syn.genP.map Prod.fst ++ rest)
    (hfresh : ∀ x ∈ (syn.genSorts j).indices, x.1 ∉ pref)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay}) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let sSort := toSortIdx b.types.length syn.registry.length j
    ∃ Δ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx
        (n_ctx + (blockSig P b syn bev).allNindices sSort),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ (syn.genSorts j).indices Δ ∧
      CtxEquiv E₁ (Γ ++ Δ)
        (Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))) := by
  intro I E₁ ρ₁ rLs hnd_rec sSort
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  obtain ⟨Δ₀, htr₀, hEq₀⟩ := restore_indices_tele_base P b syn bev hlay j
  have hB := hE₁.inductiveWF .here
  have hΓ_tgt : E₁[Γ_tgt] ⊢ ok := ctxEquiv_wf_right hEq hΓ
  have hAllIdxWF : E₁[(E₁.get .here).block.params{rLs} ++ E₁.allIndexTele .here rLs sSort .var] ⊢ ok := by
    have hPwf : E₁[(E₁.get .here).block.params{rLs}] ⊢ ok := by
      simpa using (hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
    cases hs : sSort with
    | inl s =>
      have h1 := (hB.indices s).instLevel (Q := fun _ => True) rLs fun _ => trivial
      have hsubId : ∀ {k : Nat} (Θ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + k)),
          Ctx.substN (fun v => .var v) k Θ = Θ := by
        intro k Θ; induction Θ using Tele.addInduction with
        | nil => rfl
        | snoc m Θ' A ih =>
          change (Ctx.substN (fun v => .var v) m Θ').snoc (A.subst (Subst.liftN Subst.id m)) = Θ'.snoc A
          rw [ih, Subst.liftN_id, Expr.subst_id]
      change E₁[(E₁.get .here).block.params{rLs} ++
        Ctx.substN (fun v => .var v) _ (((E₁.get .here).block.indices s){rLs})] ⊢ ok
      rw [hsubId]; exact h1.appendCtxWF hPwf
    | inr a =>
      let e := bev.entry a
      let us' : Fin e.J.nlevels → Level syn.recUniverses.length := fun k => (e.us k){rLs}
      have haux := hE₁.inductiveWF (.there e.η)
      have h2 := (haux.indices e.sort).instLevel (Q := fun _ => True) us' fun _ => trivial
      have hPaux : E₁[(E₁.get .here).block.params{rLs}] ⊢
          (E₁.get .here).block.auxParams .here a rLs .var ⊣
          (E₁.get (.there e.η)).block.params{us'} := by
        apply params_substWF
        intro q
        exact hB.auxParams_typed a q (fun p => by
          have hv := hPwf.var p
          have hget : ((E₁.get .here).block.params{rLs}).get p =
              (E₁.get .here).block.paramType rLs .var p := by
            unfold Inductive.paramType
            rw [Ctx.get_eq_entry_rename _ p p.val p.isLt rfl, Ctx.entry_instL, ← Expr.subst_vars]
          rwa [hget] at hv)
      have hIdxWF : E₁[(E₁.get (.there e.η)).block.params{us'} ++
          ((E₁.get (.there e.η)).block.indices e.sort){us'}] ⊢ ok :=
        h2.appendCtxWF (by simpa using (haux.params.instLevel (Q := fun _ => True) us' fun _ => trivial).appendCtxWF .nil)
      have hSubWF : E₁[(E₁.get .here).block.params{rLs} ++
          Ctx.substN ((E₁.get .here).block.auxParams .here a rLs .var) (e.J.nindices e.sort)
            (((E₁.get (.there e.η)).block.indices e.sort){us'})] ⊢ ok :=
        ctxWF_substN_rb hPwf hPaux hIdxWF
      have hcastWF : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
          (T : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₁),
          (E₁[(E₁.get .here).block.params{rLs} ++ T] ⊢ ok) →
          (E₁[(E₁.get .here).block.params{rLs} ++ T.castEnd hm] ⊢ ok) := by
        intro _ _ hm _ h; subst hm; exact h
      exact hcastWF _ _ hSubWF
  have hΔ₀WF : E₁[(E₁.get .here).block.params{rLs} ++ Δ₀] ⊢ ok := ctxEquiv_wf_left hEq₀ hAllIdxWF
  let r : Ren bev.fe.np n_ctx := Fin.castLE hnp_le
  have hSubP_Γ : E₁[Γ] ⊢ (fun v => .var (r v)) ⊣ (E₁.get .here).block.params{rLs} := fun q =>
    ctxEquiv_toLeft hEq (hSubP q)
  have htr_ren := htr₀.rename hE₁ r hlen hΔ₀WF hΓ hSubP_Γ
    (localMapT_prefix_le hPlen hlen hnp_le hprefP) hfresh
  have hlenEq : (syn.genSorts j).indices.length = (blockSig P b syn bev).allNindices sSort := by
    have h1 := htr₀.length_eq; dsimp only [sSort]; omega
  have hcastTR : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx m₁),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ (syn.genSorts j).indices D →
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ (syn.genSorts j).indices (D.castEnd hm) := by
    intro _ _ hm _ h; subst hm; exact h
  have hΔ_cast_eq : (Ctx.renameN r (Δ₀.castEnd htr₀.length_eq)).castEnd (congrArg (n_ctx + ·) hlenEq) =
      Ctx.renameN r Δ₀ := by
    have hgo : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (hm2 : bev.fe.np + m₁ = bev.fe.np + m₂)
        (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + m₂)),
        (Ctx.renameN r (D.castEnd hm2.symm)).castEnd (congrArg (n_ctx + ·) hm) = Ctx.renameN r D := by
      intro _ _ hm _ _; subst hm; rfl
    exact hgo hlenEq (congrArg (bev.fe.np + ·) hlenEq) Δ₀
  refine ⟨Ctx.renameN r Δ₀, hΔ_cast_eq ▸ hcastTR (congrArg (n_ctx + ·) hlenEq) _ htr_ren, ?_⟩
  have hWF1 : E₁[Γ ++ Ctx.substN (fun v => .var (r v)) _ Δ₀] ⊢ ok := ctxWF_substN_rb hΓ hSubP_Γ hΔ₀WF
  have hCE1 := ctxEquiv_substN hΓ hSubP_Γ hEq₀ hWF1
  have hCE := ctxEquiv_trans hCE1 (ctxEquiv_append_same_right hEq (ctxEquiv_wf_right hCE1 hWF1))
  rw [ctx_substN_var_eq_renameN, ctx_substN_var_eq_renameN] at hCE
  have hIdxRen : Ctx.renameN r (E₁.allIndexTele .here rLs sSort .var) =
      E₁.allIndexTele .here rLs sSort (fun q => .var (r q)) := by
    rw [← ctx_substN_var_eq_renameN]
    have h := Env.allIndexTele_subst (E := E₁) (η := .here) (ls := rLs) (s := sSort)
      (ps := .var) (σ := fun q => .var (r q))
    simpa only [Expr.subst_var] using h
  rwa [hIdxRen] at hCE

open scoped Model.ProofParts

private theorem reads_ind_head {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {n : Name} {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (hco : ρ.coord n = some (.ind η s)) :
    ρ.head n (List.ofFn ls) = some (indHeadSpec E η s ls).term := by
  simp only [Roles.head, Bind.bind, hco, Option.bind_some, Roles.denote, listToFinFun,
    List.length_ofFn, ↓reduceDIte, Option.map_some, Option.some.injEq]
  congr 1; congr 1; funext k; simp

start_proof restore_major_term_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (j : Fin (memberCountT b syn.registry))
    {n_ctx n_idx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx) (hnd_pref : pref.Nodup)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∀ q : Fin bev.fe.np, pref[q.val]'(by omega) = (syn.genP[q.val]'(by
      have := bev.reads.2.2.2.2.2.2.1.1; omega)).1)
    (hidx_le : n_idx + (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j) ≤ n_ctx)
    (hprefIdx : ∀ i : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j)),
      pref[n_idx + i.val]'(by omega) = ((syn.genSorts j).indices[i.val]'(by
        have h1 := blockSig_allNindices_toSortIdx P b syn bev j
        have h2 := (bev.reads.2.2.2.2.2.2.2 j).1
        omega)).1)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay})
    (hIdxTy : ∀ i : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j)),
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        (.var ⟨n_idx + i.val, by omega⟩ : Expr _ syn.recUniverses.length n_ctx) :
        ((P.E.snoc (.inductive (blockOf P b syn bev))).allIndexTele .here (recLs P b syn bev hlay)
          (toSortIdx b.types.length syn.registry.length j) (fun q => .var (Fin.castLE hnp_le q))
          |>.entry (p := n_ctx + i.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin i.val => .var ⟨n_idx + prev.val, by omega⟩)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let M := restoreMaps b syn ctorNames
    let sSort := toSortIdx b.types.length syn.registry.length j
    let blockLs := syn.universes.map ULevel.param
    let majorG := OpenTermH.apps (.const (syn.genSorts j).family blockLs)
      (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices)
    let ps : Fin (blockSig P b syn bev).nparams → Expr _ syn.recUniverses.length n_ctx :=
      fun q => .var (Fin.castLE hnp_le q)
    let is : Fin ((blockSig P b syn bev).allNindices sSort) → Expr _ syn.recUniverses.length n_ctx :=
      fun i => .var ⟨n_idx + i.val, by have hi := i.isLt; dsimp [sSort] at hi; omega⟩
    ∃ (g_maj : GenTerm) (t_maj : Term)
      (e_maj : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx),
      restoreExprT syn.genP M.template M.recName majorG = some g_maj ∧
      g_maj.ClosedAt 0 ∧
      GenTerm.toTerm? g_maj = some t_maj ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx) t_maj e_maj ∧
      (E₁[Γ_tgt] ⊢ e_maj ≡ (E₁.get .here).block.sortType .here sSort rLs ps is : .sort bev.fe.level{rLs}) := by
  intro I E₁ ρ₁ rLs hnd_rec M sSort blockLs majorG ps is
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hPlen : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  have hIdxLen : (syn.genSorts j).indices.length = (blockSig P b syn bev).allNindices sSort := by
    have h1 := blockSig_allNindices_toSortIdx P b syn bev j
    have h2 := (bev.reads.2.2.2.2.2.2.2 j).1
    dsimp only [sSort]; omega
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hgenSorts, _, _, _, _, _⟩ := hgen
  have hfam := (hgenSorts j).1
  have hpsRd : ∀ q : Fin bev.fe.np,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
        ((syn.genP.map fun p => Term.free p.1)[q.val]'(by simp [hPlen])) (ps q) := by
    intro q
    simp only [List.getElem_map]
    have h1 := localMapT_getElem_nodup hnd_pref hlen (Fin.castLE hnp_le q)
    simp only [Fin.val_castLE] at h1
    rw [hprefP q] at h1
    exact .free h1
  have hisRd : ∀ i : Fin ((blockSig P b syn bev).allNindices sSort),
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
        (((syn.genSorts j).indices.map fun p => Term.free p.1)[i.val]'(by simp [hIdxLen])) (is i) := by
    intro i
    simp only [List.getElem_map]
    have hi : i.val < (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j) := i.isLt
    have h1 := localMapT_getElem_nodup hnd_pref hlen ⟨n_idx + i.val, by omega⟩
    rw [hprefIdx i] at h1
    exact .free h1
  have hpsTy : ∀ q : Fin (blockSig P b syn bev).nparams,
      E₁[Γ_tgt] ⊢ ps q : (E₁.get .here).block.paramType rLs ps q := by
    intro q
    have hv := hSubP q
    have hget : ((E₁.get .here).block.params{rLs}).get q =
        ((Ctx.entry (E₁.get .here).block.params (p := q.val) (Nat.zero_le _) q.isLt){rLs}).rename
          (Fin.castLE q.isLt.le) := by
      rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, Ctx.entry_instL]
    rw [hget, Expr.rename_subst] at hv
    unfold Inductive.paramType
    convert hv using 2; funext u; simp [Subst.precomp]; rfl
  have hmajorCl : majorG.ClosedAt 0 := by
    have hgo : ∀ (f : GenTerm) (xs : List GenTerm), f.ClosedAt 0 → (∀ x ∈ xs, x.ClosedAt 0) →
        (f.apps xs).ClosedAt 0 := by
      intro f xs; induction xs generalizing f with
      | nil => intro hf _; exact hf
      | cons x xs ih =>
        intro hf hxs
        exact ih (.app f x) ⟨hf, hxs x List.mem_cons_self⟩ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    apply hgo (.const (syn.genSorts j).family blockLs) _ trivial
    intro x hx
    rcases List.mem_append.mp hx with h1 | h1 <;>
    · simp only [OpenTermH.vars, List.mem_map] at h1
      obtain ⟨_, _, rfl⟩ := h1; trivial
  have hsp : majorG.spine = (.const (syn.genSorts j).family blockLs,
      OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices) :=
    openTerm_spine_apps_rb (.const (syn.genSorts j).family blockLs) rfl _
  suffices hgoS : ∀ (sS : Fin b.types.length ⊕ Fin syn.registry.length)
      (_ : j = fromSortIdx b.types.length syn.registry.length sS)
      (hn : (blockSig P b syn bev).allNindices sSort = (blockSig P b syn bev).allNindices sS),
      ∃ (g_maj : GenTerm) (t_maj : Term)
        (e_maj : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx),
        restoreExprT syn.genP M.template M.recName majorG = some g_maj ∧
        g_maj.ClosedAt 0 ∧
        GenTerm.toTerm? g_maj = some t_maj ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx) t_maj e_maj ∧
        (E₁[Γ_tgt] ⊢ e_maj ≡ (E₁.get .here).block.sortType .here sS rLs ps
          (fun i => is (i.cast hn.symm)) : .sort bev.fe.level{rLs}) by
    obtain ⟨g_maj, t_maj, e_maj, hrest, hcl, htoT, hrd, hconv⟩ :=
      hgoS sSort (fromSortIdx_toSortIdx b.types.length syn.registry.length j).symm rfl
    exact ⟨g_maj, t_maj, e_maj, hrest, hcl, htoT, hrd, by simpa using hconv⟩
  intro sS hjFrom hn
  cases sS
  all_goals clear * - hB hfam hpsTy hmajorCl hsp hE₁ hPlen hIdxLen hpsRd hisRd hjFrom hn hSubP hIdxTy hΓ hEq
              hnd_pref hlen hprefP hidx_le hprefIdx

resume_proof restore_major_term_parts := by
  rename_i s
  have hjEq : j = Fin.castAdd syn.registry.length s := hjFrom
  have hsSortEq : sSort = .inl s := by dsimp only [sSort]; rw [hjFrom, toSortIdx_fromSortIdx]
  have hfamS : (syn.genSorts j).family = .name (b.types[s]).sig.name := by
    have hfam1 := hfam
    rw [hjEq] at hfam1
    simp only [famHead, memberHeadT, s.isLt, ↓reduceDIte, Fin.val_castAdd, Option.map_some,
      SessionHead.toGen, Option.some.injEq] at hfam1
    rw [hjEq]; exact hfam1
  have hnoPriv : genTermNoPriv majorG := by
    dsimp only [majorG]
    rw [hfamS, genTermNoPriv_apps_iff]
    refine ⟨trivial, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h1 | h1 <;>
    · simp only [OpenTermH.vars, List.mem_map] at h1
      obtain ⟨_, _, rfl⟩ := h1; trivial
  have hrestEq : restoreExprT syn.genP M.template M.recName majorG = some majorG :=
    restoreExprT_eq_of_noPriv syn.genP M.template M.recName (fun _ => ⟨rfl, rfl⟩) hnoPriv
  have hhdTerm : GenTerm.toTerm? (.const (syn.genSorts j).family blockLs) =
      some (.const (b.types[s]).sig.name blockLs) := by rw [hfamS]; rfl
  have hargsTerm : (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices).mapM GenTerm.toTerm? =
      some ((syn.genP.map fun p => Term.free p.1) ++ ((syn.genSorts j).indices.map fun p => Term.free p.1)) := by
    rw [list_mapM_append_iff]
    exact ⟨_, _, genTerm_toTerm?_mapM_free_vars syn.genP, genTerm_toTerm?_mapM_free_vars (syn.genSorts j).indices, rfl⟩
  have htoT : GenTerm.toTerm? majorG =
      some (((syn.genP.map fun p => Term.free p.1) ++ ((syn.genSorts j).indices.map fun p => Term.free p.1)).foldl
        Term.app (.const (b.types[s]).sig.name blockLs)) :=
    genTerm_toTerm?_apps hhdTerm hargsTerm
  clear * - hrestEq hmajorCl htoT hIdxTy hSubP hE₁ hn hsSortEq hPlen hIdxLen hpsRd hisRd

resume_proof restore_major_term_parts := by
  let H := indHeadSpec E₁ .here s rLs
  have hhd := reads_ind_head rLs (blockRoles_coord_former P b syn bev hlay s)
  have hhdRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
      (.const (b.types[s]).sig.name blockLs) H.term.wkClosed :=
    .const (blockLevels_denotes P b syn bev hlay) hhd
  have hargsRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
      (((syn.genP.map fun p => Term.free p.1) ++ ((syn.genSorts j).indices.map fun p => Term.free p.1)).foldl
        Term.app (.const (b.types[s]).sig.name blockLs))
      (H.term.wkClosed.apps (Fin.append ps (fun i => is (i.cast hn.symm)))) := by
    rw [List.foldl_append, Expr.apps_append]
    have h1 := reads_apps_fin (by simp [hPlen]) hhdRd hpsRd
    refine reads_apps_fin (by simp [hIdxLen, hn]) h1 (fun i => ?_)
    have h2 := hisRd (i.cast hn.symm)
    simpa using h2
  clear * - hrestEq hmajorCl htoT hargsRd hIdxTy hSubP hE₁ hn hsSortEq

resume_proof restore_major_term_parts := by
  have hHwf := indHeadSpec_wf (η := .here) (s := s) (ls := rLs) hE₁
  have hIdxSub : ∀ i : Fin ((blockSig P b syn bev).nindices s),
      E₁[Γ_tgt] ⊢ is (i.cast hn.symm) :
        (E₁.get .here).block.indexType rLs s ps (fun i' => is (i'.cast hn.symm)) i := by
    intro i
    have h1 := hIdxTy (i.cast hn.symm)
    have hIdxEnt : (E₁.allIndexTele .here rLs sSort ps).entry
          (p := n_ctx + (i.cast hn.symm).val) (Nat.le_add_right _ _)
          (Nat.add_lt_add_left (i.cast hn.symm).isLt _) =
        ((Ctx.entry ((E₁.get .here).block.indices s) (p := bev.fe.np + i.val)
          (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){rLs}).subst (Subst.liftN ps i.val) := by
      have hgo : ∀ (sX : (blockSig P b syn bev).SortIdx) (_ : sX = .inl s)
          (hni : (blockSig P b syn bev).allNindices sX = (blockSig P b syn bev).nindices s),
          (E₁.allIndexTele .here rLs sX ps).entry
            (p := n_ctx + (i.cast hni.symm).val) (Nat.le_add_right _ _)
            (Nat.add_lt_add_left (i.cast hni.symm).isLt _) =
          ((Ctx.entry ((E₁.get .here).block.indices s) (p := bev.fe.np + i.val)
            (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){rLs}).subst (Subst.liftN ps i.val) := by
        intro sX hsX hni; subst hsX
        change (Ctx.substN ps _ (((E₁.get .here).block.indices s){rLs})).entry _ _ = _
        rw [Ctx.entry_substN (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left i.isLt _),
          Ctx.entry_instL]
      exact hgo sSort hsSortEq hn
    rw [hIdxEnt, Expr.subst_subst] at h1
    unfold Inductive.indexType
    convert h1 using 2
    · funext v; cases v using Fin.addCases with
      | left q =>
        simp only [Subst.comp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst, Fin.append_left]
        rw [show Subst.precomp _ (Ren.wkN i.val) = Subst.id from
          funext fun u => by simp [Subst.precomp, Ren.wkN, Fin.append_left, Subst.id], Expr.subst_id]
      | right r =>
        simp only [Subst.comp, Subst.liftN_var, Expr.subst_var, Fin.append_right]; rfl
    · exact congrArg (InstLevel.inst rLs) (Ctx.proj_eq_entry i _)
  have hargSub : E₁[Γ_tgt] ⊢ Fin.append ps (fun i => is (i.cast hn.symm)) ⊣ H.tele := by
    intro v; cases v using Fin.addCases with
    | left q =>
      simp only [Fin.append_left]
      have hv := hSubP q
      have hget : H.tele.get (Fin.castAdd ((blockSig P b syn bev).nindices s) q) =
          (((E₁.get .here).block.params{rLs}).get q).rename (Fin.castAdd _) := by
        change ((E₁.get .here).block.params ++ (E₁.get .here).block.indices s){rLs}.get _ = _
        rw [Ctx.instL_append]
        have hL := Ctx.get_eq_entry_rename
          ((E₁.get .here).block.params{rLs} ++ ((E₁.get .here).block.indices s){rLs})
          (Fin.castAdd ((blockSig P b syn bev).nindices s) q) q.val (by have := q.isLt; omega) rfl
        have hR := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs}) q q.val q.isLt rfl
        rw [hL, hR, Expr.rename_rename, Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt]
        congr 1
      change E₁[Γ_tgt] ⊢ ps q : (H.tele.get (Fin.castAdd ((blockSig P b syn bev).nindices s) q)).subst _
      rw [hget, Expr.rename_subst]
      convert hv using 2
      funext u; simp [Subst.precomp, Fin.append_left]; rfl
    | right i =>
      simp only [Fin.append_right]
      have hv := hIdxSub i
      have hget : H.tele.get (Fin.natAdd (blockSig P b syn bev).nparams i) =
          ((Ctx.entry ((E₁.get .here).block.indices s) (p := bev.fe.np + i.val)
            (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){rLs}).rename
            (Fin.castLE (Nat.add_le_add_left i.isLt.le _)) := by
        change ((E₁.get .here).block.params ++ (E₁.get .here).block.indices s){rLs}.get _ = _
        rw [Ctx.instL_append]
        conv_lhs => rw [Ctx.get_eq_entry_rename _ _ (bev.fe.np + i.val) (by have := i.isLt; change _ < bev.fe.np + (blockSig P b syn bev).nindices s; omega) rfl,
          Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)]
        rw [Ctx.entry_instL]
      change E₁[Γ_tgt] ⊢ is (i.cast hn.symm) : (H.tele.get (Fin.natAdd (blockSig P b syn bev).nparams i)).subst _
      rw [hget, Expr.rename_subst]
      unfold Inductive.indexType at hv
      convert hv using 2
      · funext w; cases w using Fin.addCases with
        | left q => simp [Subst.precomp, Fin.append_left]
        | right prev =>
          simp only [Subst.precomp, Fin.append_right]
          have h1 : Fin.castLE (Nat.add_le_add_left i.isLt.le bev.fe.np) (Fin.natAdd bev.fe.np prev) =
              Fin.natAdd bev.fe.np (prev.castLE i.isLt.le) := Fin.ext (by simp)
          rw [h1, Fin.append_right]
      · exact congrArg (InstLevel.inst rLs) (Ctx.proj_eq_entry i _).symm
  have hsat := headSpec_saturate_beta H (Fin.append ps (fun i => is (i.cast hn.symm))) hHwf.1 hHwf.2 hargSub
  have hbodyEq : H.body.subst (Fin.append ps (fun i => is (i.cast hn.symm))) =
      (E₁.get .here).block.sortType .here (.inl s) rLs ps (fun i => is (i.cast hn.symm)) := by
    simp only [H, indHeadSpec, Inductive.sortType, Expr.subst_ind, Expr.subst_var]
    congr 1
    · funext v
      have hv : (⟨v.val, by have := v.isLt; omega⟩ : Fin (bev.fe.np + (blockSig P b syn bev).nindices s)) =
          Fin.castAdd ((blockSig P b syn bev).nindices s) v := Fin.ext rfl
      change Fin.append ps (fun i => is (i.cast hn.symm)) _ = _
      rw [hv, Fin.append_left]
    · funext v
      have hv : (⟨bev.fe.np + v.val, Nat.add_lt_add_left v.isLt bev.fe.np⟩ :
            Fin (bev.fe.np + (blockSig P b syn bev).nindices s)) =
          Fin.natAdd bev.fe.np v := Fin.ext rfl
      change Fin.append ps (fun i => is (i.cast hn.symm)) _ = _
      rw [hv, Fin.append_right]
  have hretEq : H.ret.subst (Fin.append ps (fun i => is (i.cast hn.symm))) = .sort bev.fe.level{rLs} := rfl
  have hsat' : E₁[Γ_tgt] ⊢ H.term.wkClosed.apps (Fin.append ps (fun i => is (i.cast hn.symm))) ≡
      (E₁.get .here).block.sortType .here (.inl s) rLs ps (fun i => is (i.cast hn.symm)) :
      .sort bev.fe.level{rLs} := by
    exact hbodyEq ▸ hretEq ▸ hsat
  exact ⟨majorG, _, _, hrestEq, hmajorCl, htoT, hargsRd, hsat'⟩

resume_proof restore_major_term_parts := by
  rename_i a
  have hjEq : j = Fin.natAdd b.types.length a := hjFrom
  have hsSortEq : sSort = .inr a := by dsimp only [sSort]; rw [hjFrom, toSortIdx_fromSortIdx]
  let e := bev.entry a
  have hfamA : (syn.genSorts j).family = .privFam a.val := by
    have hfam1 := hfam
    rw [hjEq] at hfam1
    have hnotlt : ¬ (b.types.length + a.val < b.types.length) := by omega
    simp only [famHead, memberHeadT, Fin.val_natAdd, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left,
      a.isLt, ↓reduceIte, Option.map_some, SessionHead.toGen, Option.some.injEq] at hfam1
    rw [hjEq]; exact hfam1
  have hPsub_Γ : E₁[(LocalContext.ofCtx Γ).toCtx] ⊢ (fun q => (ps q).subst (LocalContext.ofCtx Γ).letSubst) ⊣
      (E₁.get .here).block.params{rLs} := by
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst]
    intro q; simpa only [Expr.subst_id] using ctxEquiv_toLeft hEq (hSubP q)
  obtain ⟨g_hd, t_hd, hinst, ht_hd, hrd_hd⟩ := auxTemplate_reads_ind P b syn bev hlay a
    (Ξ := LocalContext.ofCtx Γ) (φ := localMapT pref n_ctx)
    (vs := OpenTermH.vars syn.genP) (ts := syn.genP.map fun p => Term.free p.1)
    (by simp [OpenTermH.vars, hPlen]) (genTerm_toTerm?_free_vars syn.genP)
    (by rw [localTele_ofCtx_toCtx]; exact hΓ) hpsRd hPsub_Γ
  have hrestEq : restoreExprT syn.genP M.template M.recName majorG =
      some (g_hd.apps (OpenTermH.vars (syn.genSorts j).indices)) := by
    have hsp' : majorG.spine = (.const (.privFam a.val) blockLs,
        OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices) := by
      rw [hsp, hfamA]
    rw [restoreExprT_const_spine syn.genP M.template M.recName hsp']
    have hmapM : (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices).mapM
        (restoreExprT syn.genP M.template M.recName) =
        some (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices) := by
      rw [list_mapM_append_iff]
      exact ⟨_, _, restoreExprT_free_vars .., restoreExprT_free_vars .., rfl⟩
    have hrecN : M.recName (.privFam a.val) = none := rfl
    have htplA : M.template (.privFam a.val) =
        some (auxTemplate syn.genP (syn.registry[a]).key (syn.registry[a]).key.containerOcc) := by
      simp [M, restoreMaps, a.isLt]
    rw [hrecN, htplA]
    simp only [OpenTermH.vars, List.length_append, List.length_map, Nat.le_add_right, ↓reduceIte]
    change Option.bind ((OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices).mapM
      (restoreExprT syn.genP M.template M.recName)) _ = _
    rw [hmapM, Option.bind_some]
    have htake : (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices).take syn.genP.length =
        OpenTermH.vars syn.genP := by simp [OpenTermH.vars]
    have hdrop : (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices).drop syn.genP.length =
        OpenTermH.vars (syn.genSorts j).indices := by simp [OpenTermH.vars]
    rw [htake, hdrop, hinst]; rfl
  have hcl_res : (g_hd.apps (OpenTermH.vars (syn.genSorts j).indices)).ClosedAt 0 :=
    restoreExprT_closedAt syn.genP M.template M.recName
      (restoreMaps_template_props P b syn bev ctorNames)
      majorG.treeSize (Nat.le_refl _) hrestEq hmajorCl
  have htoT : GenTerm.toTerm? (g_hd.apps (OpenTermH.vars (syn.genSorts j).indices)) =
      some (((syn.genSorts j).indices.map fun p => Term.free p.1).foldl Term.app t_hd) :=
    genTerm_toTerm?_apps ht_hd (genTerm_toTerm?_mapM_free_vars (syn.genSorts j).indices)
  let us' : Fin e.J.nlevels → Level syn.recUniverses.length := fun k => (e.us k){rLs}
  let auxPs : Fin e.J.nparams → Expr _ syn.recUniverses.length n_ctx :=
    fun q => ((auxParams P b syn bev a q){rLs}).subst ps
  let H := indHeadSpec E₁ (.there e.η) e.sort us'
  have hrd_all : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
      (((syn.genSorts j).indices.map fun p => Term.free p.1).foldl Term.app t_hd)
      ((H.term.wkClosed.apps auxPs).apps (fun i : Fin (e.J.nindices e.sort) =>
        is ((i.cast e.nidx_eq).cast hn.symm))) := by
    have hlenC : ((syn.genSorts j).indices.map fun p => Term.free p.1).length = e.J.nindices e.sort := by
      rw [List.length_map, hIdxLen, hn]; exact e.nidx_eq.symm
    refine reads_apps_fin hlenC hrd_hd (fun i => ?_)
    have h1 := hisRd ((i.cast e.nidx_eq).cast hn.symm)
    simpa using h1

  clear * - hsSortEq hcl_res htoT hrd_all hrestEq hE₁ hB hIdxTy hn hpsTy

finish_proof restore_major_term_parts := by
  have hHwf := indHeadSpec_wf (η := .there e.η) (s := e.sort) (ls := us') hE₁
  have hauxPsEq : (E₁.get .here).block.auxParams .here a rLs ps = auxPs :=
    funext fun q => Layered.Check.auxParams_here_var P.E I a rLs ps q
  have hauxPsTy : ∀ q : Fin e.J.nparams,
      E₁[Γ_tgt] ⊢ auxPs q : (E₁.get (.there e.η)).block.paramType us' auxPs q := by
    intro q
    have h := hB.auxParams_typed a q hpsTy
    have hauxL : (E₁.get .here).block.auxLevels a rLs = us' := rfl
    rwa [hauxPsEq, hauxL] at h
  have hauxSub : E₁[Γ_tgt] ⊢ auxPs ⊣ (E₁.get (.there e.η)).block.params{us'} :=
    params_substWF hauxPsTy
  have hisAuxTy : ∀ i : Fin (e.J.nindices e.sort),
      E₁[Γ_tgt] ⊢ is ((i.cast e.nidx_eq).cast hn.symm) :
        (E₁.get (.there e.η)).block.indexType us' e.sort auxPs
          (fun i' => is ((i'.cast e.nidx_eq).cast hn.symm)) i := by
    intro i
    have h1 := hIdxTy ((i.cast e.nidx_eq).cast hn.symm)
    have hIdxEnt : (E₁.allIndexTele .here rLs sSort ps).entry
          (p := n_ctx + ((i.cast e.nidx_eq).cast hn.symm).val) (Nat.le_add_right _ _)
          (Nat.add_lt_add_left ((i.cast e.nidx_eq).cast hn.symm).isLt _) =
        ((Ctx.entry ((E₁.get (.there e.η)).block.indices e.sort) (p := e.J.nparams + i.val)
          (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){us'}).subst (Subst.liftN auxPs i.val) := by
      have hgo : ∀ (sX : (blockSig P b syn bev).SortIdx) (_ : sX = .inr a)
          (hni : (blockSig P b syn bev).allNindices sX = (blockSig P b syn bev).allNindices (.inr a)),
          (E₁.allIndexTele .here rLs sX ps).entry
            (p := n_ctx + ((i.cast e.nidx_eq).cast hni.symm).val) (Nat.le_add_right _ _)
            (Nat.add_lt_add_left ((i.cast e.nidx_eq).cast hni.symm).isLt _) =
          ((Ctx.entry ((E₁.get (.there e.η)).block.indices e.sort) (p := e.J.nparams + i.val)
            (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){us'}).subst (Subst.liftN auxPs i.val) := by
        intro sX hsX hni; subst hsX
        have hcastEnt : ∀ {a₀ m₁ m₂ : Nat} (hm : m₁ = m₂)
            (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length a₀ m₁)
            {p : Nat} (ha : a₀ ≤ p) (hb : p < m₂),
            Ctx.entry (D.castEnd hm) ha hb = Ctx.entry D ha (hm ▸ hb) := by
          intro _ _ _ hm _ _ _ _; subst hm; rfl
        unfold Env.allIndexTele Inductive.indexTele
        dsimp only
        rw [hcastEnt]
        have hSub := Ctx.entry_substN (σ := auxPs) (k := e.J.nindices e.sort)
          (Γ := ((E₁.get (.there e.η)).block.indices e.sort){us'})
          (hb := Nat.le_add_right _ _) (hp := Nat.add_lt_add_left i.isLt _)
          (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left i.isLt _)
        rw [← Ctx.entry_instL] at hSub
        have hAuxEq : ((E₁.get .here).block.auxParams .here a rLs ps) = auxPs := hauxPsEq
        rw [hAuxEq]
        exact hSub
      exact hgo sSort hsSortEq hn
    rw [hIdxEnt, Expr.subst_subst] at h1
    unfold Inductive.indexType
    convert h1 using 2
    · funext v; cases v using Fin.addCases with
      | left q =>
        simp only [Subst.comp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst, Fin.append_left]
        rw [show Subst.precomp _ (Ren.wkN i.val) = Subst.id from
          funext fun u => by simp [Subst.precomp, Ren.wkN, Fin.append_left, Subst.id], Expr.subst_id]
      | right r =>
        simp only [Subst.comp, Subst.liftN_var, Expr.subst_var, Fin.append_right]; rfl
    · exact congrArg (InstLevel.inst us') (Ctx.proj_eq_entry i _)
  have hargSub : E₁[Γ_tgt] ⊢ Fin.append auxPs (fun i => is ((i.cast e.nidx_eq).cast hn.symm)) ⊣ H.tele := by
    intro v; cases v using Fin.addCases with
    | left q =>
      simp only [Fin.append_left]
      have hv := hauxSub q
      have hget : H.tele.get (Fin.castAdd (e.J.nindices e.sort) q) =
          (((E₁.get (.there e.η)).block.params{us'}).get q).rename (Fin.castAdd _) := by
        change ((E₁.get (.there e.η)).block.params ++ (E₁.get (.there e.η)).block.indices e.sort){us'}.get _ = _
        rw [Ctx.instL_append]
        have hL := Ctx.get_eq_entry_rename
          ((E₁.get (.there e.η)).block.params{us'} ++ ((E₁.get (.there e.η)).block.indices e.sort){us'})
          (Fin.castAdd (e.J.nindices e.sort) q) q.val (by have := q.isLt; omega) rfl
        have hR := Ctx.get_eq_entry_rename ((E₁.get (.there e.η)).block.params{us'}) q q.val q.isLt rfl
        rw [hL, hR, Expr.rename_rename, Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt]
        congr 1
      change E₁[Γ_tgt] ⊢ auxPs q : (H.tele.get (Fin.castAdd (e.J.nindices e.sort) q)).subst _
      rw [hget, Expr.rename_subst]
      convert hv using 2
      funext u; simp [Subst.precomp, Fin.append_left]
    | right i =>
      simp only [Fin.append_right]
      have hv := hisAuxTy i
      have hget : H.tele.get (Fin.natAdd e.J.nparams i) =
          ((Ctx.entry ((E₁.get (.there e.η)).block.indices e.sort) (p := e.J.nparams + i.val)
            (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)){us'}).rename
            (Fin.castLE (Nat.add_le_add_left i.isLt.le _)) := by
        change ((E₁.get (.there e.η)).block.params ++ (E₁.get (.there e.η)).block.indices e.sort){us'}.get _ = _
        rw [Ctx.instL_append]
        conv_lhs => rw [Ctx.get_eq_entry_rename _ _ (e.J.nparams + i.val) (by have := i.isLt; omega) rfl,
          Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)]
        rw [Ctx.entry_instL]
      change E₁[Γ_tgt] ⊢ is ((i.cast e.nidx_eq).cast hn.symm) : (H.tele.get (Fin.natAdd e.J.nparams i)).subst _
      rw [hget, Expr.rename_subst]
      unfold Inductive.indexType at hv
      convert hv using 2
      · funext w; cases w using Fin.addCases with
        | left q => simp [Subst.precomp, Fin.append_left]
        | right prev =>
          simp only [Subst.precomp, Fin.append_right]
          have h1 : Fin.castLE (Nat.add_le_add_left i.isLt.le e.J.nparams) (Fin.natAdd e.J.nparams prev) =
              Fin.natAdd e.J.nparams (prev.castLE i.isLt.le) := Fin.ext (by simp)
          rw [h1, Fin.append_right]
      · exact congrArg (InstLevel.inst us') (Ctx.proj_eq_entry i _).symm
  have hsat := headSpec_saturate_beta H (Fin.append auxPs (fun i => is ((i.cast e.nidx_eq).cast hn.symm))) hHwf.1 hHwf.2 hargSub
  have happsEq : H.term.wkClosed.apps (Fin.append auxPs (fun i => is ((i.cast e.nidx_eq).cast hn.symm))) =
      (H.term.wkClosed.apps auxPs).apps (fun i => is ((i.cast e.nidx_eq).cast hn.symm)) :=
    Expr.apps_append H.term.wkClosed auxPs _
  have hbodyEq : H.body.subst (Fin.append auxPs (fun i => is ((i.cast e.nidx_eq).cast hn.symm))) =
      (E₁.get .here).block.sortType .here (.inr a) rLs ps (fun i => is (i.cast hn.symm)) := by
    simp only [H, indHeadSpec, Inductive.sortType, Expr.subst_ind, Expr.subst_var, hauxPsEq]
    have hauxL : (E₁.get .here).block.auxLevels a rLs = us' := rfl
    rw [hauxL]
    congr 1
    · funext q
      have hq : (⟨q.val, _⟩ : Fin (e.J.nparams + e.J.nindices e.sort)) = Fin.castAdd _ q := Fin.ext rfl
      rw [hq, Fin.append_left]
    · funext i
      have hi : (⟨e.J.nparams + i.val, _⟩ : Fin (e.J.nparams + e.J.nindices e.sort)) = Fin.natAdd _ i := Fin.ext rfl
      rw [hi, Fin.append_right]; rfl
  have hretEq : H.ret.subst (Fin.append auxPs (fun i => is ((i.cast e.nidx_eq).cast hn.symm))) =
      .sort bev.fe.level{rLs} := by
    simp only [H, indHeadSpec, Expr.subst_sort, Expr.sort.injEq]
    have hblk : (E₁.get (.there e.η)).block.level = (P.E.get e.η).block.level := by
      change ((P.E.get e.η).map (.step .refl)).block.level = (P.E.get e.η).block.level
      rw [Entry.block_map]; rfl
    rw [hblk, ← Level.inst_inst, e.level_eq]
  have hsat' : E₁[Γ_tgt] ⊢ (H.term.wkClosed.apps auxPs).apps (fun i => is ((i.cast e.nidx_eq).cast hn.symm)) ≡
      (E₁.get .here).block.sortType .here (.inr a) rLs ps (fun i => is (i.cast hn.symm)) :
      .sort bev.fe.level{rLs} := by
    convert hsat using 1
    · exact happsEq.symm
    · exact hbodyEq.symm
    · exact hretEq.symm
  exact ⟨_, _, _, hrestEq, hcl_res, htoT, hrd_all, hsat'⟩

/-- Restore `majorTerm j = OpenTermH.apps (.const (syn.genSorts j).family blockLevels)
(OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices)` in any well-formed context `Γ`
with `CtxEquiv E₁ Γ Γ_tgt`, parameter variables at `0 .. np-1`, and index variables at `n_idx .. n_idx + ni - 1`. -/
theorem restore_major_term (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (j : Fin (memberCountT b syn.registry))
    {n_ctx n_idx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx) (hnd_pref : pref.Nodup)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∀ q : Fin bev.fe.np, pref[q.val]'(by omega) = (syn.genP[q.val]'(by
      have := bev.reads.2.2.2.2.2.2.1.1; omega)).1)
    (hidx_le : n_idx + (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j) ≤ n_ctx)
    (hprefIdx : ∀ i : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j)),
      pref[n_idx + i.val]'(by omega) = ((syn.genSorts j).indices[i.val]'(by
        have h1 := blockSig_allNindices_toSortIdx P b syn bev j
        have h2 := (bev.reads.2.2.2.2.2.2.2 j).1
        omega)).1)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay})
    (hIdxTy : ∀ i : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length j)),
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        (.var ⟨n_idx + i.val, by omega⟩ : Expr _ syn.recUniverses.length n_ctx) :
        ((P.E.snoc (.inductive (blockOf P b syn bev))).allIndexTele .here (recLs P b syn bev hlay)
          (toSortIdx b.types.length syn.registry.length j) (fun q => .var (Fin.castLE hnp_le q))
          |>.entry (p := n_ctx + i.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin i.val => .var ⟨n_idx + prev.val, by omega⟩)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let M := restoreMaps b syn ctorNames
    let sSort := toSortIdx b.types.length syn.registry.length j
    let blockLs := syn.universes.map ULevel.param
    let majorG := OpenTermH.apps (.const (syn.genSorts j).family blockLs)
      (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices)
    let ps : Fin (blockSig P b syn bev).nparams → Expr _ syn.recUniverses.length n_ctx :=
      fun q => .var (Fin.castLE hnp_le q)
    let is : Fin ((blockSig P b syn bev).allNindices sSort) → Expr _ syn.recUniverses.length n_ctx :=
      fun i => .var ⟨n_idx + i.val, by have hi := i.isLt; dsimp [sSort] at hi; omega⟩
    ∃ (g_maj : GenTerm) (t_maj : Term)
      (e_maj : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx),
      restoreExprT syn.genP M.template M.recName majorG = some g_maj ∧
      g_maj.ClosedAt 0 ∧
      GenTerm.toTerm? g_maj = some t_maj ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx) t_maj e_maj ∧
      (E₁[Γ_tgt] ⊢ e_maj ≡ (E₁.get .here).block.sortType .here sSort rLs ps is : .sort bev.fe.level{rLs}) :=
  restore_major_term_parts P b syn bev hlay ctorNames j hlen hnd_pref hnp_le hprefP hidx_le hprefIdx hEq hΓ hSubP hIdxTy
/-! ### 2c. Generator binder-id `Nodup` decompositions & `restore_M_tele` -/

private theorem flatMap_append_perm {α β : Type} (f g : α → List β) :
    ∀ l : List α, (l.flatMap fun a => f a ++ g a).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .nil
  | a :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    have ih := flatMap_append_perm f g l
    refine List.Perm.append_left (f a) ?_
    refine (List.Perm.append_left (g a) ih).trans ?_
    have h1 : (g a ++ (l.flatMap f ++ l.flatMap g)).Perm ((g a ++ l.flatMap f) ++ l.flatMap g) := by
      simp [List.append_assoc]
    have h2 : ((g a ++ l.flatMap f) ++ l.flatMap g).Perm ((l.flatMap f ++ g a) ++ l.flatMap g) :=
      List.Perm.append_right (l.flatMap g) List.perm_append_comm
    have h3 : ((l.flatMap f ++ g a) ++ l.flatMap g).Perm (l.flatMap f ++ (g a ++ l.flatMap g)) := by
      simp [List.append_assoc]
    exact h1.trans (h2.trans h3)

private theorem sublist_of_mem_flatMap {α β : Type} (f : α → List β) {l : List α} {a : α}
    (ha : a ∈ l) : (f a).Sublist (l.flatMap f) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact List.sublist_append_left (f a) _
    · exact (ih hxs).trans (List.sublist_append_right _ _)

theorem genIds_recursor_nodup {k : Nat} (P : List (OpenBinderH GenHead)) (s : Fin k → GenSortT k)
    (hnd : (genBinderIdsG P s).Nodup) (j : Fin k) :
    let ids := List.finRange k
    let M_ids := ids.map fun j' => (s j').motiveId
    let m_ids := ids.flatMap fun j' => (s j').ctors.map GenCtorT.minorId
    (P.map Prod.fst ++ M_ids ++ m_ids ++ (s j).indices.map Prod.fst ++ [(s j).majorId]).Nodup := by
  intro ids M_ids m_ids
  -- Decompose `genBinderIdsG` via `flatMap_append_perm` into four buckets:
  let f1 : Fin k → List Nat := fun j' => (s j').indices.map Prod.fst ++ [(s j').majorId]
  let f2 : Fin k → List Nat := fun j' => [(s j').motiveId]
  let f3 : Fin k → List Nat := fun j' =>
    (s j').ctors.flatMap fun c => c.fields.map Prod.fst ++ (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])
  let f4 : Fin k → List Nat := fun j' => (s j').ctors.map GenCtorT.minorId
  have hperm1 : (ids.flatMap fun j' => (s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] ++
      (s j').ctors.flatMap fun c => c.fields.map Prod.fst ++
        (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]).Perm
      ((ids.flatMap f1 ++ ids.flatMap f2) ++ (ids.flatMap f3 ++ ids.flatMap f4)) := by
    have hstep1 : ∀ j' : Fin k,
        ((s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] ++
          (s j').ctors.flatMap fun c => c.fields.map Prod.fst ++
            (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]).Perm
          ((f1 j' ++ f2 j') ++ (f3 j' ++ f4 j')) := by
      intro j'
      have hc : ((s j').ctors.flatMap fun c => c.fields.map Prod.fst ++
          (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]).Perm (f3 j' ++ f4 j') := by
        simpa [f3, f4, List.flatMap_map, List.map_eq_flatMap] using
          flatMap_append_perm
            (fun c : GenCtorT k => c.fields.map Prod.fst ++ (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]))
            (fun c : GenCtorT k => [c.minorId]) (s j').ctors
      have hidx : (s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] = f1 j' ++ f2 j' := by
        simp [f1, f2, List.append_assoc]
      rw [hidx]
      exact List.Perm.append_left _ hc
    have hflatP : ∀ (l : List (Fin k)) (g₁ g₂ : Fin k → List Nat),
        (∀ x, (g₁ x).Perm (g₂ x)) → (l.flatMap g₁).Perm (l.flatMap g₂) := by
      intro l g₁ g₂ hg; induction l with
      | nil => exact .nil
      | cons x xs ih => simp only [List.flatMap_cons]; exact (hg x).append ih
    refine (hflatP ids _ _ hstep1).trans ?_
    refine (flatMap_append_perm (fun j' => f1 j' ++ f2 j') (fun j' => f3 j' ++ f4 j') ids).trans ?_
    exact (flatMap_append_perm f1 f2 ids).append (flatMap_append_perm f3 f4 ids)
  have hfullNd : (P.map Prod.fst ++ ((ids.flatMap f1 ++ ids.flatMap f2) ++ (ids.flatMap f3 ++ ids.flatMap f4))).Nodup :=
    (List.Perm.append_left _ hperm1).nodup_iff.mp hnd
  have hf2Eq : ids.flatMap f2 = M_ids := by
    dsimp only [f2, M_ids]
    induction ids with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have hf4Eq : ids.flatMap f4 = m_ids := rfl
  rw [hf2Eq, hf4Eq] at hfullNd
  -- Reorder `(f1 ++ M) ++ (f3 ++ m)` to `M ++ m ++ f1 ++ f3` and take a sublist:
  have hreord : (P.map Prod.fst ++ ((ids.flatMap f1 ++ M_ids) ++ (ids.flatMap f3 ++ m_ids))).Perm
      (P.map Prod.fst ++ M_ids ++ m_ids ++ ids.flatMap f1 ++ ids.flatMap f3) := by
    simp only [List.append_assoc]
    refine List.Perm.append_left (P.map Prod.fst) ?_
    have h1 : (ids.flatMap f1 ++ (M_ids ++ (ids.flatMap f3 ++ m_ids))).Perm
        ((M_ids ++ (ids.flatMap f3 ++ m_ids)) ++ ids.flatMap f1) := List.perm_append_comm
    refine h1.trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left M_ids ?_
    have h2 : (ids.flatMap f3 ++ (m_ids ++ ids.flatMap f1)).Perm
        ((m_ids ++ ids.flatMap f1) ++ ids.flatMap f3) := List.perm_append_comm
    simpa [List.append_assoc] using h2
  have hnd2 := hreord.nodup_iff.mp hfullNd
  have hsub : (P.map Prod.fst ++ M_ids ++ m_ids ++ (s j).indices.map Prod.fst ++ [(s j).majorId]).Sublist
      (P.map Prod.fst ++ M_ids ++ m_ids ++ ids.flatMap f1 ++ ids.flatMap f3) := by
    have hf1j : f1 j = (s j).indices.map Prod.fst ++ [(s j).majorId] := rfl
    have hsub1 : (f1 j).Sublist (ids.flatMap f1) := sublist_of_mem_flatMap f1 (List.mem_finRange j)
    rw [hf1j] at hsub1
    have hsub2 : (P.map Prod.fst ++ M_ids ++ m_ids ++ ((s j).indices.map Prod.fst ++ [(s j).majorId])).Sublist
        (P.map Prod.fst ++ M_ids ++ m_ids ++ ids.flatMap f1) :=
      List.Sublist.append_left hsub1 _
    simpa [List.append_assoc] using hsub2.trans (List.sublist_append_left _ _)
  exact hnd2.sublist hsub

theorem genIds_ctor_nodup {k : Nat} (P : List (OpenBinderH GenHead)) (s : Fin k → GenSortT k)
    (hnd : (genBinderIdsG P s).Nodup) (j : Fin k) (c : GenCtorT k) (hc : c ∈ (s j).ctors) :
    let ids := List.finRange k
    let M_ids := ids.map fun j' => (s j').motiveId
    let m_ids := ids.flatMap fun j' => (s j').ctors.map GenCtorT.minorId
    (P.map Prod.fst ++ M_ids ++ m_ids ++ c.fields.map Prod.fst ++
      (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])).Nodup := by
  intro ids M_ids m_ids
  let f1 : Fin k → List Nat := fun j' => (s j').indices.map Prod.fst ++ [(s j').majorId]
  let f2 : Fin k → List Nat := fun j' => [(s j').motiveId]
  let f3 : Fin k → List Nat := fun j' =>
    (s j').ctors.flatMap fun c' => c'.fields.map Prod.fst ++ (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])
  let f4 : Fin k → List Nat := fun j' => (s j').ctors.map GenCtorT.minorId
  have hperm1 : (ids.flatMap fun j' => (s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] ++
      (s j').ctors.flatMap fun c' => c'.fields.map Prod.fst ++
        (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c'.minorId]).Perm
      ((ids.flatMap f1 ++ ids.flatMap f2) ++ (ids.flatMap f3 ++ ids.flatMap f4)) := by
    have hstep1 : ∀ j' : Fin k,
        ((s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] ++
          (s j').ctors.flatMap fun c' => c'.fields.map Prod.fst ++
            (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c'.minorId]).Perm
          ((f1 j' ++ f2 j') ++ (f3 j' ++ f4 j')) := by
      intro j'
      have hc' : ((s j').ctors.flatMap fun c' => c'.fields.map Prod.fst ++
          (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c'.minorId]).Perm (f3 j' ++ f4 j') := by
        simpa [f3, f4, List.flatMap_map, List.map_eq_flatMap] using
          flatMap_append_perm
            (fun c' : GenCtorT k => c'.fields.map Prod.fst ++ (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]))
            (fun c' : GenCtorT k => [c'.minorId]) (s j').ctors
      have hidx : (s j').indices.map Prod.fst ++ [(s j').majorId, (s j').motiveId] = f1 j' ++ f2 j' := by
        simp [f1, f2, List.append_assoc]
      rw [hidx]
      exact List.Perm.append_left _ hc'
    have hflatP : ∀ (l : List (Fin k)) (g₁ g₂ : Fin k → List Nat),
        (∀ x, (g₁ x).Perm (g₂ x)) → (l.flatMap g₁).Perm (l.flatMap g₂) := by
      intro l g₁ g₂ hg; induction l with
      | nil => exact .nil
      | cons x xs ih => simp only [List.flatMap_cons]; exact (hg x).append ih
    refine (hflatP ids _ _ hstep1).trans ?_
    refine (flatMap_append_perm (fun j' => f1 j' ++ f2 j') (fun j' => f3 j' ++ f4 j') ids).trans ?_
    exact (flatMap_append_perm f1 f2 ids).append (flatMap_append_perm f3 f4 ids)
  have hfullNd : (P.map Prod.fst ++ ((ids.flatMap f1 ++ ids.flatMap f2) ++ (ids.flatMap f3 ++ ids.flatMap f4))).Nodup :=
    (List.Perm.append_left _ hperm1).nodup_iff.mp hnd
  have hf2Eq : ids.flatMap f2 = M_ids := by
    dsimp only [f2, M_ids]
    induction ids with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have hf4Eq : ids.flatMap f4 = m_ids := rfl
  rw [hf2Eq, hf4Eq] at hfullNd
  have hreord : (P.map Prod.fst ++ ((ids.flatMap f1 ++ M_ids) ++ (ids.flatMap f3 ++ m_ids))).Perm
      (P.map Prod.fst ++ M_ids ++ m_ids ++ ids.flatMap f3 ++ ids.flatMap f1) := by
    simp only [List.append_assoc]
    refine List.Perm.append_left (P.map Prod.fst) ?_
    have h1 : (ids.flatMap f1 ++ (M_ids ++ (ids.flatMap f3 ++ m_ids))).Perm
        ((M_ids ++ (ids.flatMap f3 ++ m_ids)) ++ ids.flatMap f1) := List.perm_append_comm
    refine h1.trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left M_ids ?_
    have h2 : (ids.flatMap f3 ++ (m_ids ++ ids.flatMap f1)).Perm
        (m_ids ++ (ids.flatMap f3 ++ ids.flatMap f1)) := by
      have ha : (ids.flatMap f3 ++ (m_ids ++ ids.flatMap f1)).Perm ((ids.flatMap f3 ++ m_ids) ++ ids.flatMap f1) := by
        simp [List.append_assoc]
      have hb : ((ids.flatMap f3 ++ m_ids) ++ ids.flatMap f1).Perm ((m_ids ++ ids.flatMap f3) ++ ids.flatMap f1) :=
        List.Perm.append_right _ List.perm_append_comm
      have hc2 : ((m_ids ++ ids.flatMap f3) ++ ids.flatMap f1).Perm (m_ids ++ (ids.flatMap f3 ++ ids.flatMap f1)) := by
        simp [List.append_assoc]
      exact ha.trans (hb.trans hc2)
    exact h2
  have hnd2 := hreord.nodup_iff.mp hfullNd
  have hsubC : (c.fields.map Prod.fst ++ (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])).Sublist
      (ids.flatMap f3) :=
    (sublist_of_mem_flatMap (fun c' : GenCtorT k => c'.fields.map Prod.fst ++
        (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])) hc).trans
      (sublist_of_mem_flatMap f3 (List.mem_finRange j))
  have hsub : (P.map Prod.fst ++ M_ids ++ m_ids ++ c.fields.map Prod.fst ++
        (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])).Sublist
      (P.map Prod.fst ++ M_ids ++ m_ids ++ ids.flatMap f3 ++ ids.flatMap f1) := by
    have hsub2 := List.Sublist.append_left hsubC (P.map Prod.fst ++ M_ids ++ m_ids)
    simpa [List.append_assoc] using hsub2.trans (List.sublist_append_left _ _)
  exact hnd2.sublist hsub

/-- Restore a single motive type `OpenTermH.bindRaw false ((syn.genSorts j).indices ++ [major j]) (.sort syn.elim)`
in any well-formed context `Γ` equivalent to `Γ_tgt` whose first `np` binders match `params{rLs}`. -/
theorem restore_motive_term (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (j : Fin (memberCountT b syn.registry))
    {n_ctx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∃ rest, pref = syn.genP.map Prod.fst ++ rest)
    (hndFull : (pref ++ (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Nodup)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay}) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let M := restoreMaps b syn ctorNames
    let sSort := toSortIdx b.types.length syn.registry.length j
    let blockLs := syn.universes.map ULevel.param
    let majorB : OpenBinderH GenHead :=
      ((syn.genSorts j).majorId,
        OpenTermH.apps (.const (syn.genSorts j).family blockLs)
          (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))
    let motG : GenTerm := OpenTermH.bindRaw false ((syn.genSorts j).indices ++ [majorB]) (.sort syn.elim)
    ∃ (g_mot : GenTerm) (t_mot : Term)
      (e_mot : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx),
      restoreExprT syn.genP M.template M.recName motG = some g_mot ∧
      g_mot.ClosedAt 0 ∧
      GenTerm.toTerm? g_mot = some t_mot ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx) t_mot e_mot ∧
      (E₁[Γ_tgt] ⊢ e_mot ≡ E₁.allMotiveType .here rLs (fun q => .var (Fin.castLE hnp_le q)) rL sSort typ) := by
  intro I E₁ ρ₁ rLs rL hnd_rec M sSort blockLs majorB motG
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hΓ_tgt : E₁[Γ_tgt] ⊢ ok := ctxEquiv_wf_right hEq hΓ
  have hPlen : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  have hIdxLen : (syn.genSorts j).indices.length = (blockSig P b syn bev).allNindices sSort := by
    have h1 := blockSig_allNindices_toSortIdx P b syn bev j
    have h2 := (bev.reads.2.2.2.2.2.2.2 j).1
    dsimp only [sSort]; omega
  have hndPI : (pref ++ (syn.genSorts j).indices.map Prod.fst).Nodup :=
    hndFull.sublist (List.sublist_append_left _ _)
  have hfreshI : ∀ x ∈ (syn.genSorts j).indices, x.1 ∉ pref := by
    intro x hx hmem
    have hdisj := (List.nodup_append.mp hndPI).2.2
    exact hdisj x.1 hmem x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩) rfl
  have hfreshMaj : (syn.genSorts j).majorId ∉ pref ++ (syn.genSorts j).indices.map Prod.fst := by
    have hdisj := (List.nodup_append.mp hndFull).2.2
    intro hmem; exact hdisj _ hmem _ List.mem_cons_self rfl
  obtain ⟨Δ_idx, htr_idx, hEq_idx⟩ :=
    restore_indices_tele P b syn bev hlay j hlen hnp_le hprefP hfreshI hEq hΓ hSubP
  have hIdxTgtWF : E₁[Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))] ⊢ ok := by
    -- Follows from `allIndexTele_wf` or `hEq_idx` + `hΔ₀WF`:
    have h1 := htr_idx
    have hB := hE₁.inductiveWF .here
    have hPwf : E₁[(E₁.get .here).block.params{rLs}] ⊢ ok := by
      simpa using (hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
    have hAllIdxWF : E₁[(E₁.get .here).block.params{rLs} ++ E₁.allIndexTele .here rLs sSort .var] ⊢ ok := by
      cases hs : sSort with
      | inl s =>
        have h2 := (hB.indices s).instLevel (Q := fun _ => True) rLs fun _ => trivial
        have hsubId : ∀ {k : Nat} (Θ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + k)),
            Ctx.substN (fun v => .var v) k Θ = Θ := by
          intro k Θ; induction Θ using Tele.addInduction with
          | nil => rfl
          | snoc m Θ' A ih =>
            change (Ctx.substN (fun v => .var v) m Θ').snoc (A.subst (Subst.liftN Subst.id m)) = Θ'.snoc A
            rw [ih, Subst.liftN_id, Expr.subst_id]
        change E₁[(E₁.get .here).block.params{rLs} ++ Ctx.substN (fun v => .var v) _ (((E₁.get .here).block.indices s){rLs})] ⊢ ok
        rw [hsubId]; exact h2.appendCtxWF hPwf
      | inr a =>
        let e := bev.entry a
        let us' : Fin e.J.nlevels → Level syn.recUniverses.length := fun k => (e.us k){rLs}
        have haux := hE₁.inductiveWF (.there e.η)
        have h2 := (haux.indices e.sort).instLevel (Q := fun _ => True) us' fun _ => trivial
        have hPaux : E₁[(E₁.get .here).block.params{rLs}] ⊢
            (E₁.get .here).block.auxParams .here a rLs .var ⊣
            (E₁.get (.there e.η)).block.params{us'} := by
          apply params_substWF; intro q
          exact hB.auxParams_typed a q (fun p => by
            have hv := hPwf.var p
            have hget : ((E₁.get .here).block.params{rLs}).get p = (E₁.get .here).block.paramType rLs .var p := by
              unfold Inductive.paramType
              rw [Ctx.get_eq_entry_rename _ p p.val p.isLt rfl, Ctx.entry_instL, ← Expr.subst_vars]
            rwa [hget] at hv)
        have h2wf : E₁[(E₁.get (.there e.η)).block.params{us'} ++ ((E₁.get (.there e.η)).block.indices e.sort){us'}] ⊢ ok :=
          h2.appendCtxWF (by simpa using (haux.params.instLevel (Q := fun _ => True) us' fun _ => trivial).appendCtxWF .nil)
        have hcastWF : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
            (T : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₁),
            (E₁[(E₁.get .here).block.params{rLs} ++ T] ⊢ ok) →
            (E₁[(E₁.get .here).block.params{rLs} ++ T.castEnd hm] ⊢ ok) := by
          intro _ _ hm _ h; subst hm; exact h
        exact hcastWF _ _ (ctxWF_substN_rb hPwf hPaux h2wf)
    have hSub : E₁[Γ_tgt ++ Ctx.substN (fun q => .var (Fin.castLE hnp_le q)) _ (E₁.allIndexTele .here rLs sSort .var)] ⊢ ok :=
      ctxWF_substN_rb hΓ_tgt hSubP hAllIdxWF
    have hSubstEq : Ctx.substN (fun q => .var (Fin.castLE hnp_le q)) _ (E₁.allIndexTele .here rLs sSort .var) =
        E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q)) := by
      have h := Env.allIndexTele_subst (E := E₁) (η := .here) (ls := rLs) (s := sSort)
        (ps := .var) (σ := fun q => .var (Fin.castLE hnp_le q))
      simpa only [Expr.subst_var] using h
    rwa [hSubstEq] at hSub
  have hΓIdxWF : E₁[Γ ++ Δ_idx] ⊢ ok := ctxEquiv_wf_left hEq_idx hIdxTgtWF
  let nI := (blockSig P b syn bev).allNindices sSort
  let prefI := pref ++ (syn.genSorts j).indices.map Prod.fst
  have hlenI : prefI.length = n_ctx + nI := by simp [prefI, hlen, hIdxLen, nI]
  have hprefP_I : ∀ q : Fin bev.fe.np, prefI[q.val]'(by omega) = (syn.genP[q.val]'(by omega)).1 := by
    intro q
    obtain ⟨rest, hprefEq⟩ := hprefP
    have h1 : prefI[q.val]'(by omega) = pref[q.val]'(by omega) := List.getElem_append_left (by omega)
    rw [h1]
    have h2 : pref[q.val]'(by omega) = (syn.genP.map Prod.fst ++ rest)[q.val]'(by rw [← hprefEq]; omega) := by
      congr 1
    rw [h2, List.getElem_append_left (by simp [hPlen]), List.getElem_map]
  have hprefIdx_I : ∀ i : Fin nI, prefI[n_ctx + i.val]'(by have := i.isLt; omega) = ((syn.genSorts j).indices[i.val]'(by have := i.isLt; omega)).1 := by
    intro i
    have hi := i.isLt
    rw [List.getElem_append_right (by omega), List.getElem_map]
    congr 1; simp [hlen]
  have hSubP_I : E₁[Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE (Nat.le_trans hnp_le (Nat.le_add_right n_ctx nI)) q)) ⊣
      (E₁.get .here).block.params{rLs} := by
    have hwk : E₁[Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))] ⊢
        (fun v : Var n_ctx => .var (Fin.castLE (Nat.le_add_right n_ctx nI) v)) ⊣ Γ_tgt := by
      intro v
      have hv := hIdxTgtWF.var (Fin.castLE (Nat.le_add_right n_ctx nI) v)
      have hget : (Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))).get
            (Fin.castLE (Nat.le_add_right n_ctx nI) v) =
          (Γ_tgt.get v).rename (Fin.castLE (Nat.le_add_right n_ctx nI)) := by
        have hL := Ctx.get_eq_entry_rename
          (Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q)))
          (Fin.castLE (Nat.le_add_right n_ctx nI) v) v.val (by have := v.isLt; omega) rfl
        have hR := Ctx.get_eq_entry_rename Γ_tgt v v.val v.isLt rfl
        rw [hL, hR, Ctx.entry_append_left _ _ (Nat.zero_le _) v.isLt, Expr.rename_rename]
        congr 1
      rw [hget] at hv
      rwa [← Expr.subst_vars] at hv
    intro q
    have h1 := (hSubP q).substitution hwk
    rw [Expr.subst_var, Expr.subst_subst] at h1
    exact h1
  have hIdxTy_I : ∀ i : Fin nI,
      E₁[Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))] ⊢
        (.var ⟨n_ctx + i.val, by omega⟩ : Expr _ syn.recUniverses.length (n_ctx + nI)) :
        ((E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE (Nat.le_trans hnp_le (Nat.le_add_right n_ctx nI)) q)))
          |>.entry (p := (n_ctx + nI) + i.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).subst
          (Fin.append Subst.id fun prev : Fin i.val => .var ⟨n_ctx + prev.val, by have := prev.isLt; omega⟩) := by
    intro i
    have hv := hIdxTgtWF.var ⟨n_ctx + i.val, by omega⟩
    have hget : (Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))).get ⟨n_ctx + i.val, by omega⟩ =
        ((E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))).entry
          (p := n_ctx + i.val) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)).rename
          (Fin.castLE (Nat.add_le_add_left i.isLt.le n_ctx)) := by
      rw [Ctx.get_eq_entry_rename _ _ (n_ctx + i.val) (by omega) rfl,
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)]
    rw [hget] at hv
    have hWkTele : E₁.allIndexTele .here rLs sSort
          (fun q => .var (Fin.castLE (Nat.le_trans hnp_le (Nat.le_add_right n_ctx nI)) q)) =
        Ctx.renameN (Fin.castLE (Nat.le_add_right n_ctx nI))
          (E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))) := by
      rw [← ctx_substN_var_eq_renameN, Env.allIndexTele_subst]; rfl
    rw [hWkTele, ← ctx_substN_var_eq_renameN,
      Ctx.entry_substN (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left i.isLt _),
      Expr.subst_subst]
    rw [← Expr.subst_vars] at hv
    convert hv using 2
    funext v; cases v using Fin.addCases with
    | left u =>
      simp only [Subst.comp, Subst.liftN_castAdd, Expr.wkN_eq_rename, Expr.rename_subst, Expr.subst_var,
        Subst.precomp, Ren.wkN]
      rw [Fin.append_left]
      rfl
    | right r =>
      simp only [Subst.comp, Subst.liftN_var, Expr.subst_var]
      rw [Fin.append_right]
      exact congrArg Expr.var (Fin.ext (by simp))
  obtain ⟨g_maj, t_maj, e_maj, hrest_maj, hcl_maj, ht_maj, hrd_maj, hconv_maj⟩ :=
    restore_major_term P b syn bev hlay ctorNames j hlenI hndPI
      (Nat.le_trans hnp_le (Nat.le_add_right n_ctx nI)) hprefP_I (Nat.le_refl _) hprefIdx_I
      hEq_idx hΓIdxWF hSubP_I hIdxTy_I
  have htr_full : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ
      ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]) (Δ_idx.snoc e_maj) :=
    htr_idx.snoc hfreshMaj hcl_maj ht_maj hrd_maj
  have hsortRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_idx.snoc e_maj))
      (localMapT (pref ++ ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]).map Prod.fst) (n_ctx + nI + 1))
      (.sort syn.elim) (.sort rL) :=
    .sort (recL_denotes P b syn bev hlay)
  obtain ⟨t_mot, ht_mot, hrd_mot⟩ := htr_full.bindRaw (isLam := false) (body := .sort syn.elim)
    trivial rfl hsortRd
  have hrest_mot : restoreExprT syn.genP M.template M.recName motG =
      some (OpenTermH.bindRaw false ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]) (.sort syn.elim)) := by
    dsimp only [motG]
    rw [restoreExprT_bindRaw syn.genP M.template M.recName (restoreMaps_template_props P b syn bev ctorNames) false]
    have hidxMap : (syn.genSorts j).indices.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) =
        some (syn.genSorts j).indices := by
      have hInp := (genSort_noPriv P b syn bev hlay).2 j
      have hgo : ∀ bs : List (OpenBinderH GenHead), (∀ x ∈ bs, genTermNoPriv x.2) →
          bs.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some bs := by
        intro bs hbs; induction bs with
        | nil => rfl
        | cons b0 bs' ih =>
          have h0 : restoreExprT syn.genP M.template M.recName b0.2 = some b0.2 :=
            restoreExprT_eq_of_noPriv syn.genP M.template M.recName (fun _ => ⟨rfl, rfl⟩) (hbs b0 List.mem_cons_self)
          simp only [List.mapM_cons, h0, Option.map_some, Bind.bind, Option.bind_some,
            ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))]; rfl
      exact hgo _ hInp
    have hlistMap : ((syn.genSorts j).indices ++ [majorB]).mapM
        (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) =
        some ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]) := by
      rw [list_mapM_append_iff]
      refine ⟨(syn.genSorts j).indices, [((syn.genSorts j).majorId, g_maj)], hidxMap, ?_, rfl⟩
      change Option.bind ((restoreExprT syn.genP M.template M.recName majorB.2).map (majorB.1, ·)) _ = _
      have hmb : restoreExprT syn.genP M.template M.recName majorB.2 = some g_maj := hrest_maj
      rw [hmb]; rfl
    rw [hlistMap, Option.bind_some, restoreExprT_sort]; rfl
  have hcl_mot : (OpenTermH.bindRaw false ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId, g_maj)]) (.sort syn.elim)).ClosedAt 0 :=
    openTerm_closedAt_bindRaw htr_full.closedAt trivial
  have hpsWkEq : (fun q : Fin (blockSig P b syn bev).nparams =>
        (.var (Fin.castLE hnp_le q) : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx).wkN nI) =
      fun q => .var (Fin.castLE (Nat.le_trans hnp_le (Nat.le_add_right n_ctx nI)) q) := by
    funext q; simp [Expr.wkN_eq_rename, Expr.rename.var]; rfl
  have hEq_mot : CtxEquiv E₁ (Γ ++ Δ_idx.snoc e_maj)
      (Γ_tgt ++ (E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))).snoc
        ((E₁.get .here).block.sortType .here sSort rLs
          (fun q => (.var (Fin.castLE hnp_le q) : Expr _ syn.recUniverses.length n_ctx).wkN nI)
          (fun i => .var ⟨n_ctx + i.val, Nat.add_lt_add_left i.isLt n_ctx⟩))) := by
    have h1 : E₁[Γ ++ Δ_idx] ⊢ e_maj ≡ (E₁.get .here).block.sortType .here sSort rLs
        (fun q => (.var (Fin.castLE hnp_le q) : Expr _ syn.recUniverses.length n_ctx).wkN nI)
        (fun i => .var ⟨n_ctx + i.val, Nat.add_lt_add_left i.isLt n_ctx⟩) : .sort bev.fe.level{rLs} := by
      rw [hpsWkEq]
      exact ctxEquiv_toLeft hEq_idx hconv_maj
    exact .snoc hEq_idx (.single ⟨bev.fe.level{rLs}, h1⟩)
  have hPiEq : E₁[Γ_tgt] ⊢ (Δ_idx.snoc e_maj).pi (.sort rL) ≡
      E₁.allMotiveType .here rLs (fun q => .var (Fin.castLE hnp_le q)) rL sSort typ := by
    let Δ_tgt := (E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))).snoc
      ((E₁.get .here).block.sortType .here sSort rLs
        (fun q => (.var (Fin.castLE hnp_le q) : Expr _ syn.recUniverses.length n_ctx).wkN nI)
        (fun i => .var ⟨n_ctx + i.val, Nat.add_lt_add_left i.isLt n_ctx⟩))
    have hTgtMotWF : E₁[Γ_tgt ++ Δ_tgt] ⊢ ok := by
      refine hIdxTgtWF.snoc ⟨bev.fe.level{rLs}, ?_⟩
      change E₁[Γ_tgt ++ E₁.allIndexTele .here rLs sSort (fun q => .var (Fin.castLE hnp_le q))] ⊢
        (E₁.get .here).block.sortType .here sSort rLs
          (fun q => (.var (Fin.castLE hnp_le q) : Expr _ syn.recUniverses.length n_ctx).wkN nI) _ : _
      rw [hpsWkEq]; exact hconv_maj.right
    have hEqSame : CtxEquiv E₁ (Γ ++ Δ_idx.snoc e_maj) (Γ ++ Δ_tgt) :=
      ctxEquiv_trans hEq_mot (ctxEquiv_append_same_right (ctxEquiv_symm hEq) hTgtMotWF)
    have h1 := ctxEquiv_pi_congr hEqSame
      (hΓIdxWF.snoc ⟨bev.fe.level{rLs}, (ctxEquiv_toLeft hEq_idx hconv_maj).left⟩)
      (.single ⟨rL.succ, .sortDF⟩)
    exact ctxEquiv_typeEq_toRight hEq h1
  exact ⟨_, t_mot, (Δ_idx.snoc e_maj).pi (.sort rL), hrest_mot, hcl_mot, ht_mot, hrd_mot, hPiEq⟩

/-- Restore all motive binders `M = (List.ofFn fun j => ...)` over `Γ_P = params{rLs}`, yielding
`Δ_M` equivalent to `E₁.primaryMotiveBinders .here rLs rL ++ E₁.auxMotiveBinders .here rLs rL`. -/
theorem restore_M_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let M := restoreMaps b syn ctorNames
    let blockLs := syn.universes.map ULevel.param
    let M_gen : List (OpenBinderH GenHead) :=
      (List.ofFn fun j : Fin (memberCountT b syn.registry) =>
        ((syn.genSorts j).motiveId,
          OpenTermH.bindRaw false
            ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId,
              OpenTermH.apps (.const (syn.genSorts j).family blockLs)
                (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))])
            (.sort syn.elim)))
    let hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
      rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
    ∃ (M_rest : List (OpenBinderH GenHead))
      (Δ_M : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
        bev.fe.np (blockSig P b syn bev).motivesEnd),
      M_gen.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some M_rest ∧
      M_rest.map Prod.fst = M_gen.map Prod.fst ∧
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
        ((E₁.get .here).block.params{rLs}) M_rest Δ_M ∧
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_M)
        ((E₁.get .here).block.params{rLs} ++
          E₁.primaryMotiveBinders .here rLs rL ++ E₁.auxMotiveBinders .here rLs rL) := by
  intro I E₁ ρ₁ rLs rL hnd_rec M blockLs M_gen hPlen
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hPwf : E₁[(E₁.get .here).block.params{rLs}] ⊢ ok := by
    simpa using (hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hIdsNd := hgenWF.1
  -- Split `M_gen` into primary motives `M_p` and auxiliary motives `M_a`:
  let motOf (j : Fin (memberCountT b syn.registry)) : OpenBinderH GenHead :=
    ((syn.genSorts j).motiveId,
      OpenTermH.bindRaw false
        ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId,
          OpenTermH.apps (.const (syn.genSorts j).family blockLs)
            (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))])
        (.sort syn.elim))
  let M_p : List (OpenBinderH GenHead) :=
    List.ofFn fun s : Fin b.types.length => motOf (Fin.castAdd syn.registry.length s)
  let M_a : List (OpenBinderH GenHead) :=
    List.ofFn fun a : Fin syn.registry.length => motOf (Fin.natAdd b.types.length a)
  have hMsplit : M_gen = M_p ++ M_a := by
    apply List.ext_getElem (by simp [M_gen, M_p, M_a, memberCountT])
    intro i hi1 hi2
    simp only [M_gen, List.getElem_ofFn]
    by_cases hlt : i < b.types.length
    · rw [List.getElem_append_left (by simp [M_p, hlt])]
      simp only [M_p, List.getElem_ofFn, Fin.castAdd]; rfl
    · rw [List.getElem_append_right (by simp [M_p]; omega)]
      simp only [M_a, List.getElem_ofFn]
      have hlenMp : M_p.length = b.types.length := by simp [M_p]
      exact congrArg motOf (Fin.ext (by simp [Fin.natAdd, hlenMp]; omega))
  -- Restore primary motives at base `Γ_P = params{rLs}`:
  have hSubP_base : E₁[(E₁.get .here).block.params{rLs}] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE (Nat.le_refl _) q)) ⊣
      (E₁.get .here).block.params{rLs} := fun q => by
    have hv := hPwf.var q
    rwa [← Expr.subst_id (((E₁.get .here).block.params{rLs}).get q)] at hv
  have hpStep : ∀ s : Fin b.types.length,
      ∃ g_s, restoreExprT syn.genP M.template M.recName (motOf (Fin.castAdd syn.registry.length s)).2 = some g_s ∧
        g_s.ClosedAt 0 ∧
        ∃ t_s e_s, GenTerm.toTerm? g_s = some t_s ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx ((E₁.get .here).block.params{rLs}))
            (localMapT (syn.genP.map Prod.fst) bev.fe.np) t_s e_s ∧
          (E₁[(E₁.get .here).block.params{rLs}] ⊢ e_s ≡ E₁.allMotiveType .here rLs .var rL (.inl s) typ) := by
    intro s
    let j := Fin.castAdd syn.registry.length s
    have hndJ : (syn.genP.map Prod.fst ++ (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Nodup := by
      have hfull := genIds_recursor_nodup syn.genP syn.genSorts hIdsNd j
      have hsub : (syn.genP.map Prod.fst ++ (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Sublist
          (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
            ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
            (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]) := by
        have h1 : (syn.genP.map Prod.fst).Sublist
            (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
              ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId)) :=
          (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
        exact (h1.append (List.Sublist.refl _)).append (List.Sublist.refl _)
      exact hfull.sublist hsub
    obtain ⟨g_m, t_m, e_m, hrest, hcl, ht, hrd, hconv⟩ :=
      restore_motive_term P b syn bev hlay ctorNames j hPlen (Nat.le_refl _) ⟨[], by simp⟩
        hndJ (ctxEquiv_refl hPwf) hPwf hSubP_base
    have hsEq : toSortIdx b.types.length syn.registry.length j = .inl s :=
      toSortIdx_fromSortIdx b.types.length syn.registry.length (.inl s)
    refine ⟨g_m, hrest, hcl, t_m, e_m, ht, hrd, ?_⟩
    rw [hsEq] at hconv
    exact hconv
  let gP : Fin b.types.length → GenTerm := fun s => (hpStep s).choose
  let M_p_rest : List (OpenBinderH GenHead) :=
    List.ofFn fun s : Fin b.types.length => ((syn.genSorts (Fin.castAdd syn.registry.length s)).motiveId, gP s)
  have hMp_map : M_p.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some M_p_rest := by
    have hgo : ∀ (k : Nat) (f : Fin k → OpenBinderH GenHead) (g : Fin k → GenTerm),
        (∀ i : Fin k, restoreExprT syn.genP M.template M.recName (f i).2 = some (g i)) →
        (List.ofFn f).mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) =
          some (List.ofFn fun i => ((f i).1, g i)) := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro f g hfg
        rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, hfg 0]
        simp only [Option.map_some, Bind.bind, Option.bind_some]
        rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ)]; rfl
    exact hgo _ _ gP (fun s => (hpStep s).choose_spec.1)
  have hMp_nd : (syn.genP.map Prod.fst ++ M_p_rest.map Prod.fst).Nodup := by
    let j0 : Fin (memberCountT b syn.registry) := ⟨0, by have := List.length_pos_of_ne_nil hlay.1; dsimp [memberCountT]; omega⟩
    have h1 := genIds_recursor_nodup syn.genP syn.genSorts hIdsNd j0
    have hsubM : (M_p_rest.map Prod.fst).Sublist
        ((List.finRange (memberCountT b syn.registry)).map fun j' => (syn.genSorts j').motiveId) := by
      have hEq : M_p_rest.map Prod.fst =
          ((List.finRange (memberCountT b syn.registry)).take b.types.length).map fun j' => (syn.genSorts j').motiveId := by
        apply List.ext_getElem (by simp [M_p_rest, memberCountT])
        intro i hi1 hi2
        simp only [M_p_rest, List.getElem_map, List.getElem_ofFn, List.getElem_take, List.getElem_finRange]
        rfl
      rw [hEq]; exact List.Sublist.map _ (List.take_sublist _ _)
    have hsub : (syn.genP.map Prod.fst ++ M_p_rest.map Prod.fst).Sublist
        (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
          (syn.genSorts j0).indices.map Prod.fst ++ [(syn.genSorts j0).majorId]) := by
      have h2 := List.Sublist.append_left hsubM (syn.genP.map Prod.fst)
      exact ((h2.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)).trans
        (List.sublist_append_left _ _)
    exact h1.sublist hsub
  have hMp_tgtWF : E₁[(E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL] ⊢ ok := by
    have hRecWF := (publicRecrTele_wf hB (.inl ⟨0, List.length_pos_of_ne_nil hlay.1⟩) rLs rL (blockDecor P b syn bev)
      (blockOf_all_rowFieldExchange P b syn bev hlay)).appendCtxWF .nil
    rw [Tele.nil_append] at hRecWF
    cases hRecWF with | snoc h1 _ =>
    exact ctxWF_prefix_rb (ctxWF_prefix_rb (ctxWF_prefix_rb (ctxWF_prefix_rb h1)))
  obtain ⟨Δ_Mp, htr_Mp, hEq_Mp⟩ :=
    teleReads_ofTypes_ctxEquiv_wk hE₁ hPlen (by simp [M_p_rest]) hMp_nd
      (ctxEquiv_refl hPwf) hPwf hMp_tgtWF
      (fun s => by
        obtain ⟨t_s, e_s, ht_s, hrd_s, hconv_s⟩ := (hpStep s).choose_spec.2.2
        have hget : (M_p_rest[s.val]'(by simp [M_p_rest])).2 = gP s := by simp [M_p_rest]
        exact ⟨t_s, e_s, hget ▸ (hpStep s).choose_spec.2.1, hget ▸ ht_s, hrd_s, hconv_s⟩)
  -- Restore auxiliary motives at base `Γ_P ++ Δ_Mp` (equivalent to `params{rLs} ++ primaryMotiveBinders`):
  let Γ_p := (E₁.get .here).block.params{rLs} ++ Δ_Mp
  let Γ_p_tgt := (E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL
  have hΓp_wf : E₁[Γ_p] ⊢ ok := ctxEquiv_wf_left hEq_Mp hMp_tgtWF
  let pref_p := syn.genP.map Prod.fst ++ M_p_rest.map Prod.fst
  have hlen_p : pref_p.length = bev.fe.np + b.types.length := by simp [pref_p, hPlen, M_p_rest]
  have hSubP_p : E₁[Γ_p_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE (Nat.le_add_right bev.fe.np b.types.length) q)) ⊣
      (E₁.get .here).block.params{rLs} := by
    intro q
    have hv := hMp_tgtWF.var (Fin.castLE (Nat.le_add_right bev.fe.np b.types.length) q)
    have hget : Γ_p_tgt.get (Fin.castLE (Nat.le_add_right bev.fe.np b.types.length) q) =
        (((E₁.get .here).block.params{rLs}).get q).rename (Fin.castLE (Nat.le_add_right bev.fe.np b.types.length)) := by
      have hL := Ctx.get_eq_entry_rename Γ_p_tgt (Fin.castLE (Nat.le_add_right bev.fe.np b.types.length) q)
        q.val (by have := q.isLt; omega) rfl
      have hR := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs}) q q.val q.isLt rfl
      rw [hL, hR, Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt, Expr.rename_rename]
      congr 1
    rw [hget, ← Expr.subst_vars] at hv
    exact hv
  have haStep : ∀ a : Fin syn.registry.length,
      ∃ g_a, restoreExprT syn.genP M.template M.recName (motOf (Fin.natAdd b.types.length a)).2 = some g_a ∧
        g_a.ClosedAt 0 ∧
        ∃ t_a e_a, GenTerm.toTerm? g_a = some t_a ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_p)
            (localMapT pref_p (bev.fe.np + b.types.length)) t_a e_a ∧
          (E₁[Γ_p_tgt] ⊢ e_a ≡ E₁.allMotiveType .here rLs (fun p => .var (p.castAdd b.types.length)) rL (.inr a) typ) := by
    intro a
    let j := Fin.natAdd b.types.length a
    have hndJ : (pref_p ++ (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Nodup := by
      have hfull := genIds_recursor_nodup syn.genP syn.genSorts hIdsNd j
      have hsubM : (M_p_rest.map Prod.fst).Sublist
          ((List.finRange (memberCountT b syn.registry)).map fun j' => (syn.genSorts j').motiveId) := by
        have hEq : M_p_rest.map Prod.fst =
            ((List.finRange (memberCountT b syn.registry)).take b.types.length).map fun j' => (syn.genSorts j').motiveId := by
          apply List.ext_getElem (by simp [M_p_rest, memberCountT])
          intro i hi1 hi2
          simp only [M_p_rest, List.getElem_map, List.getElem_ofFn, List.getElem_take, List.getElem_finRange]
          rfl
        rw [hEq]; exact List.Sublist.map _ (List.take_sublist _ _)
      have hsub : (pref_p ++ (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]).Sublist
          (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
            ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
            (syn.genSorts j).indices.map Prod.fst ++ [(syn.genSorts j).majorId]) := by
        have h1 : pref_p.Sublist
            (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
              ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId)) :=
          (List.Sublist.append_left hsubM _).trans (List.sublist_append_left _ _)
        exact (h1.append (List.Sublist.refl _)).append (List.Sublist.refl _)
      exact hfull.sublist hsub
    obtain ⟨g_m, t_m, e_m, hrest, hcl, ht, hrd, hconv⟩ :=
      restore_motive_term P b syn bev hlay ctorNames j hlen_p (Nat.le_add_right bev.fe.np b.types.length)
        ⟨M_p_rest.map Prod.fst, rfl⟩ hndJ hEq_Mp hΓp_wf hSubP_p
    have hsEq : toSortIdx b.types.length syn.registry.length j = .inr a :=
      toSortIdx_fromSortIdx b.types.length syn.registry.length (.inr a)
    refine ⟨g_m, hrest, hcl, t_m, e_m, ht, hrd, ?_⟩
    rw [hsEq] at hconv
    exact hconv
  let gA : Fin syn.registry.length → GenTerm := fun a => (haStep a).choose
  let M_a_rest : List (OpenBinderH GenHead) :=
    List.ofFn fun a : Fin syn.registry.length => ((syn.genSorts (Fin.natAdd b.types.length a)).motiveId, gA a)
  have hMa_map : M_a.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some M_a_rest := by
    have hgo : ∀ (k : Nat) (f : Fin k → OpenBinderH GenHead) (g : Fin k → GenTerm),
        (∀ i : Fin k, restoreExprT syn.genP M.template M.recName (f i).2 = some (g i)) →
        (List.ofFn f).mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) =
          some (List.ofFn fun i => ((f i).1, g i)) := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro f g hfg
        rw [List.ofFn_succ, List.ofFn_succ, List.mapM_cons, hfg 0]
        simp only [Option.map_some, Bind.bind, Option.bind_some]
        rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => hfg i.succ)]; rfl
    exact hgo _ _ gA (fun a => (haStep a).choose_spec.1)
  have hM_all_nd : (pref_p ++ M_a_rest.map Prod.fst).Nodup := by
    have h1 := genIds_recursor_nodup syn.genP syn.genSorts hIdsNd ⟨0, by have := List.length_pos_of_ne_nil hlay.1; dsimp [memberCountT]; omega⟩
    have hEqM : M_p_rest.map Prod.fst ++ M_a_rest.map Prod.fst =
        (List.finRange (memberCountT b syn.registry)).map fun j' => (syn.genSorts j').motiveId := by
      apply List.ext_getElem (by simp [M_p_rest, M_a_rest, memberCountT])
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_finRange]
      by_cases hlt : i < b.types.length
      · rw [List.getElem_append_left (by simp [M_p_rest, hlt])]
        simp [M_p_rest, Fin.castAdd]
      · rw [List.getElem_append_right (by simp [M_p_rest]; omega)]
        simp only [M_a_rest, List.getElem_map, List.getElem_ofFn]
        have hlenMpr : (M_p_rest.map Prod.fst).length = b.types.length := by simp [M_p_rest]
        exact congrArg (fun j' => (syn.genSorts j').motiveId)
          (Fin.ext (by simp [Fin.natAdd, hlenMpr]; omega))
    have hEq2 : pref_p ++ M_a_rest.map Prod.fst =
        syn.genP.map Prod.fst ++ (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) := by
      dsimp only [pref_p]; rw [List.append_assoc, hEqM]
    rw [hEq2]
    exact h1.sublist (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _))
  have hMa_tgtWF : E₁[Γ_p_tgt ++ E₁.auxMotiveBinders .here rLs rL] ⊢ ok := by
    have hRecWF := (publicRecrTele_wf hB (.inl ⟨0, List.length_pos_of_ne_nil hlay.1⟩) rLs rL (blockDecor P b syn bev)
      (blockOf_all_rowFieldExchange P b syn bev hlay)).appendCtxWF .nil
    rw [Tele.nil_append] at hRecWF
    cases hRecWF with | snoc h1 _ =>
    exact ctxWF_prefix_rb (ctxWF_prefix_rb (ctxWF_prefix_rb h1))
  obtain ⟨Δ_Ma, htr_Ma, hEq_Ma⟩ :=
    teleReads_ofTypes_ctxEquiv_wk hE₁ hlen_p (by simp [M_a_rest]) hM_all_nd
      hEq_Mp hΓp_wf hMa_tgtWF
      (fun a => by
        obtain ⟨t_a, e_a, ht_a, hrd_a, hconv_a⟩ := (haStep a).choose_spec.2.2
        have hget : (M_a_rest[a.val]'(by simp [M_a_rest])).2 = gA a := by simp [M_a_rest]
        exact ⟨t_a, e_a, hget ▸ (haStep a).choose_spec.2.1, hget ▸ ht_a, hrd_a, hconv_a⟩)
  refine ⟨M_p_rest ++ M_a_rest, Δ_Mp ++ Δ_Ma, ?_, ?_, ?_, ?_⟩
  · rw [hMsplit, list_mapM_append_iff]
    exact ⟨M_p_rest, M_a_rest, hMp_map, hMa_map, rfl⟩
  · rw [hMsplit, List.map_append, List.map_append]
    congr 1
    · apply List.ext_getElem (by simp [M_p_rest, M_p])
      intro i _ _; simp [M_p_rest, M_p, motOf]
    · apply List.ext_getElem (by simp [M_a_rest, M_a])
      intro i _ _; simp [M_a_rest, M_a, motOf]
  · exact htr_Mp.append htr_Ma
  · have hEq' : CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_Mp ++ Δ_Ma)
        ((E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL ++
          E₁.auxMotiveBinders .here rLs rL) := hEq_Ma
    rwa [Tele.append_assoc] at hEq'

/-! ### 2d. `ctxEquiv_teleTake`, `restore_ctor_fields_small`, and `restore_ctor_fields_tele` -/

private theorem ctxEquiv_teleTake {ζ : Sigs} {E : Env ζ} {ℓ a n : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ₁ Δ₂ : Ctx ζ ℓ a (a + n)}
    (hEq : CtxEquiv E (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂)) (k : Nat) (hk : k ≤ n) :
    CtxEquiv E (Γ₁ ++ teleTake Δ₁ k hk) (Γ₂ ++ teleTake Δ₂ k hk) := by
  have hgo : ∀ (d m : Nat) (hdm : m + d = n) (hm : m ≤ n),
      CtxEquiv E (Γ₁ ++ teleTake Δ₁ m hm) (Γ₂ ++ teleTake Δ₂ m hm) := by
    intro d; induction d with
    | zero =>
      intro m hdm hm
      have hmEq : m = n := by omega
      subst hmEq
      rwa [teleTake_full, teleTake_full]
    | succ d ih =>
      intro m hdm hm
      have h1 := ih (m + 1) (by omega) (by omega)
      rw [teleTake_succ Δ₁ ⟨m, by omega⟩, teleTake_succ Δ₂ ⟨m, by omega⟩] at h1
      cases h1 with
      | snoc h' _ => exact h'
  exact hgo (n - k) k (by omega) hk

theorem openTerm_closedAt_mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) :
    ∀ {t : OpenTermH Hd₁} {d : Nat}, t.ClosedAt d → (t.mapHead f).ClosedAt d := by
  intro t; induction t with
  | bound _ => intro _ h; exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
  | app _ _ iha ihb => intro _ ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
  | lam _ _ iha ihb | pi _ _ iha ihb => intro _ ⟨ha, hb⟩; exact ⟨iha ha, ihb hb⟩
  | letE _ _ _ iha ihv ihb => intro _ ⟨ha, hv, hb⟩; exact ⟨iha ha, ihv hv, ihb hb⟩
  | proj _ _ _ ihs => intro _ hs; exact ihs hs

private theorem extMapCtx_teleTake_rb (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ a n : Nat} (Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ a (a + n))
    (k : Nat) (hk : k ≤ n) :
    extMapCtx P b syn bev (teleTake Δ k hk) = teleTake (extMapCtx P b syn bev Δ) k hk := by
  induction k with
  | zero => rw [teleTake_zero, teleTake_zero]; rfl
  | succ k ih =>
    rw [teleTake_succ Δ ⟨k, hk⟩, teleTake_succ (extMapCtx P b syn bev Δ) ⟨k, hk⟩]
    change (extMapCtx P b syn bev (teleTake Δ k (Nat.le_of_succ_le hk))).snoc
        (extMap P b syn bev (teleAt Δ ⟨k, hk⟩)) =
      (teleTake (extMapCtx P b syn bev Δ) k (Nat.le_of_succ_le hk)).snoc
        (teleAt (extMapCtx P b syn bev Δ) ⟨k, hk⟩)
    rw [ih (Nat.le_of_succ_le hk), teleTake_entry Δ ⟨k, hk⟩,
      teleTake_entry (extMapCtx P b syn bev Δ) ⟨k, hk⟩]
    congr 1
    have hEnt : ∀ {a₀ b₀ : Nat}
        (Θ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ a₀ b₀)
        {p : Nat} (ha : a₀ ≤ p) (hb : p < b₀),
        Ctx.entry (extMapCtx P b syn bev Θ) ha hb = extMap P b syn bev (Ctx.entry Θ ha hb) := by
      intro a₀ b₀ Θ; induction Θ with
      | nil => intro p ha hb; omega
      | @snoc b' Θ' A ihΘ =>
        intro p ha hb
        by_cases hp : p = b'
        · subst hp
          change Ctx.entry ((extMapCtx P b syn bev Θ').snoc (extMap P b syn bev A)) ha hb =
            extMap P b syn bev (Ctx.entry (Θ'.snoc A) ha hb)
          simp [Ctx.entry]
        · change Ctx.entry ((extMapCtx P b syn bev Θ').snoc (extMap P b syn bev A)) ha hb = _
          simp only [Ctx.entry, hp, ↓reduceDIte]
          exact ihΘ ha (by omega)
    exact (hEnt Δ (Nat.le_add_right a k) (Nat.add_lt_add_left hk a)).symm

theorem extMapCtx_paramsUp_rb (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length)) =
      ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params := by
  exact axMapCtx_of_prefix (.step .refl) (extTerm P b syn bev) bev.fe.params

theorem restoreExpr_reads_conv_ofCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    {t : OpenTerm} {g' : GenTerm} {n : Nat}
    {Γ_exp : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0 n}
    {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n}
    {φ : Nat → Option (Var n)}
    {e : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n}
    {T : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n}
    (hrest : restoreExprT syn.genP (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName (OpenTerm.toGen t) = some g')
    (hpl : privLevelsOk (syn.universes.map ULevel.param) t)
    (hav : t.AvoidsPriv bev.priv)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ
      ((extMapCtx P b syn bev Γ_exp){recLs P b syn bev hlay}))
    (hrd : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup (LocalContext.ofCtx Γ_exp) φ (OpenTerm.close bev.priv t) e)
    (hTy : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢
      (extMap P b syn bev e){recLs P b syn bev hlay} : T) :
    let E₁ := P.E.snoc (.inductive (blockOf P b syn bev))
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    ∃ (t' : Term) (e' : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n),
      GenTerm.toTerm? g' = some t' ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) φ t' e' ∧
      (E₁[Γ] ⊢ e' ≡ (extMap P b syn bev e){rLs} : T) := by
  intro E₁ ρ₁ rLs hnd_rec
  have hτ : E₁[(LocalContext.ofCtx Γ).toCtx] ⊢ Subst.id ⊣ (extMapCtx P b syn bev (LocalContext.ofCtx Γ_exp).toCtx){rLs} := by
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]
    exact ctxEquiv_id_substWF (ctxEquiv_symm hEq) (ctxEquiv_wf_right hEq hΓ)
  have hlet : ∀ v : Var n, ∃ Tv,
      E₁[(LocalContext.ofCtx Γ).toCtx] ⊢ (LocalContext.ofCtx Γ).letSubst v ≡
        ((extMap P b syn bev ((LocalContext.ofCtx Γ_exp).letSubst v)){rLs}).subst Subst.id : Tv := by
    intro v
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]
    have hv := hΓ.var v
    exact ⟨Γ.get v, hv⟩
  have hTy' : E₁[(LocalContext.ofCtx Γ).toCtx] ⊢
      ((extMap P b syn bev (e.subst (LocalContext.ofCtx Γ_exp).letSubst)){rLs}).subst Subst.id : T := by
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id, Expr.subst_id]
    exact hTy
  obtain ⟨t', e', ht', hrd', hconv'⟩ :=
    restoreExpr_reads_conv P b syn bev hlay ctorNames
      hrest hpl hav (by rwa [localTele_ofCtx_toCtx]) hτ hlet hrd hTy'
  rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, localTele_ofCtx_letSubst,
    Expr.subst_id, Expr.subst_id, Expr.subst_id] at hconv'
  exact ⟨t', e', ht', hrd', hconv'⟩

/-- Restore constructor fields `gc.fields` at the small base context `Γ_P = params{rLs}`.
Returns `Δ_f_small` with `TeleReads` for `fields'`, `CtxEquiv` to `(extMapCtx ev.Φ){rLs}`, and
`CtxEquiv` (after `castEnd`) to `((blockDecor P b syn bev).srcFields sSort c){rLs}`. -/
theorem restore_ctor_fields_small (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    (fields' : List (OpenBinderH GenHead))
    (hfields_rest : gc.fields.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some fields') :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let j := fromSortIdx b.types.length syn.registry.length sSort
    let c_exp := toExpCtorIdx P b syn bev sSort c
    let ev := bev.ctor j c_exp
    let hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
      rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
    let hnf : (blockSig P b syn bev).allCtorArity sSort c = ev.nf :=
      blockSig_allCtorArity_eq_nf P b syn bev sSort c
    ∃ Δ_f : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
        bev.fe.np (bev.fe.np + ev.nf),
      fields'.map Prod.fst = gc.fields.map Prod.fst ∧
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
        ((E₁.get .here).block.params{rLs}) fields' Δ_f ∧
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_f)
        ((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev ev.Φ){rLs}) ∧
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_f.castEnd (congrArg (bev.fe.np + ·) hnf.symm))
        ((E₁.get .here).block.params{rLs} ++ ((blockDecor P b syn bev).srcFields sSort c){rLs}) := by
  intro I E₁ ρ₁ rLs hnd_rec j c_exp ev hPlen hnf
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hPwf : E₁[(E₁.get .here).block.params{rLs}] ⊢ ok := by
    simpa using (hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hgcMem : gc ∈ (syn.genSorts j).ctors := List.mem_of_getElem? hgc
  have hPFnd : (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst).Nodup := by
    have h1 := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1 j gc hgcMem
    have hsub1 : (syn.genP.map Prod.fst).Sublist
        (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId)) :=
      (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
    exact h1.sublist ((hsub1.append (List.Sublist.refl _)).trans (List.sublist_append_left _ _))
  obtain ⟨⟨hfl0, hfRd⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
  have hfl : gc.fields.length = ev.nf := hfl0
  obtain ⟨hfAv, _, _⟩ := genCtor_avoidsPriv P b syn bev hlay j c_exp gc hgc
  obtain ⟨hmapLen, hmapGet⟩ := list_mapM_getElem hfields_rest
  have hfNames : fields'.map Prod.fst = gc.fields.map Prod.fst := by
    apply List.ext_getElem (by simp [hmapLen])
    intro i hi1 hi2
    simp only [List.getElem_map]
    have h1 := hmapGet i (by simp at hi2; exact hi2) (by simp at hi1; exact hi1)
    simp only [Option.map_eq_some_iff] at h1
    obtain ⟨g', _, hEq⟩ := h1
    rw [← hEq]
  have hNoRecToAll : ∀ {m : Nat} {G : Ctx _ syn.universes.length 0 m} {e₁ e₂ T : Expr _ syn.universes.length m},
      DefeqNoRec P.E I G e₁ e₂ T → E₁[G] ⊢ e₁ ≡ e₂ : T := fun h =>
    h.mono (K₂ := .all) (fun _ _ _ => trivial)
  have hgo : ∀ (k : Nat) (hk : k ≤ ev.nf),
      ∃ Δ_k : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + k),
        TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen
          ((E₁.get .here).block.params{rLs}) (fields'.take k) Δ_k ∧
        (E₁[(E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ k hk)){rLs}] ⊢ ok) ∧
        CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_k)
          ((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ k hk)){rLs}) := by
    intro k; induction k with
    | zero =>
      intro hk
      refine ⟨.nil, TeleReads.nil (n := bev.fe.np) (syn.genP.map Prod.fst) hPlen _, ?_, ?_⟩
      · rw [teleTake_zero]; exact hPwf
      · rw [teleTake_zero]; exact ctxEquiv_refl hPwf
    | succ k ih =>
      intro hk
      obtain ⟨Δ_k, htr_k, hExtCtxWF, hEq_k⟩ := ih (Nat.le_of_succ_le hk)
      let g : Fin ev.nf := ⟨k, hk⟩
      obtain ⟨ft, hftEq, hftCl, hftPl, hftRd⟩ := hfRd g
      have hftAv : ft.AvoidsPriv bev.priv := hfAv k (by omega) ft hftEq
      have hmapK := hmapGet k (by omega) (by omega)
      simp only [Option.map_eq_some_iff] at hmapK
      obtain ⟨g_rest, hg_rest, hgPairEq⟩ := hmapK
      have hrestF : restoreExprT syn.genP (restoreMaps b syn ctorNames).template
          (restoreMaps b syn ctorNames).recName (OpenTerm.toGen ft) = some (fields'[k]'(by omega)).2 := by
        have h2 : (fields'[k]'(by omega)).2 = g_rest := congrArg Prod.snd hgPairEq.symm
        rw [h2, ← hftEq]; exact hg_rest
      have hAtTy : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
          teleTake ev.Φ k (Nat.le_of_succ_le hk)] ⊢ teleAt ev.Φ g : .sort (ev.u g) :=
        (ev.ann_conv g).right
      have hExpMapEq : (extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ k (Nat.le_of_succ_le hk))){rLs} =
          (E₁.get .here).block.params{rLs} ++
            (extMapCtx P b syn bev (teleTake ev.Φ k (Nat.le_of_succ_le hk))){rLs} := by
        unfold extMapCtx
        rw [axMapCtx_append, Ctx.instL_append]
        exact congrArg (· ++ _) (congrArg (InstLevel.inst rLs) (extMapCtx_paramsUp_rb P b syn bev))
      have hExtTy : E₁[(E₁.get .here).block.params{rLs} ++
          (extMapCtx P b syn bev (teleTake ev.Φ k (Nat.le_of_succ_le hk))){rLs}] ⊢
          (extMap P b syn bev (teleAt ev.Φ g)){rLs} : .sort (ev.u g){rLs} := by
        have h1 := (hNoRecToAll (extMap_defeq P b syn bev hlay hAtTy)).instLevel rLs
        rwa [hExpMapEq] at h1
      have hΓkWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_k] ⊢ ok :=
        ctxEquiv_wf_left hEq_k hExtCtxWF
      have hTyΓk : E₁[(E₁.get .here).block.params{rLs} ++ Δ_k] ⊢
          (extMap P b syn bev (teleAt ev.Φ g)){rLs} : .sort (ev.u g){rLs} :=
        ctxEquiv_toLeft hEq_k hExtTy
      obtain ⟨t_k, e_k, ht_k, hrd_k, hconv_k⟩ :=
        restoreExpr_reads_conv_ofCtx P b syn bev hlay ctorNames
          (Γ_exp := bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ k (Nat.le_of_succ_le hk))
          (Γ := (E₁.get .here).block.params{rLs} ++ Δ_k)
          hrestF hftPl hftAv hΓkWF (hExpMapEq.symm ▸ hEq_k) hftRd hTyΓk
      have htakeNames : (fields'.take k).map Prod.fst = (gc.fields.take k).map Prod.fst := by
        rw [List.map_take, List.map_take, hfNames]
      have hxNot : (fields'[k]'(by omega)).1 ∉ syn.genP.map Prod.fst ++ (fields'.take k).map Prod.fst := by
        rw [htakeNames]
        have hnameK : (fields'[k]'(by omega)).1 = (gc.fields[k]'(by omega)).1 := by rw [← hgPairEq]
        rw [hnameK]
        have htakeS : gc.fields.take (k + 1) = gc.fields.take k ++ [gc.fields[k]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hsub : (syn.genP.map Prod.fst ++ (gc.fields.take k).map Prod.fst ++ [(gc.fields[k]'(by omega)).1]).Sublist
            (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) := by
          rw [List.append_assoc, ← List.map_singleton, ← List.map_append, ← htakeS]
          exact List.Sublist.append_left (List.Sublist.map _ (List.take_sublist _ _)) _
        have hnd' := hPFnd.sublist hsub
        rw [List.nodup_append] at hnd'
        intro hm; exact hnd'.2.2 _ hm _ List.mem_cons_self rfl
      have hcl_k : (fields'[k]'(by omega)).2.ClosedAt 0 :=
        restoreExprT_closedAt syn.genP (restoreMaps b syn ctorNames).template
          (restoreMaps b syn ctorNames).recName (restoreMaps_template_props P b syn bev ctorNames)
          (OpenTerm.toGen ft).treeSize (Nat.le_refl _) hrestF
          (openTerm_closedAt_mapHead SessionHead.toGen hftCl)
      have htakeSucc : fields'.take (k + 1) = fields'.take k ++ [fields'[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      refine ⟨Δ_k.snoc e_k, ?_, ?_, ?_⟩
      · rw [htakeSucc]
        exact htr_k.snoc hxNot hcl_k ht_k (htakeNames.symm ▸ hrd_k)
      · rw [teleTake_succ ev.Φ g]
        exact hExtCtxWF.snoc ⟨(ev.u g){rLs}, hExtTy⟩
      · rw [teleTake_succ ev.Φ g]
        change CtxEquiv E₁ (((E₁.get .here).block.params{rLs} ++ Δ_k).snoc e_k)
          (((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ k (Nat.le_of_succ_le hk))){rLs}).snoc
            ((extMap P b syn bev (teleAt ev.Φ g)){rLs}))
        exact .snoc hEq_k (.single ⟨(ev.u g){rLs}, hconv_k⟩)
  obtain ⟨Δ_f, htr_f, _, hEq_f⟩ := hgo ev.nf (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at htr_f
  rw [teleTake_full] at hEq_f
  have hStage := ctxEquiv_instL rLs (blockOf_stage_fields_ctxEquiv P b syn bev hlay sSort c)
  rw [Ctx.instL_append, Ctx.instL_append] at hStage
  have hParamsEq : I.params.map (.step .refl) = (E₁.get .here).block.params := rfl
  rw [hParamsEq] at hStage
  have hcastCE : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D₁ D₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₁),
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ D₁) ((E₁.get .here).block.params{rLs} ++ D₂) →
      CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ D₁.castEnd hm) ((E₁.get .here).block.params{rLs} ++ D₂.castEnd hm) := by
    intro _ _ hm _ _ h; subst hm; exact h
  have hEq_pub : CtxEquiv E₁ ((E₁.get .here).block.params{rLs} ++ Δ_f.castEnd (congrArg (bev.fe.np + ·) hnf.symm))
      ((E₁.get .here).block.params{rLs} ++ ((blockDecor P b syn bev).srcFields sSort c){rLs}) := by
    have h1 := ctxEquiv_trans hEq_f hStage
    have h2 := hcastCE (congrArg (bev.fe.np + ·) hnf.symm) _ _ h1
    have hcastCancel : ∀ {a₀ m₁ m₂ : Nat} (hm : m₁ = m₂)
        (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length a₀ m₁),
        ((D.castEnd hm){rLs}).castEnd hm.symm = D{rLs} := by
      intro _ _ _ hm _; subst hm; rfl
    rwa [hcastCancel] at h2
  exact ⟨Δ_f, hfNames, htr_f, hEq_f, hEq_pub⟩

/-- Weakened constructor fields telescope in any well-formed context `Γ` equivalent to `Γ_tgt`
whose first `np` binders match `params{rLs}`. -/
theorem restore_ctor_fields_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    (fields' : List (OpenBinderH GenHead))
    (hfields_rest : gc.fields.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some fields')
    {n_ctx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∃ rest, pref = syn.genP.map Prod.fst ++ rest)
    (hfresh : ∀ x ∈ gc.fields, x.1 ∉ pref)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay}) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let arity := (blockSig P b syn bev).allCtorArity sSort c
    ∃ Δ_f : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx (n_ctx + arity),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ fields' Δ_f ∧
      CtxEquiv E₁ (Γ ++ Δ_f)
        (Γ_tgt ++ Ctx.substN (fun q => .var (Fin.castLE hnp_le q)) arity
          (((blockDecor P b syn bev).srcFields sSort c){rLs})) := by
  intro I E₁ ρ₁ rLs hnd_rec arity
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  let j := fromSortIdx b.types.length syn.registry.length sSort
  let c_exp := toExpCtorIdx P b syn bev sSort c
  let ev := bev.ctor j c_exp
  have hnf : arity = ev.nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
  obtain ⟨Δ_small, hfNames, htr_small, _, hEq_pub⟩ :=
    restore_ctor_fields_small P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay sSort c
  have hPubWF : E₁[(E₁.get .here).block.params{rLs} ++ ((blockDecor P b syn bev).srcFields sSort c){rLs}] ⊢ ok := by
    have h1 := hrfe.1.instLevel rLs; rwa [Ctx.instL_append] at h1
  have hSmallCastWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_small.castEnd (congrArg (bev.fe.np + ·) hnf.symm)] ⊢ ok :=
    ctxEquiv_wf_left hEq_pub hPubWF
  have hSmallWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_small] ⊢ ok := by
    have hcast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np m₁),
        (E₁[(E₁.get .here).block.params{rLs} ++ D.castEnd hm] ⊢ ok) →
        (E₁[(E₁.get .here).block.params{rLs} ++ D] ⊢ ok) := by
      intro _ _ hm _ h; subst hm; exact h
    exact hcast _ _ hSmallCastWF
  let r : Ren bev.fe.np n_ctx := Fin.castLE hnp_le
  have hSubP_Γ : E₁[Γ] ⊢ (fun v => .var (r v)) ⊣ (E₁.get .here).block.params{rLs} := fun q =>
    ctxEquiv_toLeft hEq (hSubP q)
  have hfresh' : ∀ x ∈ fields', x.1 ∉ pref := by
    intro x hx
    have hmem : x.1 ∈ gc.fields.map Prod.fst := hfNames ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hmem
    rw [← hyEq]; exact hfresh y hy
  have htr_ren := htr_small.rename hE₁ r hlen hSmallWF hΓ hSubP_Γ
    (localMapT_prefix_le hPlen hlen hnp_le hprefP) hfresh'
  have hlenEq : fields'.length = arity := by
    have h1 := htr_small.length_eq
    have h2 : fields'.length = ev.nf := by dsimp only [ev, j, c_exp] at *; omega
    exact h2.trans hnf.symm
  have hcastTR : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx m₁),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ fields' D →
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ fields' (D.castEnd hm) := by
    intro _ _ hm _ h; subst hm; exact h
  let Δ_cast : Ctx _ syn.recUniverses.length bev.fe.np (bev.fe.np + arity) :=
    Δ_small.castEnd (congrArg (bev.fe.np + ·) hnf.symm)
  have hΔ_eq : (Ctx.renameN r (Δ_small.castEnd htr_small.length_eq)).castEnd (congrArg (n_ctx + ·) hlenEq) =
      Ctx.renameN r Δ_cast := by
    have hgo2 : ∀ {m₁ m₂ m₃ : Nat} (h1 : m₁ = m₂) (h2 : m₁ = m₃) (h3 : m₂ = m₃)
        (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length bev.fe.np (bev.fe.np + m₁)),
        (Ctx.renameN r (D.castEnd (congrArg (bev.fe.np + ·) h1))).castEnd (congrArg (n_ctx + ·) h3) =
          Ctx.renameN r (D.castEnd (congrArg (bev.fe.np + ·) h2)) := by
      intro _ _ _ h1 h2 h3 _; subst h1; subst h2; rfl
    have hlenF : ev.nf = fields'.length := by
      have h1 := htr_small.length_eq
      dsimp only [ev, j, c_exp] at *; omega
    exact hgo2 hlenF hnf.symm hlenEq Δ_small
  refine ⟨Ctx.renameN r Δ_cast, hΔ_eq ▸ hcastTR (congrArg (n_ctx + ·) hlenEq) _ htr_ren, ?_⟩
  have hWF1 : E₁[Γ ++ Ctx.substN (fun v => .var (r v)) arity Δ_cast] ⊢ ok :=
    ctxWF_substN_rb hΓ hSubP_Γ hSmallCastWF
  have hCE1 := ctxEquiv_substN hΓ hSubP_Γ hEq_pub hWF1
  have hCE := ctxEquiv_trans hCE1 (ctxEquiv_append_same_right hEq (ctxEquiv_wf_right hCE1 hWF1))
  rwa [ctx_substN_var_eq_renameN] at hCE

/-! ### 2e. `restore_ih_small` and `restore_ih_tele_and_indices` -/

theorem pi_body_isType_rb {ζ : Sigs} {E : Env ζ} {ℓ a : Nat} :
    ∀ {b : Nat} {Γ : Ctx ζ ℓ 0 a} (Δ : Ctx ζ ℓ a b) {B : Expr ζ ℓ b} {u : Level ℓ},
      (E[Γ] ⊢ Δ.pi B : .sort u) → ∃ u', E[Γ ++ Δ] ⊢ B : .sort u'
  | _, _, .nil, _, u, h => ⟨u, h⟩
  | _, _, .snoc Δ' A, B, _, h => by
    obtain ⟨u1, h1⟩ := pi_body_isType_rb Δ' h
    obtain ⟨_, ⟨u2, h2⟩⟩ := Defeq.forallE_inv h1
    exact ⟨u2, h2⟩

theorem apps_arg_typed_rb {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∀ {k : Nat} {f : Expr ζ ℓ n} {xs : Fin k → Expr ζ ℓ n} {T : Expr ζ ℓ n},
      (E[Γ] ⊢ f.apps xs : T) → ∀ i : Fin k, ∃ Ti, E[Γ] ⊢ xs i : Ti
  | 0, _, _, _, _, i => Fin.elim0 i
  | k + 1, f, xs, T, h, i => by
    rw [Expr.apps_last] at h
    obtain ⟨A, B, hf, ha, _⟩ := Defeq.app_inv h
    cases i using Fin.lastCases with
    | last => exact ⟨A, ha⟩
    | cast j => exact apps_arg_typed_rb hf j

start_proof restore_ih_small_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    (fields' : List (OpenBinderH GenHead))
    (hfields_rest : gc.fields.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some fields')
    (Δ_f_small : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
      bev.fe.np (bev.fe.np + (bev.ctor (fromSortIdx b.types.length syn.registry.length sSort)
        (toExpCtorIdx P b syn bev sSort c)).nf))
    (hEq_f_small : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev)))
      (((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay} ++ Δ_f_small)
      (((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay} ++
        (extMapCtx P b syn bev (bev.ctor (fromSortIdx b.types.length syn.registry.length sSort)
          (toExpCtorIdx P b syn bev sSort c)).Φ){recLs P b syn bev hlay}))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c))
    (args' : List (OpenBinderH GenHead)) (indices' : List GenTerm)
    (hih_lt : k.val < gc.ihs.length)
    (hargs_rest : (gc.ihs[k.val]'hih_lt).args.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some args')
    (hidx_rest : (gc.ihs[k.val]'hih_lt).indices.mapM
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName) = some indices') :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let j := fromSortIdx b.types.length syn.registry.length sSort
    let c_exp := toExpCtorIdx P b syn bev sSort c
    let ev := bev.ctor j c_exp
    let k_ev : Fin ev.recFields.length := ⟨k.val, by
      cases sSort with
      | inl s => exact k.isLt
      | inr a => exact k.isLt⟩
    let g := ev.recFields[k_ev]
    let recArity := ev.recArity k_ev
    let Γ_g := (E₁.get .here).block.params{rLs} ++ teleTake Δ_f_small g.val g.isLt.le
    let pref_g := syn.genP.map Prod.fst ++ (fields'.take g.val).map Prod.fst
    let hlen_g : pref_g.length = bev.fe.np + g.val := by
      have h1 := bev.reads.2.2.2.2.2.2.1.1
      have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
      have ⟨hml, _⟩ := list_mapM_getElem hfields_rest
      have hgLt : g.val < ev.nf := g.isLt
      simp only [pref_g, List.length_append, List.length_map, List.length_take]
      dsimp only [ev] at hgLt ⊢; omega
    let ih := gc.ihs[k.val]'hih_lt
    ih.field.val = g.val ∧
    ih.target = ev.recTargetFin k_ev ∧
    args'.map Prod.fst = ih.args.map Prod.fst ∧
    ∃ (hidxLen' : indices'.length = bev.fe.nidx (ev.recTargetFin k_ev))
      (Δ_args : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
        (bev.fe.np + g.val) (bev.fe.np + g.val + recArity)),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref_g hlen_g Γ_g args' Δ_args ∧
      CtxEquiv E₁ (Γ_g ++ Δ_args)
        ((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} ++
          (extMapCtx P b syn bev (ev.recTele k_ev)){rLs}) ∧
      ∀ i : Fin (bev.fe.nidx (ev.recTargetFin k_ev)),
        ∃ (t_i : Term) (e_i T_i : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
            (bev.fe.np + g.val + recArity)),
          (indices'[i.val]'(by omega)).ClosedAt 0 ∧
          GenTerm.toTerm? (indices'[i.val]'(by omega)) = some t_i ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_g ++ Δ_args))
            (localMapT (pref_g ++ args'.map Prod.fst) (bev.fe.np + g.val + recArity)) t_i e_i ∧
          (E₁[Γ_g ++ Δ_args] ⊢ e_i ≡ (extMap P b syn bev (ev.recIndices k_ev i)){rLs} : T_i) := by
  intro I E₁ ρ₁ rLs hnd_rec j c_exp ev k_ev g recArity Γ_g pref_g hlen_g ih
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hPwf : E₁[(E₁.get .here).block.params{rLs}] ⊢ ok := by
    simpa using (hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hgcMem : gc ∈ (syn.genSorts j).ctors := List.mem_of_getElem? hgc
  have hihMem : ih ∈ gc.ihs := List.getElem_mem hih_lt
  obtain ⟨⟨_, _⟩, _, ⟨_, hihSpec⟩⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
  obtain ⟨_, _, hihAvAll⟩ := genCtor_avoidsPriv P b syn bev hlay j c_exp gc hgc
  obtain ⟨hargsAv, hidxAv⟩ := hihAvAll ih hihMem
  obtain ⟨hfieldsLen, hfieldsGet⟩ := list_mapM_getElem hfields_rest
  have hfNames : fields'.map Prod.fst = gc.fields.map Prod.fst := by
    apply List.ext_getElem (by simp [hfieldsLen])
    intro i hi1 hi2
    simp only [List.getElem_map]
    have h1 := hfieldsGet i (by simp at hi2; exact hi2) (by simp at hi1; exact hi1)
    simp only [Option.map_eq_some_iff] at h1
    obtain ⟨g', _, hEq⟩ := h1; rw [← hEq]
  have hprefEq : pref_g = syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst := by
    dsimp only [pref_g]; rw [List.map_take, List.map_take, hfNames]
  obtain ⟨hargsMapLen0, hargsMapGet0⟩ := list_mapM_getElem hargs_rest
  have hargsMapLen : ih.args.length = args'.length := hargsMapLen0
  have hargsMapGet : ∀ i (h1 : i < ih.args.length) (h2 : i < args'.length),
      Option.map (fun x => ((ih.args[i]'h1).1, x))
        (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
          (restoreMaps b syn ctorNames).recName (ih.args[i]'h1).2) = some (args'[i]'h2) :=
    hargsMapGet0
  have hargsNames : args'.map Prod.fst = ih.args.map Prod.fst := by
    apply List.ext_getElem (by simp [hargsMapLen])
    intro i hi1 hi2
    simp only [List.getElem_map]
    have h1 := hargsMapGet i (by simp at hi2; exact hi2) (by simp at hi1; exact hi1)
    simp only [Option.map_eq_some_iff] at h1
    obtain ⟨g', _, hEq⟩ := h1; rw [← hEq]
  obtain ⟨hidxMapLen0, hidxMapGet0⟩ := list_mapM_getElem hidx_rest
  have hidxMapLen : ih.indices.length = indices'.length := hidxMapLen0
  have hidxMapGet : ∀ i (h1 : i < ih.indices.length) (h2 : i < indices'.length),
      restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName (ih.indices[i]'h1) = some (indices'[i]'h2) :=
    hidxMapGet0
  -- Connect `hihSpec k_ev` with `ev.recExit k_ev`:
  have hkSpec := hihSpec k_ev
  have hihField : ih.field.val = g.val := hkSpec.1
  have hspecMatch := hkSpec.2
  clear * - hPwf hgenWF hgcMem hihMem hargsAv hidxAv hprefEq hargsNames hidxMapLen hidxMapGet hihField
    hspecMatch hEq_f_small hargsMapGet hargsMapLen hlay

resume_proof restore_ih_small_parts := by
  -- Destruct `ev.exit g` (known to be `.recursive` by `ev.recFields_get_isRec k_ev`):
  have hisRec : ev.isRec g = true := ev.recFields_get_isRec k_ev
  have hExitRec : ∃ (_ : ih.target = ev.recTargetFin k_ev)
      (hargsLen : ih.args.length = recArity)
      (hidxLen : ih.indices.length = bev.fe.nidx (ev.recTargetFin k_ev)),
      (∀ i : Fin recArity,
        ∃ at' : OpenTerm, (ih.args[i.val]'(by omega)).2 = OpenTerm.toGen at' ∧
          at'.ClosedAt 0 ∧ privLevelsOk (syn.universes.map ULevel.param) at' ∧
          Reads bev.fe.expEnv .all
            (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
            syn.universes bev.universes_nodup
            (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
              teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele k_ev) i.val i.isLt.le))
            (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
              (ih.args.take i.val).map Prod.fst) (bev.fe.np + g.val + i.val))
            (OpenTerm.close bev.priv at') (teleAt (ev.recTele k_ev) i)) ∧
      (∀ i : Fin (bev.fe.nidx (ev.recTargetFin k_ev)),
        ∃ it' : OpenTerm, ih.indices[i.val]'(by omega) = OpenTerm.toGen it' ∧
          it'.ClosedAt 0 ∧ privLevelsOk (syn.universes.map ULevel.param) it' ∧
          Reads bev.fe.expEnv .all
            (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
            syn.universes bev.universes_nodup
            (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
              teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k_ev))
            (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
              ih.args.map Prod.fst) (bev.fe.np + g.val + recArity))
            (OpenTerm.close bev.priv it') (ev.recIndices k_ev i)) := by
    have hgo : ∀ (ex : ExitEv bev.fe (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
          teleTake ev.Φ g.val g.isLt.le) (ev.Φw g) (ev.u g)),
        (match ex with
         | .ordinary _ _ => False
         | .recursive arity Δ t' κ _ _ =>
           ih.target = t' ∧
           ∃ (hargsLen : ih.args.length = arity) (hidxLen : ih.indices.length = bev.fe.nidx t'),
             (∀ i : Fin arity,
               ∃ at' : OpenTerm, (ih.args[i.val]'(by rw [hargsLen]; exact i.isLt)).2 = OpenTerm.toGen at' ∧
                 at'.ClosedAt 0 ∧ privLevelsOk (syn.universes.map ULevel.param) at' ∧
                 Reads bev.fe.expEnv .all
                   (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
                   syn.universes bev.universes_nodup
                   (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                     teleTake ev.Φ g.val g.isLt.le ++ teleTake Δ i.val i.isLt.le))
                   (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
                     (ih.args.take i.val).map Prod.fst) (bev.fe.np + g.val + i.val))
                   (OpenTerm.close bev.priv at') (teleAt Δ i)) ∧
             (∀ i : Fin (bev.fe.nidx t'),
               ∃ it' : OpenTerm, ih.indices[i.val]'(by rw [hidxLen]; exact i.isLt) = OpenTerm.toGen it' ∧
                 it'.ClosedAt 0 ∧ privLevelsOk (syn.universes.map ULevel.param) it' ∧
                 Reads bev.fe.expEnv .all
                   (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
                   syn.universes bev.universes_nodup
                   (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                     teleTake ev.Φ g.val g.isLt.le ++ Δ))
                   (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
                     ih.args.map Prod.fst) (bev.fe.np + g.val + arity))
                   (OpenTerm.close bev.priv it') (κ i))) →
        (ev.exit g = ex) →
        (∃ (_ : ih.target = ev.recTargetFin k_ev)
          (hargsLen : ih.args.length = recArity)
          (hidxLen : ih.indices.length = bev.fe.nidx (ev.recTargetFin k_ev)),
          (∀ i : Fin recArity,
            ∃ at' : OpenTerm, (ih.args[i.val]'(by omega)).2 = OpenTerm.toGen at' ∧
              at'.ClosedAt 0 ∧ privLevelsOk (syn.universes.map ULevel.param) at' ∧
              Reads bev.fe.expEnv .all
                (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
                syn.universes bev.universes_nodup
                (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                  teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele k_ev) i.val i.isLt.le))
                (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
                  (ih.args.take i.val).map Prod.fst) (bev.fe.np + g.val + i.val))
                (OpenTerm.close bev.priv at') (teleAt (ev.recTele k_ev) i)) ∧
          (∀ i : Fin (bev.fe.nidx (ev.recTargetFin k_ev)),
            ∃ it' : OpenTerm, ih.indices[i.val]'(by omega) = OpenTerm.toGen it' ∧
              it'.ClosedAt 0 ∧ privLevelsOk (syn.universes.map ULevel.param) it' ∧
              Reads bev.fe.expEnv .all
                (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
                syn.universes bev.universes_nodup
                (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                  teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k_ev))
                (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
                  ih.args.map Prod.fst) (bev.fe.np + g.val + recArity))
                (OpenTerm.close bev.priv it') (ev.recIndices k_ev i))) := by
      intro ex hmatch hex
      cases ex with
      | ordinary _ _ => exact False.elim hmatch
      | recursive arity Δ t' κ _ _ =>
        have hrecEq : ev.recExit k_ev = ⟨arity, t', Δ, κ⟩ := by
          unfold CtorEv.recExit CtorEv.recExitAux
          split
          · contradiction
          · rename_i ar2 Δ2 t2 κ2 _ _ h2
            rw [hex] at h2; cases h2; rfl
        obtain ⟨hT, hargsLen, hidxLen, hA, hI⟩ := hmatch
        have hsub : ∀ (rx : Leap.SessionTheory.RecExit bev.fe g.val),
            rx = ⟨arity, t', Δ, κ⟩ →
            ∃ (_ : ih.target = rx.target)
              (hargsLen' : ih.args.length = rx.arity)
              (hidxLen' : ih.indices.length = bev.fe.nidx rx.target),
              (∀ i : Fin rx.arity,
                ∃ at' : OpenTerm, (ih.args[i.val]'(by omega)).2 = OpenTerm.toGen at' ∧
                  at'.ClosedAt 0 ∧ privLevelsOk (syn.universes.map ULevel.param) at' ∧
                  Reads bev.fe.expEnv .all
                    (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
                    syn.universes bev.universes_nodup
                    (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                      teleTake ev.Φ g.val g.isLt.le ++ teleTake rx.tele i.val i.isLt.le))
                    (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
                      (ih.args.take i.val).map Prod.fst) (bev.fe.np + g.val + i.val))
                    (OpenTerm.close bev.priv at') (teleAt rx.tele i)) ∧
              (∀ i : Fin (bev.fe.nidx rx.target),
                ∃ it' : OpenTerm, ih.indices[i.val]'(by omega) = OpenTerm.toGen it' ∧
                  it'.ClosedAt 0 ∧ privLevelsOk (syn.universes.map ULevel.param) it' ∧
                  Reads bev.fe.expEnv .all
                    (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
                    syn.universes bev.universes_nodup
                    (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                      teleTake ev.Φ g.val g.isLt.le ++ rx.tele))
                    (localMapT (syn.genP.map Prod.fst ++ (gc.fields.take g.val).map Prod.fst ++
                      ih.args.map Prod.fst) (bev.fe.np + g.val + rx.arity))
                    (OpenTerm.close bev.priv it') (rx.idx i)) := by
          intro rx hrx; subst hrx
          exact ⟨hT, hargsLen, hidxLen, hA, hI⟩
        exact hsub (ev.recExit k_ev) hrecEq
    exact hgo (ev.exit g) hspecMatch rfl
  obtain ⟨hT, hargsLen, hidxLen, hArgsRd, hIdxRd⟩ := hExitRec
  refine ⟨hihField, hT, hargsNames, by omega, ?_⟩
  clear * - hPwf hgenWF hgcMem hihMem hargsAv hidxAv hprefEq hargsNames hidxMapLen hidxMapGet hEq_f_small
    hargsMapGet hargsMapLen hArgsRd hIdxRd hisRec hargsLen hidxLen hlay

resume_proof restore_ih_small_parts := by
  -- `Nodup` of `pref_g ++ ih.args.map Prod.fst`:
  have hPFAnd : (pref_g ++ ih.args.map Prod.fst).Nodup := by
    rw [hprefEq]
    have h1 := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1 j gc hgcMem
    have hsub1 : (syn.genP.map Prod.fst).Sublist
        (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId)) :=
      (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
    have hsub2 : ((gc.fields.take g.val).map Prod.fst).Sublist (gc.fields.map Prod.fst) :=
      List.Sublist.map _ (List.take_sublist _ _)
    have hsub3 : (ih.args.map Prod.fst).Sublist
        (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) :=
      (List.sublist_append_left _ _).trans
        (sublist_of_mem_flatMap (fun h => h.args.map Prod.fst ++ [h.ihId]) hihMem)
    exact h1.sublist ((hsub1.append hsub2).append hsub3)
  -- Base `CtxEquiv` at `g` via `ctxEquiv_teleTake`:
  have hEq_g : CtxEquiv E₁ Γ_g
      ((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs}) := by
    have h1 := ctxEquiv_teleTake hEq_f_small g.val g.isLt.le
    have h2 : teleTake ((extMapCtx P b syn bev ev.Φ){rLs}) g.val g.isLt.le =
        (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} := by
      have hcast : ∀ {a₀ m : Nat} (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length a₀ (a₀ + m))
          (k' : Nat) (hk' : k' ≤ m), teleTake (D{rLs}) k' hk' = (teleTake D k' hk'){rLs} := by
        intro a₀ m D k'; induction k' with
        | zero => intro _; rw [teleTake_zero, teleTake_zero]; rfl
        | succ k' ihk =>
          intro hk'
          rw [teleTake_succ (D{rLs}) ⟨k', hk'⟩, teleTake_succ D ⟨k', hk'⟩]
          change (teleTake (D{rLs}) k' _).snoc (teleAt (D{rLs}) ⟨k', hk'⟩) =
            (teleTake D k' _){rLs}.snoc (teleAt D ⟨k', hk'⟩){rLs}
          rw [ihk (Nat.le_of_succ_le hk'), teleTake_entry, teleTake_entry, Ctx.entry_instL]
      rw [hcast, ← extMapCtx_teleTake_rb]
    rwa [h2] at h1
  -- `TeleWF` of `ev.recTele k_ev` and typing of `ev.recIndices k_ev` in `expEnv`:
  have ⟨hΔexpWF, hconvExp⟩ := recExit_spec ev g hisRec
  have hNoRecToAll : ∀ {m : Nat} {G : Ctx _ syn.universes.length 0 m} {e₁ e₂ T : Expr _ syn.universes.length m},
      DefeqNoRec P.E I G e₁ e₂ T → E₁[G] ⊢ e₁ ≡ e₂ : T := fun h =>
    h.mono (K₂ := .all) (fun _ _ _ => trivial)
  have hExpΦ_g_wf : E₁[(E₁.get .here).block.params{rLs} ++
      (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs}] ⊢ ok := by
    have hgoWF : ∀ (m : Nat) (hm : m ≤ ev.nf),
        E₁[(E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ m hm)){rLs}] ⊢ ok := by
      intro m; induction m with
      | zero => intro _; rw [teleTake_zero]; exact hPwf
      | succ m ihm =>
        intro hm
        have hp := ihm (Nat.le_of_succ_le hm)
        have hAt := (ev.ann_conv ⟨m, hm⟩).right
        have h1 := (hNoRecToAll (extMap_defeq P b syn bev hlay hAt)).instLevel rLs
        have hExpEq : (extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
              teleTake ev.Φ m (Nat.le_of_succ_le hm))){rLs} =
            (E₁.get .here).block.params{rLs} ++
              (extMapCtx P b syn bev (teleTake ev.Φ m (Nat.le_of_succ_le hm))){rLs} := by
          unfold extMapCtx; rw [axMapCtx_append, Ctx.instL_append]
          exact congrArg (· ++ _) (congrArg (InstLevel.inst rLs) (extMapCtx_paramsUp_rb P b syn bev))
        rw [hExpEq] at h1
        rw [teleTake_succ ev.Φ ⟨m, hm⟩]
        exact hp.snoc ⟨(ev.u ⟨m, hm⟩){rLs}, h1⟩
    exact hgoWF g.val g.isLt.le
  -- `TeleWF` of `ev.recTele k_ev` gives typing of `teleAt (ev.recTele k_ev) i`:
  have hRecTeleAt : ∀ i : Fin recArity, ∃ u_i,
      bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele k_ev) i.val i.isLt.le] ⊢
        teleAt (ev.recTele k_ev) i : .sort u_i := by
    have hExpBaseWF : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le] ⊢ ok := ev.ctxWF_prefix g.val g.isLt.le
    have hFullExpWF : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k_ev] ⊢ ok :=
      hΔexpWF.appendCtxWF hExpBaseWF
    intro i
    have h1 := ctxWF_teleTake_rb hFullExpWF (i.val + 1) i.isLt
    rw [teleTake_succ (ev.recTele k_ev) i] at h1
    cases h1 with | snoc _ hA => exact hA
  clear * - hargsAv hidxAv hprefEq hargsNames hidxMapLen hidxMapGet hargsMapGet hargsMapLen hArgsRd hIdxRd
    hargsLen hidxLen hPFAnd hEq_g hconvExp hExpΦ_g_wf hRecTeleAt hlay hNoRecToAll

resume_proof restore_ih_small_parts := by
  -- Build `Δ_args` step-by-step via `restoreExpr_reads_conv_ofCtx`:
  have hgo : ∀ (m : Nat) (hm : m ≤ recArity),
      ∃ Δ_m : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
          (bev.fe.np + g.val) (bev.fe.np + g.val + m),
        TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref_g hlen_g Γ_g (args'.take m) Δ_m ∧
        (E₁[(E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} ++
          (extMapCtx P b syn bev (teleTake (ev.recTele k_ev) m hm)){rLs}] ⊢ ok) ∧
        CtxEquiv E₁ (Γ_g ++ Δ_m)
          ((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} ++
            (extMapCtx P b syn bev (teleTake (ev.recTele k_ev) m hm)){rLs}) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨.nil, TeleReads.nil (n := bev.fe.np + g.val) pref_g hlen_g Γ_g, ?_, ?_⟩
      · rw [teleTake_zero]; exact hExpΦ_g_wf
      · rw [teleTake_zero]; exact hEq_g
    | succ m ihM =>
      intro hm
      obtain ⟨Δ_m, htr_m, hExtMwf, hEq_m⟩ := ihM (Nat.le_of_succ_le hm)
      let i : Fin recArity := ⟨m, hm⟩
      obtain ⟨at', hatEq, hatCl, hatPl, hatRd⟩ := hArgsRd i
      have hatAv : at'.AvoidsPriv bev.priv := hargsAv m (by omega) at' hatEq
      have hmapM := hargsMapGet m (by omega) (by omega)
      simp only [Option.map_eq_some_iff] at hmapM
      obtain ⟨g_rest, hg_rest, hgPairEq⟩ := hmapM
      have hrestA : restoreExprT syn.genP (restoreMaps b syn ctorNames).template
          (restoreMaps b syn ctorNames).recName (OpenTerm.toGen at') = some (args'[m]'(by omega)).2 := by
        have h2 : (args'[m]'(by omega)).2 = g_rest := congrArg Prod.snd hgPairEq.symm
        rw [h2, ← hatEq]; exact hg_rest
      obtain ⟨u_i, hAtTy⟩ := hRecTeleAt i
      have hExpMapEq : (extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele k_ev) m (Nat.le_of_succ_le hm))){rLs} =
          (E₁.get .here).block.params{rLs} ++
            (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} ++
            (extMapCtx P b syn bev (teleTake (ev.recTele k_ev) m (Nat.le_of_succ_le hm))){rLs} := by
        unfold extMapCtx
        rw [axMapCtx_append, axMapCtx_append, Ctx.instL_append, Ctx.instL_append]
        exact congrArg (fun X => X ++ _ ++ _) (congrArg (InstLevel.inst rLs) (extMapCtx_paramsUp_rb P b syn bev))
      have hExtTy : E₁[(E₁.get .here).block.params{rLs} ++
          (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} ++
          (extMapCtx P b syn bev (teleTake (ev.recTele k_ev) m (Nat.le_of_succ_le hm))){rLs}] ⊢
          (extMap P b syn bev (teleAt (ev.recTele k_ev) i)){rLs} : .sort u_i{rLs} := by
        have h1 := (hNoRecToAll (extMap_defeq P b syn bev hlay hAtTy)).instLevel rLs
        rwa [hExpMapEq] at h1
      have hΓmWF : E₁[Γ_g ++ Δ_m] ⊢ ok := ctxEquiv_wf_left hEq_m hExtMwf
      have hTyΓm : E₁[Γ_g ++ Δ_m] ⊢
          (extMap P b syn bev (teleAt (ev.recTele k_ev) i)){rLs} : .sort u_i{rLs} :=
        ctxEquiv_toLeft hEq_m hExtTy
      obtain ⟨t_m, e_m, ht_m, hrd_m, hconv_m⟩ :=
        restoreExpr_reads_conv_ofCtx P b syn bev hlay ctorNames
          (Γ_exp := bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ teleTake (ev.recTele k_ev) m (Nat.le_of_succ_le hm))
          (Γ := Γ_g ++ Δ_m)
          hrestA hatPl hatAv hΓmWF (hExpMapEq.symm ▸ hEq_m) hatRd hTyΓm
      have htakeNames : (args'.take m).map Prod.fst = (ih.args.take m).map Prod.fst := by
        rw [List.map_take, List.map_take, hargsNames]
      have hxNot : (args'[m]'(by omega)).1 ∉ pref_g ++ (args'.take m).map Prod.fst := by
        rw [htakeNames]
        have hnameM : (args'[m]'(by omega)).1 = (ih.args[m]'(by omega)).1 := by rw [← hgPairEq]
        rw [hnameM]
        have htakeS : ih.args.take (m + 1) = ih.args.take m ++ [ih.args[m]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have hsub : (pref_g ++ (ih.args.take m).map Prod.fst ++ [(ih.args[m]'(by omega)).1]).Sublist
            (pref_g ++ ih.args.map Prod.fst) := by
          rw [List.append_assoc, ← List.map_singleton, ← List.map_append, ← htakeS]
          exact List.Sublist.append_left (List.Sublist.map _ (List.take_sublist _ _)) _
        have hnd' := hPFAnd.sublist hsub
        rw [List.nodup_append] at hnd'
        intro hm2; exact hnd'.2.2 _ hm2 _ List.mem_cons_self rfl
      have hcl_m : (args'[m]'(by omega)).2.ClosedAt 0 :=
        restoreExprT_closedAt syn.genP (restoreMaps b syn ctorNames).template
          (restoreMaps b syn ctorNames).recName (restoreMaps_template_props P b syn bev ctorNames)
          (OpenTerm.toGen at').treeSize (Nat.le_refl _) hrestA
          (openTerm_closedAt_mapHead SessionHead.toGen hatCl)
      have htakeSucc : args'.take (m + 1) = args'.take m ++ [args'[m]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      refine ⟨Δ_m.snoc e_m, ?_, ?_, ?_⟩
      · rw [htakeSucc]
        have hrd_m' : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_g ++ Δ_m))
            (localMapT (pref_g ++ (args'.take m).map Prod.fst) (bev.fe.np + g.val + m)) t_m e_m := by
          rwa [hprefEq, htakeNames]
        exact htr_m.snoc hxNot hcl_m ht_m hrd_m'
      · rw [teleTake_succ (ev.recTele k_ev) i]
        exact hExtMwf.snoc ⟨u_i{rLs}, hExtTy⟩
      · rw [teleTake_succ (ev.recTele k_ev) i]
        change CtxEquiv E₁ ((Γ_g ++ Δ_m).snoc e_m)
          (((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} ++
            (extMapCtx P b syn bev (teleTake (ev.recTele k_ev) m (Nat.le_of_succ_le hm))){rLs}).snoc
            ((extMap P b syn bev (teleAt (ev.recTele k_ev) i)){rLs}))
        exact .snoc hEq_m (.single ⟨u_i{rLs}, hconv_m⟩)
  obtain ⟨Δ_args, htr_args, hExtFullWF, hEq_args⟩ := hgo recArity (Nat.le_refl _)
  rw [List.take_of_length_le (by omega)] at htr_args
  rw [teleTake_full] at hExtFullWF hEq_args
  have hΓargsWF : E₁[Γ_g ++ Δ_args] ⊢ ok := ctxEquiv_wf_left hEq_args hExtFullWF
  refine ⟨Δ_args, htr_args, hEq_args, ?_⟩
  clear * - hΓargsWF hconvExp hEq_args hIdxRd hidxAv hidxMapGet hidxMapLen hidxLen hargsNames hprefEq hlay
    hNoRecToAll

finish_proof restore_ih_small_parts := by
  -- Restore each `ih.indices[i]` using `apps_arg_typed_rb` + `pi_body_isType_rb` on `hconvExp.right`:
  have ⟨uBody, hAppsExpTy⟩ := pi_body_isType_rb (ev.recTele k_ev) hconvExp.right
  have hExpMapFull : (extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k_ev)){rLs} =
      (E₁.get .here).block.params{rLs} ++
        (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} ++
        (extMapCtx P b syn bev (ev.recTele k_ev)){rLs} := by
    unfold extMapCtx
    rw [axMapCtx_append, axMapCtx_append, Ctx.instL_append, Ctx.instL_append]
    exact congrArg (fun X => X ++ _ ++ _) (congrArg (InstLevel.inst rLs) (extMapCtx_paramsUp_rb P b syn bev))
  obtain ⟨it', hitEq, hitCl, hitPl, hitRd⟩ := hIdxRd i
  have hitAv : it'.AvoidsPriv bev.priv := hidxAv i.val (by omega) it' hitEq
  have hrestI : restoreExprT syn.genP (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName (OpenTerm.toGen it') = some (indices'[i.val]'(by omega)) := by
    rw [← hitEq]; exact hidxMapGet i.val (by omega) (by omega)
  have ⟨T_exp, hIdxExpTy⟩ : ∃ T_exp,
      bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k_ev] ⊢ ev.recIndices k_ev i : T_exp := by
    obtain ⟨T_i, hTi⟩ := apps_arg_typed_rb hAppsExpTy (Fin.natAdd bev.fe.np i)
    change bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k_ev] ⊢
      Fin.append (Leap.SessionTheory.paramVars bev.fe.np _) (ev.recIndices k_ev) (Fin.natAdd bev.fe.np i) : T_i at hTi
    rw [Fin.append_right] at hTi
    exact ⟨T_i, hTi⟩
  have hIdxExtTy : E₁[(E₁.get .here).block.params{rLs} ++
      (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} ++
      (extMapCtx P b syn bev (ev.recTele k_ev)){rLs}] ⊢
      (extMap P b syn bev (ev.recIndices k_ev i)){rLs} : (extMap P b syn bev T_exp){rLs} := by
    have h1 := (hNoRecToAll (extMap_defeq P b syn bev hlay hIdxExpTy)).instLevel rLs
    rwa [hExpMapFull] at h1
  have hIdxTyΓ : E₁[Γ_g ++ Δ_args] ⊢
      (extMap P b syn bev (ev.recIndices k_ev i)){rLs} : (extMap P b syn bev T_exp){rLs} :=
    ctxEquiv_toLeft hEq_args hIdxExtTy
  obtain ⟨t_i, e_i, ht_i, hrd_i, hconv_i⟩ :=
    restoreExpr_reads_conv_ofCtx P b syn bev hlay ctorNames
      (Γ_exp := bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k_ev)
      (Γ := Γ_g ++ Δ_args)
      hrestI hitPl hitAv hΓargsWF (hExpMapFull.symm ▸ hEq_args) hitRd hIdxTyΓ
  have hcl_i : (indices'[i.val]'(by omega)).ClosedAt 0 :=
    restoreExprT_closedAt syn.genP (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName (restoreMaps_template_props P b syn bev ctorNames)
      (OpenTerm.toGen it').treeSize (Nat.le_refl _) hrestI
      (openTerm_closedAt_mapHead SessionHead.toGen hitCl)
  have hrd_i' : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_g ++ Δ_args))
      (localMapT (pref_g ++ args'.map Prod.fst) (bev.fe.np + g.val + recArity)) t_i e_i := by
    rwa [hprefEq, hargsNames]
  exact ⟨t_i, e_i, (extMap P b syn bev T_exp){rLs}, hcl_i, ht_i, hrd_i', hconv_i⟩

/-- Restore `ih.args` and `ih.indices` at the small base context `Γ_P ++ teleTake Δ_f_small g`
where `Δ_f_small` comes from `restore_ctor_fields_small`. -/
theorem restore_ih_small (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    (fields' : List (OpenBinderH GenHead))
    (hfields_rest : gc.fields.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some fields')
    (Δ_f_small : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
      bev.fe.np (bev.fe.np + (bev.ctor (fromSortIdx b.types.length syn.registry.length sSort)
        (toExpCtorIdx P b syn bev sSort c)).nf))
    (hEq_f_small : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev)))
      (((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay} ++ Δ_f_small)
      (((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay} ++
        (extMapCtx P b syn bev (bev.ctor (fromSortIdx b.types.length syn.registry.length sSort)
          (toExpCtorIdx P b syn bev sSort c)).Φ){recLs P b syn bev hlay}))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c))
    (args' : List (OpenBinderH GenHead)) (indices' : List GenTerm)
    (hih_lt : k.val < gc.ihs.length)
    (hargs_rest : (gc.ihs[k.val]'hih_lt).args.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some args')
    (hidx_rest : (gc.ihs[k.val]'hih_lt).indices.mapM
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName) = some indices') :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let j := fromSortIdx b.types.length syn.registry.length sSort
    let c_exp := toExpCtorIdx P b syn bev sSort c
    let ev := bev.ctor j c_exp
    let k_ev : Fin ev.recFields.length := ⟨k.val, by
      cases sSort with
      | inl s => exact k.isLt
      | inr a => exact k.isLt⟩
    let g := ev.recFields[k_ev]
    let recArity := ev.recArity k_ev
    let Γ_g := (E₁.get .here).block.params{rLs} ++ teleTake Δ_f_small g.val g.isLt.le
    let pref_g := syn.genP.map Prod.fst ++ (fields'.take g.val).map Prod.fst
    let hlen_g : pref_g.length = bev.fe.np + g.val := by
      have h1 := bev.reads.2.2.2.2.2.2.1.1
      have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
      have ⟨hml, _⟩ := list_mapM_getElem hfields_rest
      have hgLt : g.val < ev.nf := g.isLt
      simp only [pref_g, List.length_append, List.length_map, List.length_take]
      dsimp only [ev] at hgLt ⊢; omega
    let ih := gc.ihs[k.val]'hih_lt
    ih.field.val = g.val ∧
    ih.target = ev.recTargetFin k_ev ∧
    args'.map Prod.fst = ih.args.map Prod.fst ∧
    ∃ (hidxLen' : indices'.length = bev.fe.nidx (ev.recTargetFin k_ev))
      (Δ_args : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
        (bev.fe.np + g.val) (bev.fe.np + g.val + recArity)),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref_g hlen_g Γ_g args' Δ_args ∧
      CtxEquiv E₁ (Γ_g ++ Δ_args)
        ((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} ++
          (extMapCtx P b syn bev (ev.recTele k_ev)){rLs}) ∧
      ∀ i : Fin (bev.fe.nidx (ev.recTargetFin k_ev)),
        ∃ (t_i : Term) (e_i T_i : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
            (bev.fe.np + g.val + recArity)),
          (indices'[i.val]'(by omega)).ClosedAt 0 ∧
          GenTerm.toTerm? (indices'[i.val]'(by omega)) = some t_i ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_g ++ Δ_args))
            (localMapT (pref_g ++ args'.map Prod.fst) (bev.fe.np + g.val + recArity)) t_i e_i ∧
          (E₁[Γ_g ++ Δ_args] ⊢ e_i ≡ (extMap P b syn bev (ev.recIndices k_ev i)){rLs} : T_i) :=
  restore_ih_small_parts P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest Δ_f_small hEq_f_small k args' indices' hih_lt hargs_rest hidx_rest

/-- Unified recursive-field argument telescope for primary and auxiliary constructors. -/
def allIhArgTele {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields s c) → Expr ζ ℓ n)
    (k : Fin (ι.allCtorNIhs s c)) : Ctx ζ ℓ n (n + ι.allCtorIhArity s c k) :=
  match s, c, fds, recFds, k with
  | .inl s₀, c, fds, _, k =>
    (((E.get η).block.ctors s₀ c).recursive k).instantiatedTelescope ls (Fin.append ps fds)
  | .inr a, c, fds, recFds, k =>
    (((E.get η).block.auxSorts a).ctors c).instantiatedIhTele η ls
      (Fin.append (Fin.append ps fds) recFds) k

/-- Unified recursive-field target indices for primary and auxiliary constructors. -/
def allIhArgIndices {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields s c) → Expr ζ ℓ n)
    (k : Fin (ι.allCtorNIhs s c)) :
    Fin (ι.allNindices (ι.allCtorIhTarget s c k)) → Expr ζ ℓ (n + ι.allCtorIhArity s c k) :=
  match s, c, fds, recFds, k with
  | .inl s₀, c, fds, _, k =>
    (((E.get η).block.ctors s₀ c).recursive k).instantiatedIndices η ls (Fin.append ps fds)
  | .inr a, c, fds, recFds, k =>
    (((E.get η).block.auxSorts a).ctors c).instantiatedIhIndices η ls
      (Fin.append (Fin.append ps fds) recFds) k

theorem allIhArgTele_instL {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ ℓ' n : Nat} (ls : Fin ι.nlevels → Level ℓ) (ls' : Fin ℓ → Level ℓ')
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields s c) → Expr ζ ℓ n)
    (k : Fin (ι.allCtorNIhs s c)) :
    (allIhArgTele E η ls ps s c fds recFds k){ls'} =
      allIhArgTele E η (fun q => (ls q){ls'}) (fun q => (ps q){ls'}) s c
        (fun f => (fds f){ls'}) (fun r => (recFds r){ls'}) k := by
  cases s with
  | inl s₀ =>
    simp only [allIhArgTele, RecField.instantiatedTelescope_instL]
    congr 1; funext v; cases v using Fin.addCases <;> simp
  | inr a =>
    simp only [allIhArgTele, AuxCtor.instantiatedIhTele_instL]
    congr 1; funext v; cases v using Fin.addCases with
    | left w => cases w using Fin.addCases <;> simp
    | right r => simp

theorem allIhArgIndices_instL {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ ℓ' n : Nat} (ls : Fin ι.nlevels → Level ℓ) (ls' : Fin ℓ → Level ℓ')
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields s c) → Expr ζ ℓ n)
    (k : Fin (ι.allCtorNIhs s c))
    (i : Fin (ι.allNindices (ι.allCtorIhTarget s c k))) :
    (allIhArgIndices E η ls ps s c fds recFds k i){ls'} =
      allIhArgIndices E η (fun q => (ls q){ls'}) (fun q => (ps q){ls'}) s c
        (fun f => (fds f){ls'}) (fun r => (recFds r){ls'}) k i := by
  cases s with
  | inl s₀ =>
    simp only [allIhArgIndices, RecField.instantiatedIndices_instL]
    congr 1; funext v; cases v using Fin.addCases <;> simp
  | inr a =>
    simp only [allIhArgIndices, AuxCtor.instantiatedIhIndices_instL]
    congr 1; funext v; cases v using Fin.addCases with
    | left w => cases w using Fin.addCases <;> simp
    | right r => simp

theorem allIhArgTele_subst {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n m : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (σ : Subst ζ ℓ n m)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields s c) → Expr ζ ℓ n)
    (k : Fin (ι.allCtorNIhs s c)) :
    Ctx.substN σ (ι.allCtorIhArity s c k) (allIhArgTele E η ls ps s c fds recFds k) =
      allIhArgTele E η ls (fun q => (ps q).subst σ) s c
        (fun f => (fds f).subst σ) (fun r => (recFds r).subst σ) k := by
  cases s with
  | inl s₀ =>
    simp only [allIhArgTele, RecField.instantiatedTelescope_subst]
    congr 1; funext v; cases v using Fin.addCases <;> simp [Subst.comp]
  | inr a =>
    simp only [allIhArgTele, AuxCtor.instantiatedIhTele_subst]
    congr 1; funext v; cases v using Fin.addCases with
    | left w => cases w using Fin.addCases <;> simp [Subst.comp]
    | right r => simp [Subst.comp]

theorem allIhArgIndices_subst {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n m : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (σ : Subst ζ ℓ n m)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields s c) → Expr ζ ℓ n)
    (k : Fin (ι.allCtorNIhs s c))
    (i : Fin (ι.allNindices (ι.allCtorIhTarget s c k))) :
    (allIhArgIndices E η ls ps s c fds recFds k i).subst (σ.liftN (ι.allCtorIhArity s c k)) =
      allIhArgIndices E η ls (fun q => (ps q).subst σ) s c
        (fun f => (fds f).subst σ) (fun r => (recFds r).subst σ) k i := by
  cases s with
  | inl s₀ =>
    simp only [allIhArgIndices, RecField.instantiatedIndices_subst]
    congr 1; funext v; cases v using Fin.addCases <;> simp [Subst.comp]
  | inr a =>
    simp only [allIhArgIndices, AuxCtor.instantiatedIhIndices_subst]
    congr 1; funext v; cases v using Fin.addCases with
    | left w => cases w using Fin.addCases <;> simp [Subst.comp]
    | right r => simp [Subst.comp]

/-- Unified public field position of recursive field `k` in `blockDecor`. -/
theorem blockDecor_ihFieldPos_val (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c)) :
    let j := fromSortIdx b.types.length syn.registry.length sSort
    let ev := bev.ctor j (toExpCtorIdx P b syn bev sSort c)
    let k_ev : Fin ev.recFields.length := ⟨k.val, by cases sSort <;> exact k.isLt⟩
    (((blockDecor P b syn bev).ctorPerm sSort c).toLean
      ((blockSig P b syn bev).allCtorIhFieldPos sSort c k)).val = (ev.recFields[k_ev]).val := by
  cases sSort with
  | inl s =>
    simp [blockDecor, CtorEv.stablePerm, IndSig.allCtorIhFieldPos, fromSortIdx, toExpCtorIdx]
    rfl
  | inr a =>
    let e := bev.entry a
    let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
    have hinv := perm.left_inv (Fin.cast (bev.dims_aux_nf a c)
      ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[k]))
    exact congrArg Fin.val hinv

/-- Unified recursive-field bridge combining `blockOf_stage_recField_inv_prim` and
`blockOf_stage_recField_inv_aux`. -/
theorem blockOf_stage_recField_inv (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let j := fromSortIdx b.types.length syn.registry.length sSort
    let ev := bev.ctor j (toExpCtorIdx P b syn bev sSort c)
    let k_ev : Fin ev.recFields.length := ⟨k.val, by cases sSort <;> exact k.isLt⟩
    let arity := ι.allCtorArity sSort c
    let g := ev.recFields[k_ev]
    let recArity := ι.allCtorIhArity sSort c k
    let pubCtx : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 (ι.nparams + arity) :=
      (E₁.get .here).block.params ++ dec.srcFields sSort c
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let recFdsPub : Fin (ι.allCtorNrecFields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun r => .var ⟨ι.nparams + ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let wkG : Ren (bev.fe.np + g.val) (ι.nparams + arity) :=
      fun v => ⟨v.val, by
        have hv := v.isLt; have _hg := g.isLt
        have hnf : arity = ev.nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
        dsimp [ι, blockSig] at *; omega⟩
    let stageRecTele : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) (ι.nparams + arity + recArity) :=
      (Ctx.renameN wkG (extMapCtx P b syn bev (ev.recTele k_ev))).castEnd (by cases sSort <;> rfl)
    let blockRecTele := allIhArgTele E₁ .here Level.param psPub sSort c fdsPub recFdsPub k
    CtxEquiv E₁ (pubCtx ++ stageRecTele) (pubCtx ++ blockRecTele) ∧
    (∀ i : Fin (ι.allNindices (ι.allCtorIhTarget sSort c k)),
      ∃ T : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity + recArity),
        E₁[pubCtx ++ stageRecTele] ⊢
          (extMap P b syn bev (ev.recIndices k_ev (i.cast (by
            have h1 := blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin k_ev)
            cases sSort <;> exact h1)))).rename
            ((Fin.cast (by cases sSort <;> rfl)).comp (Ren.liftN wkG (ev.recArity k_ev))) ≡
          allIhArgIndices E₁ .here Level.param psPub sSort c fdsPub recFdsPub k i : T) := by
  cases sSort with
  | inl s =>
    cases k with | mk kv hkv =>
    have hbase := blockOf_stage_recField_inv_prim P b syn bev hlay s c ⟨kv, hkv⟩
    exact ⟨hbase.1, fun i => hbase.2 i⟩
  | inr a =>
    cases k with | mk kv hkv =>
    have hbase := blockOf_stage_recField_inv_aux P b syn bev hlay a c ⟨kv, hkv⟩
    exact ⟨hbase.1, fun i => hbase.2 i⟩

theorem ren_liftN_castAdd_rb {a b : Nat} (ρ : Ren a b) :
    ∀ (k : Nat) (u : Var a), ρ.liftN k (u.castAdd k) = (ρ u).castAdd k
  | 0, _ => rfl
  | k + 1, u => by
    rw [Ren.liftN]
    have h1 : u.castAdd (k + 1) = (u.castAdd k).castSucc := Fin.ext rfl
    rw [h1, Ren.lift_castSucc, ren_liftN_castAdd_rb ρ k u]; rfl

theorem ren_liftN_natAdd_rb {a b : Nat} (ρ : Ren a b) :
    ∀ (k : Nat) (u : Fin k), ρ.liftN k (Fin.natAdd a u) = Fin.natAdd b u
  | 0, u => Fin.elim0 u
  | k + 1, u => by
    rw [Ren.liftN]
    cases u using Fin.lastCases with
    | last =>
      have h1 : Fin.natAdd a (Fin.last k) = Fin.last (a + k) := Fin.ext (by simp)
      have h2 : Fin.natAdd b (Fin.last k) = Fin.last (b + k) := Fin.ext (by simp)
      rw [h1, h2, Ren.lift_last]
    | cast w =>
      have h1 : Fin.natAdd a w.castSucc = (Fin.natAdd a w).castSucc := Fin.ext (by simp)
      have h2 : Fin.natAdd b w.castSucc = (Fin.natAdd b w).castSucc := Fin.ext (by simp)
      rw [h1, h2, Ren.lift_castSucc, ren_liftN_natAdd_rb ρ k w]

private theorem ctx_renameN_renameN_rb {ζ : Sigs} {ℓ a b c k : Nat}
    (ρ₁ : Ren a b) (ρ₂ : Ren b c) (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.renameN ρ₂ (Ctx.renameN ρ₁ Δ) = Ctx.renameN (ρ₂.comp ρ₁) Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc m Δ' A ih =>
    change (Ctx.renameN ρ₂ (Ctx.renameN ρ₁ Δ')).snoc ((A.rename (ρ₁.liftN m)).rename (ρ₂.liftN m)) =
      (Ctx.renameN (ρ₂.comp ρ₁) Δ').snoc (A.rename ((ρ₂.comp ρ₁).liftN m))
    rw [ih, Expr.rename_rename, Ren.liftN_comp]

private theorem ctx_renameN_instL_rb {ζ : Sigs} {ℓ ℓ' a b k : Nat}
    (ρ : Ren a b) (ls : Param ℓ → Level ℓ') (Δ : Ctx ζ ℓ a (a + k)) :
    (Ctx.renameN ρ Δ){ls} = Ctx.renameN ρ (Δ{ls}) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc m Δ' A ih =>
    change (Ctx.renameN ρ Δ'){ls}.snoc (A.rename (ρ.liftN m)){ls} =
      (Ctx.renameN ρ (Δ'{ls})).snoc (A{ls}.rename (ρ.liftN m))
    rw [ih, Expr.instL_rename]

theorem subst_liftN_var_eq_ren_liftN {ζ : Sigs} {ℓ a b : Nat}
    (ρ : Ren a b) : ∀ (k : Nat),
    Subst.liftN (fun v : Var a => (Expr.var (ρ v) : Expr ζ ℓ b)) k =
      fun v => Expr.var (ρ.liftN k v)
  | 0 => rfl
  | k + 1 => by
    funext v
    rw [Subst.liftN, Ren.liftN]
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last, Ren.lift_last]
    | cast w =>
      rw [Subst.lift_castSucc, Ren.lift_castSucc, subst_liftN_var_eq_ren_liftN ρ k]
      simp [Expr.wk]

start_proof restore_ih_tele_and_indices_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    (fields' : List (OpenBinderH GenHead))
    (hfields_rest : gc.fields.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some fields')
    {n_ctx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∃ rest, pref = syn.genP.map Prod.fst ++ rest)
    (hfresh : ∀ x ∈ gc.fields, x.1 ∉ pref)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    {Δ_f : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
      n_ctx (n_ctx + (blockSig P b syn bev).allCtorArity sSort c)}
    (hEq_f : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) (Γ ++ Δ_f)
      (Γ_tgt ++ Ctx.substN (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q))
        ((blockSig P b syn bev).allCtorArity sSort c)
        (((blockDecor P b syn bev).srcFields sSort c){recLs P b syn bev hlay})))
    (hΓfWF : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ ++ Δ_f] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay})
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c))
    (args' : List (OpenBinderH GenHead)) (indices' : List GenTerm)
    (hih_lt : k.val < gc.ihs.length)
    (hargs_rest : (gc.ihs[k.val]'hih_lt).args.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some args')
    (hidx_rest : (gc.ihs[k.val]'hih_lt).indices.mapM
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName) = some indices')
    (hfresh_args : ∀ x ∈ (gc.ihs[k.val]'hih_lt).args, x.1 ∉ pref) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let arity := ι.allCtorArity sSort c
    let recArity := ι.allCtorIhArity sSort c k
    let target := ι.allCtorIhTarget sSort c k
    let pref_f := pref ++ fields'.map Prod.fst
    let hlen_f : pref_f.length = n_ctx + arity := by
      have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay
        (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c) gc hgc
      have ⟨hml, _⟩ := list_mapM_getElem hfields_rest
      have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
      simp only [pref_f, List.length_append, List.length_map, hlen]
      dsimp only [arity, ι] at hnf ⊢; omega
    let psVar : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) :=
      fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (hnp_le.trans (Nat.le_add_right _ _))⟩
    let fdsVar : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) :=
      fun f => .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let recFdsVar : Fin (ι.allCtorNrecFields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) :=
      fun r => .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let ih := gc.ihs[k.val]'hih_lt
    ih.field.val = ((dec.ctorPerm sSort c).toLean (ι.allCtorIhFieldPos sSort c k)).val ∧
    toSortIdx b.types.length syn.registry.length ih.target = target ∧
    args'.map Prod.fst = ih.args.map Prod.fst ∧
    ∃ (hidxLen' : indices'.length = ι.allNindices target)
      (Δ_args : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) (n_ctx + arity + recArity)),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref_f hlen_f (Γ ++ Δ_f) args' Δ_args ∧
      CtxEquiv E₁ (Γ ++ Δ_f ++ Δ_args)
        (Γ_tgt ++ Ctx.substN (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) arity ((dec.srcFields sSort c){rLs}) ++
          allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k) ∧
      ∀ i : Fin (ι.allNindices target),
        ∃ (t_i : Term) (e_i T_i : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity + recArity)),
          (indices'[i.val]'(by omega)).ClosedAt 0 ∧
          GenTerm.toTerm? (indices'[i.val]'(by omega)) = some t_i ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_args))
            (localMapT (pref_f ++ args'.map Prod.fst) (n_ctx + arity + recArity)) t_i e_i ∧
          (E₁[Γ ++ Δ_f ++ Δ_args] ⊢ e_i ≡
            allIhArgIndices E₁ .here rLs psVar sSort c fdsVar recFdsVar k i : T_i) := by
  intro I E₁ ρ₁ dec ι rLs hnd_rec arity recArity target pref_f hlen_f psVar fdsVar recFdsVar ih
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  let j := fromSortIdx b.types.length syn.registry.length sSort
  let c_exp := toExpCtorIdx P b syn bev sSort c
  let ev := bev.ctor j c_exp
  let k_ev : Fin ev.recFields.length := ⟨k.val, by cases sSort <;> exact k.isLt⟩
  let g := ev.recFields[k_ev]
  have hnf : arity = ev.nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
  have hrecArityEq : ev.recArity k_ev = recArity := by cases sSort <;> rfl
  have htargetEq : toSortIdx b.types.length syn.registry.length (ev.recTargetFin k_ev) = target := by
    cases sSort <;> rfl
  have hnidxEq : ι.allNindices target = bev.fe.nidx (ev.recTargetFin k_ev) := by
    rw [← htargetEq]; exact blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin k_ev)
  -- Step 1: Small field restoration and small IH restoration:
  obtain ⟨Δ_f_small, hfNames, _, hEq_f_small, hEq_pub⟩ :=
    restore_ctor_fields_small P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest
  obtain ⟨hihField, hihTgt, hargsNames, hidxLenSmall, Δ_args_small, htr_args_small, hEq_args_small, hIdxSmall⟩ :=
    restore_ih_small P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest
      Δ_f_small hEq_f_small k args' indices' hih_lt hargs_rest hidx_rest
  have hfieldPosEq : ((dec.ctorPerm sSort c).toLean (ι.allCtorIhFieldPos sSort c k)).val = g.val :=
    blockDecor_ihFieldPos_val P b syn bev sSort c k
  refine ⟨hihField.trans hfieldPosEq.symm, hihTgt ▸ htargetEq, hargsNames, by
    dsimp only [ev, j, c_exp, k_ev] at hidxLenSmall hnidxEq ⊢; omega, ?_⟩
  clear * - hfieldPosEq hprefP hfresh hSubP hEq_f hΓfWF hgc hih_lt hfresh_args hlen hlay hnp_le hE₁ hPlen hnf
    hrecArityEq hnidxEq Δ_f_small hfNames hEq_f_small hEq_pub hargsNames Δ_args_small htr_args_small
    hEq_args_small hIdxSmall

resume_proof restore_ih_tele_and_indices_parts := by
  -- Step 2: Build renamings `wkG`, `r_pub`, and `r_g = r_pub ∘ wkG`:
  let pubCtx : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 (ι.nparams + arity) :=
    (E₁.get .here).block.params ++ dec.srcFields sSort c
  let wkG : Ren (bev.fe.np + g.val) (ι.nparams + arity) :=
    Fin.castLE (Nat.add_le_add_left (show g.val ≤ arity by rw [hnf]; exact g.isLt.le) bev.fe.np)
  let r_pub : Ren (ι.nparams + arity) (n_ctx + arity) := Ren.liftN (Fin.castLE hnp_le) arity
  let r_g : Ren (bev.fe.np + g.val) (n_ctx + arity) := r_pub.comp wkG
  -- Explicit formula for `r_g`:
  have hr_g_lt : ∀ v : Var (bev.fe.np + g.val), (hv : v.val < bev.fe.np) →
      (r_g v).val = v.val := by
    intro v hv
    have hv1 : wkG v = Fin.castAdd arity ⟨v.val, hv⟩ := Fin.ext rfl
    change (r_pub (wkG v)).val = v.val
    rw [hv1]; dsimp only [r_pub]; rw [ren_liftN_castAdd_rb]; rfl
  have hr_g_ge : ∀ v : Var (bev.fe.np + g.val), ¬(v.val < bev.fe.np) →
      (r_g v).val = n_ctx + (v.val - bev.fe.np) := by
    intro v hv
    have hv1 : wkG v = Fin.natAdd bev.fe.np ⟨v.val - bev.fe.np, by have := v.isLt; have := g.isLt; omega⟩ :=
      Fin.ext (by simp [wkG]; omega)
    change (r_pub (wkG v)).val = n_ctx + (v.val - bev.fe.np)
    rw [hv1]; dsimp only [r_pub]; rw [ren_liftN_natAdd_rb]; rfl
  -- Step 3: Well-formedness and `SubstWF` for `r_pub`, `wkG`, and `r_g`:
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay sSort c
  have hPubWF : E₁[pubCtx{rLs}] ⊢ ok := by
    have h1 := hrfe.1.instLevel rLs
    exact h1
  let Γ_tgtF := Γ_tgt ++ Ctx.substN (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) arity ((dec.srcFields sSort c){rLs})
  have hΓtgtFWF : E₁[Γ_tgtF] ⊢ ok := ctxEquiv_wf_right hEq_f hΓfWF
  have hSubPub_tgt : E₁[Γ_tgtF] ⊢ (fun v => .var (r_pub v)) ⊣ pubCtx{rLs} := by
    have h1 := substWF_liftN_rb hSubP hΓtgtFWF
    have hpubEq : pubCtx{rLs} = (E₁.get .here).block.params{rLs} ++ ((dec.srcFields sSort c){rLs}) :=
      Ctx.instL_append _ _ _
    rwa [← hpubEq, subst_liftN_var_eq_ren_liftN] at h1
  have hSubPub : E₁[Γ ++ Δ_f] ⊢ (fun v => .var (r_pub v)) ⊣ pubCtx{rLs} := fun v =>
    ctxEquiv_toLeft hEq_f (hSubPub_tgt v)
  let Γ_g := (E₁.get .here).block.params{rLs} ++ teleTake Δ_f_small g.val g.isLt.le
  have hSubWkG : E₁[pubCtx{rLs}] ⊢ (fun v => .var (wkG v)) ⊣ Γ_g := by
    intro u
    have hv := hPubWF.var (wkG u)
    have hEqU := ctxEquiv_get_eq (ctxEquiv_symm hEq_pub) (wkG u)
    have hpubEq : pubCtx{rLs} = (E₁.get .here).block.params{rLs} ++ ((dec.srcFields sSort c){rLs}) :=
      Ctx.instL_append _ _ _
    rw [← hpubEq] at hEqU
    have hgetCast : ((E₁.get .here).block.params{rLs} ++ Δ_f_small.castEnd (congrArg (bev.fe.np + ·) hnf.symm)).get (wkG u) =
        (Γ_g.get u).rename wkG := by
      rw [Ctx.get_eq_entry_rename _ (wkG u) u.val (wkG u).isLt rfl,
        Ctx.get_eq_entry_rename Γ_g u u.val u.isLt rfl, Expr.rename_rename]
      congr 1
      by_cases hu : u.val < bev.fe.np
      · rw [Ctx.entry_append_left _ _ (Nat.zero_le _) hu, Ctx.entry_append_left _ _ (Nat.zero_le _) hu]
      · have huLt := u.isLt; have hgLt := g.isLt
        have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
        have huLtAr : u.val < (blockSig P b syn bev).nparams + arity := by dsimp only [ev] at hgLt hnf; omega
        rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) huLtAr,
          Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) huLt]
        have hcastEnt : ∀ {a₀ m₁ m₂ : Nat} (hm : m₁ = m₂)
            (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length a₀ m₁)
            (p : Nat) (h1 : a₀ ≤ p) (h2 : p < m₁),
            Ctx.entry (D.castEnd hm) h1 (hm ▸ h2) = Ctx.entry D h1 h2 := by
          intro _ _ _ hm _ _ _ _; subst hm; rfl
        have huLtNf : u.val < bev.fe.np + ev.nf := by dsimp only [ev] at hgLt ⊢; omega
        have htakeEnt : ∀ {a₀ m : Nat} (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length a₀ (a₀ + m))
            (k' : Nat) (hk' : k' ≤ m) (p : Nat) (h1 : a₀ ≤ p) (h2 : p < a₀ + k'),
            Ctx.entry (teleTake D k' hk') h1 h2 = Ctx.entry D h1 (by omega) := by
          intro a₀ m D k'; induction k' with
          | zero => intro _ _ _ h2; omega
          | succ k' ihk =>
            intro hk' p h1 h2
            rw [teleTake_succ D ⟨k', hk'⟩]
            by_cases hp : p = a₀ + k'
            · subst hp
              change Ctx.entry ((teleTake D k' _).snoc (teleAt D ⟨k', hk'⟩)) h1 h2 = _
              simp only [Ctx.entry, ↓reduceDIte]
              exact teleTake_entry D ⟨k', hk'⟩
            · change Ctx.entry ((teleTake D k' _).snoc (teleAt D ⟨k', hk'⟩)) h1 h2 = _
              simp only [Ctx.entry, hp, ↓reduceDIte]
              exact ihk (Nat.le_of_succ_le hk') p h1 (by omega)
        rw [hcastEnt (congrArg (bev.fe.np + ·) hnf.symm) Δ_f_small u.val (by omega) huLtNf]
        exact (htakeEnt Δ_f_small g.val g.isLt.le u.val (by omega) huLt).symm
    rw [hgetCast] at hEqU
    rw [← Expr.subst_vars] at hEqU
    exact TypeEq.conv hEqU hv
  have hSubRg : E₁[Γ ++ Δ_f] ⊢ (fun v => .var (r_g v)) ⊣ Γ_g := by
    intro u
    have h1 := (hSubWkG u).substitution hSubPub
    rw [Expr.subst_subst] at h1
    have hsubEq : Subst.comp (fun v : Var (bev.fe.np + g.val) => (Expr.var (wkG v) : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.nparams + arity)))
        (fun v : Var (ι.nparams + arity) => (Expr.var (r_pub v) : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity))) =
        fun v => Expr.var (r_g v) := funext fun _ => rfl
    rwa [hsubEq] at h1
  clear * - hprefP hfresh hEq_f hΓfWF hgc hih_lt hfresh_args hlen hlay hE₁ hPlen hnf hrecArityEq hnidxEq
    hfNames hEq_f_small hargsNames Δ_args_small htr_args_small hEq_args_small hIdxSmall pubCtx wkG r_pub r_g
    hr_g_lt hr_g_ge hSubPub Γ_g hSubRg

resume_proof restore_ih_tele_and_indices_parts := by
  -- Step 4: `localMapT` compatibility for `r_g`, and freshness of `args'` in `pref_f`:
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hgcMem : gc ∈ (syn.genSorts j).ctors := List.mem_of_getElem? hgc
  let ih := gc.ihs[k.val]'hih_lt
  have hihMem : ih ∈ gc.ihs := List.getElem_mem hih_lt
  have hCtorNd := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1 j gc hgcMem
  have hPFnd : (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst).Nodup := by
    have hsub1 : (syn.genP.map Prod.fst).Sublist
        (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId)) :=
      (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
    exact hCtorNd.sublist ((hsub1.append (List.Sublist.refl _)).trans (List.sublist_append_left _ _))
  have hFA_nd : (gc.fields.map Prod.fst ++ ih.args.map Prod.fst).Nodup := by
    have hsubA : (ih.args.map Prod.fst).Sublist
        (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) :=
      (List.sublist_append_left _ _).trans
        (sublist_of_mem_flatMap (fun h => h.args.map Prod.fst ++ [h.ihId]) hihMem)
    have hsubF : (gc.fields.map Prod.fst).Sublist
        (syn.genP.map Prod.fst ++ (List.finRange _).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange _).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
          gc.fields.map Prod.fst) := List.sublist_append_right _ _
    exact hCtorNd.sublist (hsubF.append hsubA)
  have hFnd : (fields'.map Prod.fst).Nodup := by
    rw [hfNames]; exact hPFnd.of_append_right
  have hmap_rg : ∀ (id : Nat) (v : Var (bev.fe.np + g.val)),
      localMapT (syn.genP.map Prod.fst ++ (fields'.take g.val).map Prod.fst) (bev.fe.np + g.val) id = some v →
      localMapT pref_f (n_ctx + arity) id = some (r_g v) := by
    intro id v hlm
    simp only [localMapT] at hlm ⊢
    cases hidx : (syn.genP.map Prod.fst ++ (fields'.take g.val).map Prod.fst).idxOf? id with
    | none => rw [hidx] at hlm; simp at hlm
    | some pos =>
      rw [hidx] at hlm
      dsimp only at hlm
      split at hlm
      · rename_i hposLt
        cases hlm
        have ⟨hposLen, hgetPos, hfirst⟩ := List.idxOf?_eq_some_iff.mp hidx
        by_cases hlt : pos < bev.fe.np
        · obtain ⟨rest, hprefEq⟩ := hprefP
          have hgetP : (syn.genP.map Prod.fst)[pos]'(by omega) = id := by
            rw [List.getElem_append_left (by omega)] at hgetPos; exact hgetPos
          have hfirstP : ∀ j' (hj' : j' < pos), ¬(syn.genP.map Prod.fst)[j']'(by omega) = id := by
            intro j' hj'
            have h1 := hfirst j' hj'
            rwa [List.getElem_append_left (by omega)] at h1
          have hidxPref : pref_f.idxOf? id = some pos := by
            rw [List.idxOf?_eq_some_iff]
            refine ⟨by omega, ?_, ?_⟩
            · simp only [pref_f, hprefEq, List.append_assoc]
              rw [List.getElem_append_left (by omega)]; exact hgetP
            · intro j' hj'
              simp only [pref_f, hprefEq, List.append_assoc]
              rw [List.getElem_append_left (by omega)]; exact hfirstP j' hj'
          rw [hidxPref]; simp only [show pos < n_ctx + arity by omega, ↓reduceDIte]
          exact congrArg some (Fin.ext (hr_g_lt ⟨pos, hposLt⟩ hlt).symm)
        · have hfg_lt : pos - bev.fe.np < fields'.length := by
            have := List.length_take (i := g.val) (l := fields')
            simp only [List.length_append, List.length_map, hPlen] at hposLen; omega
          have hgetF : (fields'.map Prod.fst)[pos - bev.fe.np]'(by simp; exact hfg_lt) = id := by
            rw [List.getElem_append_right (by omega)] at hgetPos
            simp only [hPlen, List.getElem_map, List.getElem_take] at hgetPos ⊢
            exact hgetPos
          have hidNotPref : id ∉ pref := by
            have hmem : id ∈ gc.fields.map Prod.fst := by
              rw [← hfNames]; exact hgetF ▸ List.getElem_mem (by simp; exact hfg_lt)
            obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hmem
            rw [← hyEq]; exact hfresh y hy
          have hidxF : (fields'.map Prod.fst).idxOf? id = some (pos - bev.fe.np) := by
            rw [List.idxOf?_eq_some_iff]
            refine ⟨by simp; exact hfg_lt, hgetF, ?_⟩
            intro j' hj' heq
            have hne := List.Nodup.getElem_inj_iff hFnd |>.mp (heq.trans hgetF.symm)
            omega
          have hidxPref : pref_f.idxOf? id = some (n_ctx + (pos - bev.fe.np)) := by
            rw [List.idxOf?_eq_some_iff]
            refine ⟨by rw [hlen_f]; have := hposLt; have := g.isLt; omega, ?_, ?_⟩
            · simp only [pref_f]; rw [List.getElem_append_right (by omega)]
              simp only [hlen, Nat.add_sub_cancel_left]; exact hgetF
            · intro j' hj'
              by_cases hjlt : j' < n_ctx
              · simp only [pref_f]; rw [List.getElem_append_left (by omega)]
                intro heq; exact hidNotPref (heq ▸ List.getElem_mem (by omega))
              · simp only [pref_f]; rw [List.getElem_append_right (by omega)]
                simp only [hlen]
                have h2 := (List.idxOf?_eq_some_iff.mp hidxF).2.2 (j' - n_ctx) (by omega)
                exact h2
          rw [hidxPref]
          have hlt2 : n_ctx + (pos - bev.fe.np) < n_ctx + arity := by
            have := g.isLt; omega
          simp only [hlt2, ↓reduceDIte]
          exact congrArg some (Fin.ext (hr_g_ge ⟨pos, hposLt⟩ hlt).symm)
      · simp at hlm
  have hfresh_args' : ∀ x ∈ args', x.1 ∉ pref_f := by
    intro x hx
    have hmem : x.1 ∈ ih.args.map Prod.fst := hargsNames ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hmem
    rw [← hyEq]
    simp only [pref_f, List.mem_append, not_or]
    refine ⟨hfresh_args y hy, ?_⟩
    rw [hfNames]
    rw [List.nodup_append] at hFA_nd
    intro hmf
    exact hFA_nd.2.2 _ hmf _ (List.mem_map.mpr ⟨y, hy, rfl⟩) rfl
  clear * - hEq_f hΓfWF hgc hih_lt hlen hlay hE₁ hPlen hnf hrecArityEq hnidxEq hEq_f_small hargsNames
    Δ_args_small htr_args_small hEq_args_small hIdxSmall pubCtx wkG r_pub r_g hSubPub Γ_g hSubRg hFA_nd
    hmap_rg hfresh_args'

resume_proof restore_ih_tele_and_indices_parts := by
  -- Step 5: Rename `htr_args_small` along `r_g`:
  have hExtG_wf : E₁[(E₁.get .here).block.params{rLs} ++
      (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} ++
      (extMapCtx P b syn bev (ev.recTele k_ev)){rLs}] ⊢ ok := by
    have ⟨hΔexp, _⟩ := recExit_spec ev g (ev.recFields_get_isRec k_ev)
    have htoAll : ∀ {a₀ b₀ : Nat} {G : Ctx _ syn.universes.length 0 a₀} {D : Ctx _ syn.universes.length a₀ b₀},
        TeleWFR E₁ .noRec (fun _ => True) G D → TeleWF E₁ (fun _ => True) G D := by
      intro a₀ b₀ G D h; induction h with
      | nil => exact .nil
      | snoc _ hA ih =>
        obtain ⟨u, hu, hty⟩ := hA
        exact .snoc ih ⟨u, hu, hty.mono (K₂ := .all) (fun _ _ _ => trivial)⟩
    have h1 := (htoAll (extMap_teleWF P b syn bev hlay hΔexp)).instLevel (Q := fun _ => True) rLs fun _ => trivial
    have hExpBase : (extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
          teleTake ev.Φ g.val g.isLt.le)){rLs} =
        (E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} := by
      unfold extMapCtx; rw [axMapCtx_append, Ctx.instL_append]
      exact congrArg (· ++ _) (congrArg (InstLevel.inst rLs) (extMapCtx_paramsUp_rb P b syn bev))
    rw [hExpBase] at h1
    have hBaseWF : E₁[(E₁.get .here).block.params{rLs} ++
        (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs}] ⊢ ok := by
      have hgoWF : ∀ (m : Nat) (hm : m ≤ ev.nf),
          E₁[(E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ m hm)){rLs}] ⊢ ok := by
        intro m; induction m with
        | zero =>
          intro _; rw [teleTake_zero]
          change E₁[(E₁.get .here).block.params{rLs}] ⊢ ok
          simpa using ((hE₁.inductiveWF .here).params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
        | succ m ihm =>
          intro hm
          have hAt := ((extMap_defeq P b syn bev hlay (ev.ann_conv ⟨m, hm⟩).right).mono
            (K₂ := .all) (fun _ _ _ => trivial)).instLevel rLs
          have hExpEq : (extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
                teleTake ev.Φ m (Nat.le_of_succ_le hm))){rLs} =
              (E₁.get .here).block.params{rLs} ++
                (extMapCtx P b syn bev (teleTake ev.Φ m (Nat.le_of_succ_le hm))){rLs} := by
            unfold extMapCtx; rw [axMapCtx_append, Ctx.instL_append]
            exact congrArg (· ++ _) (congrArg (InstLevel.inst rLs) (extMapCtx_paramsUp_rb P b syn bev))
          rw [hExpEq] at hAt
          rw [teleTake_succ ev.Φ ⟨m, hm⟩]
          exact (ihm (Nat.le_of_succ_le hm)).snoc ⟨(ev.u ⟨m, hm⟩){rLs}, hAt⟩
      exact hgoWF g.val g.isLt.le
    exact h1.appendCtxWF hBaseWF
  have hSmallArgsWF : E₁[Γ_g ++ Δ_args_small] ⊢ ok := ctxEquiv_wf_left hEq_args_small hExtG_wf
  have htr_args_ren := htr_args_small.rename hE₁ r_g hlen_f hSmallArgsWF hΓfWF hSubRg hmap_rg hfresh_args'
  have hargsLenEq : args'.length = recArity := by
    have h1 := htr_args_small.length_eq
    dsimp only [ev, j, c_exp, k_ev] at h1 hrecArityEq; omega
  have hcastTR : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) m₁),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref_f hlen_f (Γ ++ Δ_f) args' D →
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref_f hlen_f (Γ ++ Δ_f) args' (D.castEnd hm) := by
    intro _ _ hm _ h; subst hm; exact h
  let Δ_args_cast : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (bev.fe.np + g.val) (bev.fe.np + g.val + recArity) :=
    Δ_args_small.castEnd (congrArg (bev.fe.np + g.val + ·) hrecArityEq)
  let Δ_args : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) (n_ctx + arity + recArity) :=
    Ctx.renameN r_g Δ_args_cast
  have hΔ_args_eq : (Ctx.renameN r_g (Δ_args_small.castEnd htr_args_small.length_eq)).castEnd (congrArg (n_ctx + arity + ·) hargsLenEq) =
      Δ_args := by
    have hgo2 : ∀ {m₁ m₂ m₃ : Nat} (h1 : m₁ = m₂) (h2 : m₁ = m₃) (h3 : m₂ = m₃)
        (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (bev.fe.np + g.val) (bev.fe.np + g.val + m₁)),
        (Ctx.renameN r_g (D.castEnd (congrArg (bev.fe.np + g.val + ·) h1))).castEnd (congrArg (n_ctx + arity + ·) h3) =
          Ctx.renameN r_g (D.castEnd (congrArg (bev.fe.np + g.val + ·) h2)) := by
      intro _ _ _ h1 h2 h3 _; subst h1; subst h2; rfl
    have hlenA : ev.recArity k_ev = args'.length := by
      exact hrecArityEq.trans hargsLenEq.symm
    exact hgo2 hlenA hrecArityEq hargsLenEq Δ_args_small
  have htr_args : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref_f hlen_f (Γ ++ Δ_f) args' Δ_args :=
    hΔ_args_eq ▸ hcastTR (congrArg (n_ctx + arity + ·) hargsLenEq) _ htr_args_ren
  clear * - hEq_f hΓfWF hgc hih_lt hlen hlay hE₁ hPlen hnf hrecArityEq hnidxEq hEq_f_small hargsNames
    Δ_args_small hEq_args_small hIdxSmall pubCtx wkG r_pub r_g hSubPub Γ_g hSubRg hFA_nd hmap_rg hfresh_args'
    hExtG_wf hSmallArgsWF hargsLenEq Δ_args_cast Δ_args htr_args

resume_proof restore_ih_tele_and_indices_parts := by
  -- Step 6: Chain `CtxEquiv` from `Γ ++ Δ_f ++ Δ_args` through `stageRecTele` to `allIhArgTele`:
  let stageRecTele : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) (ι.nparams + arity + recArity) :=
    (Ctx.renameN wkG (extMapCtx P b syn bev (ev.recTele k_ev))).castEnd (congrArg (ι.nparams + arity + ·) hrecArityEq)
  let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; omega⟩
  let fdsPub : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
    fun f => .var ⟨ι.nparams + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
      by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
  let recFdsPub : Fin (ι.allCtorNrecFields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
    fun r => .var ⟨ι.nparams + ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
      by have hlt := ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
  have hpsEq : (fun q => ((psPub q){rLs}).subst (fun v => .var (r_pub v))) = psVar := by
    funext q
    have h1' : (⟨q.val, by have := q.isLt; omega⟩ : Fin (ι.nparams + arity)) = Fin.castAdd arity q := Fin.ext rfl
    change Expr.var (r_pub ⟨q.val, _⟩) = psVar q
    rw [h1']; dsimp only [r_pub]; rw [ren_liftN_castAdd_rb]; rfl
  have hfdsEq : (fun f => ((fdsPub f){rLs}).subst (fun v => .var (r_pub v))) = fdsVar := by
    funext f
    let idx := (dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩
    have hidxLt : idx.val < arity := idx.isLt
    have h1' : (⟨ι.nparams + idx.val, Nat.add_lt_add_left hidxLt ι.nparams⟩ : Fin (ι.nparams + arity)) = Fin.natAdd ι.nparams idx := Fin.ext rfl
    change Expr.var (r_pub ⟨ι.nparams + idx.val, _⟩) = fdsVar f
    rw [h1']; dsimp only [r_pub]; rw [ren_liftN_natAdd_rb]; rfl
  have hrecFdsEq : (fun r => ((recFdsPub r){rLs}).subst (fun v => .var (r_pub v))) = recFdsVar := by
    funext r
    let idx := (dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩
    have hidxLt : idx.val < arity := idx.isLt
    have h1' : (⟨ι.nparams + idx.val, Nat.add_lt_add_left hidxLt ι.nparams⟩ : Fin (ι.nparams + arity)) = Fin.natAdd ι.nparams idx := Fin.ext rfl
    change Expr.var (r_pub ⟨ι.nparams + idx.val, _⟩) = recFdsVar r
    rw [h1']; dsimp only [r_pub]; rw [ren_liftN_natAdd_rb]; rfl
  have hlsEq : (fun q => (Level.param q){rLs}) = rLs := funext fun _ => rfl
  obtain ⟨hStageCE, hStageIdx⟩ := blockOf_stage_recField_inv P b syn bev hlay sSort c k
  -- Transport `hEq_args_small` along `r_g` into `Γ ++ Δ_f`:
  have hEq_g : CtxEquiv E₁ Γ_g
      ((E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs}) := by
    have h1 := ctxEquiv_teleTake hEq_f_small g.val g.isLt.le
    have h2 : teleTake ((extMapCtx P b syn bev ev.Φ){rLs}) g.val g.isLt.le =
        (extMapCtx P b syn bev (teleTake ev.Φ g.val g.isLt.le)){rLs} := by
      have hcast : ∀ {a₀ m : Nat} (D : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length a₀ (a₀ + m))
          (k' : Nat) (hk' : k' ≤ m), teleTake (D{rLs}) k' hk' = (teleTake D k' hk'){rLs} := by
        intro a₀ m D k'; induction k' with
        | zero => intro _; rw [teleTake_zero, teleTake_zero]; rfl
        | succ k' ihk =>
          intro hk'
          rw [teleTake_succ (D{rLs}) ⟨k', hk'⟩, teleTake_succ D ⟨k', hk'⟩]
          change (teleTake (D{rLs}) k' _).snoc (teleAt (D{rLs}) ⟨k', hk'⟩) =
            (teleTake D k' _){rLs}.snoc (teleAt D ⟨k', hk'⟩){rLs}
          rw [ihk (Nat.le_of_succ_le hk'), teleTake_entry, teleTake_entry, Ctx.entry_instL]
      rw [hcast, ← extMapCtx_teleTake_rb]
    rwa [h2] at h1
  have hEq_args_sameBase : CtxEquiv E₁ (Γ_g ++ Δ_args_small)
      (Γ_g ++ (extMapCtx P b syn bev (ev.recTele k_ev)){rLs}) :=
    ctxEquiv_trans hEq_args_small (ctxEquiv_append_same_right (ctxEquiv_symm hEq_g) hExtG_wf)
  have hSmallArgsCastWF : E₁[Γ_g ++ Δ_args_cast] ⊢ ok := by
    have hgo3 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (bev.fe.np + g.val) m₁),
        (E₁[Γ_g ++ D] ⊢ ok) → (E₁[Γ_g ++ D.castEnd hm] ⊢ ok) := by intro _ _ hm _ h; subst hm; exact h
    exact hgo3 _ Δ_args_small hSmallArgsWF
  have hEq_args_cast : CtxEquiv E₁ (Γ_g ++ Δ_args_cast)
      (Γ_g ++ ((extMapCtx P b syn bev (ev.recTele k_ev)){rLs}).castEnd (congrArg (bev.fe.np + g.val + ·) hrecArityEq)) := by
    have hgo4 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (D₁ D₂ : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (bev.fe.np + g.val) m₁),
        CtxEquiv E₁ (Γ_g ++ D₁) (Γ_g ++ D₂) →
        CtxEquiv E₁ (Γ_g ++ D₁.castEnd hm) (Γ_g ++ D₂.castEnd hm) := by
      intro _ _ hm _ _ h; subst hm; exact h
    exact hgo4 _ _ _ hEq_args_sameBase
  have hΓΔargsWF : E₁[Γ ++ Δ_f ++ Δ_args] ⊢ ok := by
    have h1 := ctxWF_substN_rb hΓfWF hSubRg hSmallArgsCastWF
    rwa [ctx_substN_var_eq_renameN] at h1
  have hCE_toStage : CtxEquiv E₁ (Γ ++ Δ_f ++ Δ_args) (Γ ++ Δ_f ++ Ctx.renameN r_pub (stageRecTele{rLs})) := by
    have h1 := ctxEquiv_substN hΓfWF hSubRg hEq_args_cast (by rwa [ctx_substN_var_eq_renameN])
    rw [ctx_substN_var_eq_renameN, ctx_substN_var_eq_renameN] at h1
    have hstageEq : Ctx.renameN r_g (((extMapCtx P b syn bev (ev.recTele k_ev)){rLs}).castEnd (congrArg (bev.fe.np + g.val + ·) hrecArityEq)) =
        Ctx.renameN r_pub (stageRecTele{rLs}) := by
      have hgo5 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
          (D : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (bev.fe.np + g.val) (bev.fe.np + g.val + m₁)),
          Ctx.renameN r_g ((D{rLs}).castEnd (congrArg (bev.fe.np + g.val + ·) hm)) =
            Ctx.renameN r_pub (((Ctx.renameN wkG D).castEnd (congrArg (ι.nparams + arity + ·) hm)){rLs}) := by
        intro _ _ hm D; subst hm
        change Ctx.renameN r_g (D{rLs}) = Ctx.renameN r_pub ((Ctx.renameN wkG D){rLs})
        rw [ctx_renameN_instL_rb, ctx_renameN_renameN_rb]
      exact hgo5 hrecArityEq (extMapCtx P b syn bev (ev.recTele k_ev))
    rwa [hstageEq] at h1
  -- Transport `hStageCE` along `rLs` and `r_pub` into `Γ ++ Δ_f`, then swap prefix to `Γ_tgtF`:
  have hStageCE_rLs : CtxEquiv E₁ (pubCtx{rLs} ++ stageRecTele{rLs})
      (pubCtx{rLs} ++ (allIhArgTele E₁ .here Level.param psPub sSort c fdsPub recFdsPub k){rLs}) := by
    have h1 := ctxEquiv_instL rLs hStageCE
    change CtxEquiv E₁ ((pubCtx ++ stageRecTele){rLs})
      ((pubCtx ++ allIhArgTele E₁ .here Level.param psPub sSort c fdsPub recFdsPub k){rLs}) at h1
    rwa [Ctx.instL_append rLs pubCtx, Ctx.instL_append rLs pubCtx] at h1
  have hΓstageWF : E₁[Γ ++ Δ_f ++ Ctx.renameN r_pub (stageRecTele{rLs})] ⊢ ok :=
    ctxEquiv_wf_right hCE_toStage hΓΔargsWF
  have hCE_stageToBlock : CtxEquiv E₁ (Γ ++ Δ_f ++ Ctx.renameN r_pub (stageRecTele{rLs}))
      (Γ ++ Δ_f ++ allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k) := by
    have h1 := ctxEquiv_substN hΓfWF hSubPub hStageCE_rLs (by rwa [ctx_substN_var_eq_renameN])
    rw [ctx_substN_var_eq_renameN, allIhArgTele_instL, allIhArgTele_subst] at h1
    rwa [hlsEq, hpsEq, hfdsEq, hrecFdsEq] at h1
  let Γ_tgtF := Γ_tgt ++ Ctx.substN (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) arity ((dec.srcFields sSort c){rLs})
  have hCE_final : CtxEquiv E₁ (Γ ++ Δ_f ++ Δ_args)
      (Γ_tgtF ++ allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k) := by
    have h1 := ctxEquiv_trans hCE_toStage hCE_stageToBlock
    exact ctxEquiv_trans h1 (ctxEquiv_append_same_right hEq_f (ctxEquiv_wf_right h1 hΓΔargsWF))
  refine ⟨Δ_args, htr_args, hCE_final, ?_⟩
  clear * - hgc hih_lt hlen hlay hE₁ hPlen hnf hrecArityEq hnidxEq hargsNames Δ_args_small hIdxSmall pubCtx
    wkG r_pub r_g hSubPub Γ_g hSubRg hFA_nd hmap_rg hfresh_args' hargsLenEq Δ_args_cast Δ_args stageRecTele
    hpsEq hfdsEq hrecFdsEq hlsEq hStageIdx hSmallArgsCastWF hΓΔargsWF hCE_toStage hΓstageWF htr_args

resume_proof restore_ih_tele_and_indices_parts := by
  -- Step 7: Rename each index reading & defeq along `r_g.liftN recArity`, then chain with `hStageIdx`:
  have hSubRgLift : E₁[Γ ++ Δ_f ++ Δ_args] ⊢ (fun v => .var (r_g.liftN recArity v)) ⊣ (Γ_g ++ Δ_args_cast) := by
    have h1 := substWF_liftN_rb hSubRg (by rwa [ctx_substN_var_eq_renameN])
    rwa [ctx_substN_var_eq_renameN, subst_liftN_var_eq_ren_liftN] at h1
  have hSubPubLift : E₁[Γ ++ Δ_f ++ Ctx.renameN r_pub (stageRecTele{rLs})] ⊢
      (fun v => .var (r_pub.liftN recArity v)) ⊣ (pubCtx{rLs} ++ stageRecTele{rLs}) := by
    have h1 := substWF_liftN_rb hSubPub (by rw [ctx_substN_var_eq_renameN]; exact hΓstageWF)
    rwa [ctx_substN_var_eq_renameN, subst_liftN_var_eq_ren_liftN] at h1
  have hmap_rg_lift : ∀ (id : Nat) (v : Var (bev.fe.np + g.val + recArity)),
      localMapT (syn.genP.map Prod.fst ++ (fields'.take g.val).map Prod.fst ++ args'.map Prod.fst)
        (bev.fe.np + g.val + recArity) id = some v →
      localMapT (pref_f ++ args'.map Prod.fst) (n_ctx + arity + recArity) id = some (r_g.liftN recArity v) := by
    intro id v hlm
    have hAnd : (args'.map Prod.fst).Nodup := by
      rw [hargsNames]; exact hFA_nd.of_append_right
    have hlenG : (syn.genP.map Prod.fst ++ (fields'.take g.val).map Prod.fst).length = bev.fe.np + g.val := by
      have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
      have ⟨hml, _⟩ := list_mapM_getElem hfields_rest
      have hgLt := g.isLt
      simp only [List.length_append, List.length_map, List.length_take, hPlen]
      dsimp only [ev] at hgLt ⊢; omega
    simp only [localMapT] at hlm ⊢
    cases hidx : (syn.genP.map Prod.fst ++ (fields'.take g.val).map Prod.fst ++ args'.map Prod.fst).idxOf? id with
    | none => rw [hidx] at hlm; simp at hlm
    | some pos =>
      rw [hidx] at hlm
      dsimp only at hlm
      split at hlm
      · rename_i hposLt
        cases hlm
        have ⟨hposLen, hgetPos, hfirst⟩ := List.idxOf?_eq_some_iff.mp hidx
        by_cases hlt : pos < bev.fe.np + g.val
        · have hidxBase : (syn.genP.map Prod.fst ++ (fields'.take g.val).map Prod.fst).idxOf? id = some pos := by
            rw [List.idxOf?_eq_some_iff]
            refine ⟨by omega, ?_, ?_⟩
            · rw [List.getElem_append_left (by omega)] at hgetPos; exact hgetPos
            · intro j' hj'
              have h1 := hfirst j' hj'
              rwa [List.getElem_append_left (by omega)] at h1
          have hbase := hmap_rg id ⟨pos, hlt⟩ (by simp only [localMapT, hidxBase, hlt, ↓reduceDIte])
          simp only [localMapT] at hbase
          cases hidxPF : pref_f.idxOf? id with
          | none => rw [hidxPF] at hbase; simp at hbase
          | some pos' =>
            rw [hidxPF] at hbase
            dsimp only at hbase
            split at hbase
            · rename_i hpos'Lt
              have hpos'Eq : (⟨pos', hpos'Lt⟩ : Fin (n_ctx + arity)) = r_g ⟨pos, hlt⟩ := Option.some.inj hbase
              have ⟨hpfLen, hpfGet, hpfFirst⟩ := List.idxOf?_eq_some_iff.mp hidxPF
              have hidxFull : (pref_f ++ args'.map Prod.fst).idxOf? id = some pos' := by
                rw [List.idxOf?_eq_some_iff]
                refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
                · rw [List.getElem_append_left (by omega)]; exact hpfGet
                · intro j' hj'
                  rw [List.getElem_append_left (by omega)]; exact hpfFirst j' hj'
              rw [hidxFull]
              simp only [show pos' < n_ctx + arity + recArity by omega, ↓reduceDIte]
              have h1 : (⟨pos, hposLt⟩ : Fin (bev.fe.np + g.val + recArity)) = Fin.castAdd recArity ⟨pos, hlt⟩ := Fin.ext rfl
              rw [h1, ren_liftN_castAdd_rb, ← hpos'Eq]; rfl
            · simp at hbase
        · have hargIdx : pos - (bev.fe.np + g.val) < args'.length := by
            simp only [List.length_append, List.length_map, hlenG] at hposLen; omega
          have hgetA : (args'.map Prod.fst)[pos - (bev.fe.np + g.val)]'(by simp; exact hargIdx) = id := by
            rw [List.getElem_append_right (by omega)] at hgetPos
            simp only [hlenG] at hgetPos; exact hgetPos
          have hidNotPF : id ∉ pref_f := by
            have hmem : id ∈ args'.map Prod.fst := hgetA ▸ List.getElem_mem (by simp; exact hargIdx)
            obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hmem
            rw [← hyEq]; exact hfresh_args' y hy
          have hidxA : (args'.map Prod.fst).idxOf? id = some (pos - (bev.fe.np + g.val)) := by
            rw [List.idxOf?_eq_some_iff]
            refine ⟨by simp; exact hargIdx, hgetA, ?_⟩
            intro j' hj' heq
            have hne := List.Nodup.getElem_inj_iff hAnd |>.mp (heq.trans hgetA.symm)
            omega
          have hidxFull : (pref_f ++ args'.map Prod.fst).idxOf? id =
              some (n_ctx + arity + (pos - (bev.fe.np + g.val))) := by
            rw [List.idxOf?_eq_some_iff]
            refine ⟨by simp [hlen_f, hargsLenEq]; omega, ?_, ?_⟩
            · rw [List.getElem_append_right (by omega)]
              simp only [hlen_f, Nat.add_sub_cancel_left]; exact hgetA
            · intro j' hj'
              by_cases hjlt : j' < n_ctx + arity
              · rw [List.getElem_append_left (by omega)]
                intro heq; exact hidNotPF (heq ▸ List.getElem_mem (by omega))
              · rw [List.getElem_append_right (by omega)]
                simp only [hlen_f]
                exact (List.idxOf?_eq_some_iff.mp hidxA).2.2 (j' - (n_ctx + arity)) (by omega)
          rw [hidxFull]
          have hlt2 : n_ctx + arity + (pos - (bev.fe.np + g.val)) < n_ctx + arity + recArity := by omega
          simp only [hlt2, ↓reduceDIte]
          have h1 : (⟨pos, hposLt⟩ : Fin (bev.fe.np + g.val + recArity)) =
              Fin.natAdd (bev.fe.np + g.val) ⟨pos - (bev.fe.np + g.val), by omega⟩ := Fin.ext (by simp; omega)
          rw [h1, ren_liftN_natAdd_rb]; rfl
      · simp at hlm
  clear * - hih_lt hlen hE₁ hPlen hnf hrecArityEq hnidxEq Δ_args_small hIdxSmall pubCtx wkG r_pub r_g Γ_g
    hargsLenEq Δ_args stageRecTele hpsEq hfdsEq hrecFdsEq hlsEq hStageIdx hSmallArgsCastWF hΓΔargsWF
    hCE_toStage hSubRgLift hSubPubLift hmap_rg_lift

resume_proof restore_ih_tele_and_indices_parts := by
  -- For each index `i`:
  let i_ev : Fin (bev.fe.nidx (ev.recTargetFin k_ev)) := i.cast hnidxEq
  obtain ⟨t_i, e_i_small, T_i_small, hcl_i, ht_i, hrd_i_small, hconv_i_small⟩ := hIdxSmall i_ev
  -- Cast `e_i_small` across `hrecArityEq` (definitional on both branches, explicit via helper):
  have hcastIdx : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
      (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (bev.fe.np + g.val) (bev.fe.np + g.val + m₁))
      (e₁ e₂ T : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (bev.fe.np + g.val + m₁)),
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_g ++ D))
        (localMapT (syn.genP.map Prod.fst ++ (fields'.take g.val).map Prod.fst ++ args'.map Prod.fst) (bev.fe.np + g.val + m₁))
        t_i e₁ →
      (E₁[Γ_g ++ D] ⊢ e₁ ≡ e₂ : T) →
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec
        (LocalContext.ofCtx (Γ_g ++ D.castEnd (congrArg (bev.fe.np + g.val + ·) hm)))
        (localMapT (syn.genP.map Prod.fst ++ (fields'.take g.val).map Prod.fst ++ args'.map Prod.fst) (bev.fe.np + g.val + m₂))
        t_i (e₁.rename (Fin.cast (congrArg (bev.fe.np + g.val + ·) hm))) ∧
      (E₁[Γ_g ++ D.castEnd (congrArg (bev.fe.np + g.val + ·) hm)] ⊢
        e₁.rename (Fin.cast (congrArg (bev.fe.np + g.val + ·) hm)) ≡
        e₂.rename (Fin.cast (congrArg (bev.fe.np + g.val + ·) hm)) :
        T.rename (Fin.cast (congrArg (bev.fe.np + g.val + ·) hm))) := by
    intro _ _ hm D e₁ e₂ T hrd hcv; subst hm
    change Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_g ++ D)) _ _ (e₁.rename Ren.id) ∧
      (E₁[Γ_g ++ D] ⊢ e₁.rename Ren.id ≡ e₂.rename Ren.id : T.rename Ren.id)
    rw [Expr.rename_id, Expr.rename_id, Expr.rename_id]
    exact ⟨hrd, hcv⟩
  obtain ⟨hrd_i_cast, hconv_i_cast⟩ :=
    hcastIdx hrecArityEq Δ_args_small e_i_small ((extMap P b syn bev (ev.recIndices k_ev i_ev)){rLs}) T_i_small
      hrd_i_small hconv_i_small
  have hrd_i_ren := reads_rename_ofCtx hE₁ (r_g.liftN recArity) (genTerm_toTerm?_closedAt_rb ht_i hcl_i)
    hSmallArgsCastWF hSubRgLift hmap_rg_lift hrd_i_cast hconv_i_cast.left
  have hconv_i_ren : E₁[Γ ++ Δ_f ++ Δ_args] ⊢
      (e_i_small.rename (Fin.cast (congrArg (bev.fe.np + g.val + ·) hrecArityEq))).rename (r_g.liftN recArity) ≡
      (((extMap P b syn bev (ev.recIndices k_ev i_ev)){rLs}).rename
        (Fin.cast (congrArg (bev.fe.np + g.val + ·) hrecArityEq))).rename (r_g.liftN recArity) :
      (T_i_small.rename (Fin.cast (congrArg (bev.fe.np + g.val + ·) hrecArityEq))).rename (r_g.liftN recArity) := by
    have h1 := hconv_i_cast.substitution hSubRgLift
    rwa [Expr.subst_vars, Expr.subst_vars, Expr.subst_vars] at h1
  -- Align the staged index with the right side of `hconv_i_ren`.
  have hLhsEq : ((((extMap P b syn bev (ev.recIndices k_ev i_ev)).rename
        ((Fin.cast (congrArg (ι.nparams + arity + ·) hrecArityEq)).comp (wkG.liftN (ev.recArity k_ev)))){rLs}).rename
        (r_pub.liftN recArity)) =
      (((extMap P b syn bev (ev.recIndices k_ev i_ev)){rLs}).rename
        (Fin.cast (congrArg (bev.fe.np + g.val + ·) hrecArityEq))).rename (r_g.liftN recArity) := by
    rw [Expr.instL_rename, Expr.rename_rename, Expr.rename_rename]
    congr 1
    have hgo6 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂),
        (r_pub.liftN m₂).comp ((Fin.cast (congrArg (ι.nparams + arity + ·) hm)).comp (wkG.liftN m₁)) =
        (r_g.liftN m₂).comp (Fin.cast (congrArg (bev.fe.np + g.val + ·) hm)) := by
      intro _ _ hm; subst hm
      exact (Ren.liftN_comp r_pub wkG _).symm
    exact hgo6 hrecArityEq
  clear * - hLhsEq hcl_i ht_i hrd_i_ren hconv_i_ren hStageIdx hSubPubLift hlsEq hpsEq hfdsEq hrecFdsEq
    hCE_toStage hE₁ hΓΔargsWF wkG

finish_proof restore_ih_tele_and_indices_parts := by
  -- Transport `hStageIdx i` along `rLs`, `r_pub.liftN recArity`, and `ctxEquiv_toLeft hCE_toStage`:
  obtain ⟨T_stage, hStageI⟩ := hStageIdx i
  have hStageI_rLs := hStageI.instLevel rLs
  change E₁[(pubCtx ++ stageRecTele){rLs}] ⊢ _ ≡ _ : _ at hStageI_rLs
  rw [Ctx.instL_append rLs pubCtx] at hStageI_rLs
  have hStageI_sub := hStageI_rLs.substitution hSubPubLift
  rw [allIhArgIndices_instL, ← subst_liftN_var_eq_ren_liftN, allIhArgIndices_subst,
    subst_liftN_var_eq_ren_liftN, Expr.subst_vars, Expr.subst_vars] at hStageI_sub
  have hStageI_sub' : E₁[Γ ++ Δ_f ++ Ctx.renameN r_pub (stageRecTele{rLs})] ⊢
      (((extMap P b syn bev (ev.recIndices k_ev i_ev)){rLs}).rename
        (Fin.cast (congrArg (bev.fe.np + g.val + ·) hrecArityEq))).rename (r_g.liftN recArity) ≡
      allIhArgIndices E₁ .here rLs psVar sSort c fdsVar recFdsVar k i :
      (T_stage{rLs}).rename (r_pub.liftN recArity) := by
    rw [hlsEq, hpsEq, hfdsEq, hrecFdsEq] at hStageI_sub
    rw [← hLhsEq]
    exact hStageI_sub
  have hStageI_onΓ := ctxEquiv_toLeft hCE_toStage hStageI_sub'
  have hTyEq : E₁[Γ ++ Δ_f ++ Δ_args] ⊢
      (T_i_small.rename (Fin.cast (congrArg (bev.fe.np + g.val + ·) hrecArityEq))).rename (r_g.liftN recArity) ≡
      (T_stage{rLs}).rename (r_pub.liftN recArity) typ :=
    Defeq.uniqTy hE₁ hΓΔargsWF hconv_i_ren.right hStageI_onΓ.left
  exact ⟨t_i, _, _, hcl_i, ht_i, hrd_i_ren, (TypeEq.conv hTyEq hconv_i_ren).trans hStageI_onΓ⟩

/-- Restore `ih.args` and `ih.indices` in any well-formed context `Γ ++ Δ_f` whose prefix
contains `syn.genP` and whose fields match `dec.srcFields sSort c`. Aligns directly with
`allIhArgTele` and `allIhArgIndices`. -/
theorem restore_ih_tele_and_indices (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    (fields' : List (OpenBinderH GenHead))
    (hfields_rest : gc.fields.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some fields')
    {n_ctx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx)
    (hnp_le : bev.fe.np ≤ n_ctx)
    (hprefP : ∃ rest, pref = syn.genP.map Prod.fst ++ rest)
    (hfresh : ∀ x ∈ gc.fields, x.1 ∉ pref)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    {Δ_f : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
      n_ctx (n_ctx + (blockSig P b syn bev).allCtorArity sSort c)}
    (hEq_f : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) (Γ ++ Δ_f)
      (Γ_tgt ++ Ctx.substN (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q))
        ((blockSig P b syn bev).allCtorArity sSort c)
        (((blockDecor P b syn bev).srcFields sSort c){recLs P b syn bev hlay})))
    (hΓfWF : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ ++ Δ_f] ⊢ ok)
    (hSubP : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay})
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c))
    (args' : List (OpenBinderH GenHead)) (indices' : List GenTerm)
    (hih_lt : k.val < gc.ihs.length)
    (hargs_rest : (gc.ihs[k.val]'hih_lt).args.mapM (fun p =>
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some args')
    (hidx_rest : (gc.ihs[k.val]'hih_lt).indices.mapM
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName) = some indices')
    (hfresh_args : ∀ x ∈ (gc.ihs[k.val]'hih_lt).args, x.1 ∉ pref) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let arity := ι.allCtorArity sSort c
    let recArity := ι.allCtorIhArity sSort c k
    let target := ι.allCtorIhTarget sSort c k
    let pref_f := pref ++ fields'.map Prod.fst
    let hlen_f : pref_f.length = n_ctx + arity := by
      have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay
        (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c) gc hgc
      have ⟨hml, _⟩ := list_mapM_getElem hfields_rest
      have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
      simp only [pref_f, List.length_append, List.length_map, hlen]
      dsimp only [arity, ι] at hnf ⊢; omega
    let psVar : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [ι, blockSig] at *; omega⟩
    let fdsVar : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) :=
      fun f => .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let recFdsVar : Fin (ι.allCtorNrecFields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) :=
      fun r => .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let ih := gc.ihs[k.val]'hih_lt
    ih.field.val = ((dec.ctorPerm sSort c).toLean (ι.allCtorIhFieldPos sSort c k)).val ∧
    toSortIdx b.types.length syn.registry.length ih.target = target ∧
    args'.map Prod.fst = ih.args.map Prod.fst ∧
    ∃ (hidxLen' : indices'.length = ι.allNindices target)
      (Δ_args : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) (n_ctx + arity + recArity)),
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref_f hlen_f (Γ ++ Δ_f) args' Δ_args ∧
      CtxEquiv E₁ (Γ ++ Δ_f ++ Δ_args)
        (Γ_tgt ++ Ctx.substN (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) arity ((dec.srcFields sSort c){rLs}) ++
          allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k) ∧
      ∀ i : Fin (ι.allNindices target),
        ∃ (t_i : Term) (e_i T_i : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity + recArity)),
          (indices'[i.val]'(by omega)).ClosedAt 0 ∧
          GenTerm.toTerm? (indices'[i.val]'(by omega)) = some t_i ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_args))
            (localMapT (pref_f ++ args'.map Prod.fst) (n_ctx + arity + recArity)) t_i e_i ∧
          (E₁[Γ ++ Δ_f ++ Δ_args] ⊢ e_i ≡
            allIhArgIndices E₁ .here rLs psVar sSort c fdsVar recFdsVar k i : T_i) :=
  restore_ih_tele_and_indices_parts P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest hlen hnp_le hprefP hfresh hEq_f hΓfWF hSubP k args' indices' hih_lt hargs_rest hidx_rest hfresh_args

end PrefixBuilders

end Model
