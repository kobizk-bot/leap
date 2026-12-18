/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Model.Inductive.RecBuild
meta import Model.ProofParts
import all Batteries.Data.Fin.Coding

/-!
# Recursor minor & prefix builders (`RecPrefix`)

Builds the remaining pieces needed to restore the full recursor prefix `pre = P ++ M ++ m`:
- Section 1: `apps_congr_of_typed`, `var_applyBound_eq_apps`, `publicCtorApp`,
  `restore_ctor_term`, and `restore_result_indices`.
- Section 2: `allIhType_subst_fieldPerm` and `restore_minor_term`.
- Section 3: `restore_m_tele` and `restore_prefix_tele`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (head_map_trans CtxEquivNoRec ctx_lam_wkClosed_apps_beta_R)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  FormerEv EntryEv ExitEv CtorEv PubCtorEv CtxEquiv RowFieldExchange posFields
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  teleTake teleAt closedTele sigsPrefix_eq)
open Leap.SessionTheory (ctxEquiv_get_eq ctxEquiv_toRight ctxEquiv_toLeft ctxEquiv_wf_right ctxEquiv_wf_left ctxEquiv_symm ctxEquiv_trans)

section MinorAndPrefixBuilders

/-! ### 1. `apps_congr_of_typed`, `restore_ctor_term`, and `restore_result_indices` -/

/-- Generic congruence for iterated application `f.apps xs ≡ f.apps ys : T`, assuming the RHS
is typed at `T` and each argument `xs i` is convertible to `ys i` at some type. -/
theorem apps_congr_of_typed {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    ∀ {k : Nat} {f : Expr ζ ℓ n} {xs ys : Fin k → Expr ζ ℓ n} {T : Expr ζ ℓ n},
      (E[Γ] ⊢ f.apps ys : T) →
      (∀ i : Fin k, ∃ T_i, E[Γ] ⊢ xs i ≡ ys i : T_i) →
      (E[Γ] ⊢ f.apps xs ≡ f.apps ys : T)
  | 0, f, xs, ys, T, hty, _ => by
    rw [Expr.apps_zero] at hty ⊢; exact hty
  | k + 1, f, xs, ys, T, hty, hargs => by
    rw [Expr.apps_last] at hty
    rw [Expr.apps_last, Expr.apps_last]
    obtain ⟨A, B, hf, hy, hTy⟩ := Defeq.app_inv hty
    have hfn := apps_congr_of_typed hE hΓ hf (fun i => hargs i.castSucc)
    obtain ⟨T_last, hlast⟩ := hargs (Fin.last k)
    have hATy : E[Γ] ⊢ T_last ≡ A typ := Defeq.uniqTy hE hΓ hlast.right hy
    have hx_eq : E[Γ] ⊢ xs (Fin.last k) ≡ ys (Fin.last k) : A := TypeEq.conv hATy hlast
    obtain ⟨_, hPiSort⟩ := hf.regular
    obtain ⟨⟨uA, hA⟩, ⟨uB, hB⟩⟩ := Defeq.forallE_inv hPiSort
    have hBconv : E[Γ] ⊢ B.inst (xs (Fin.last k)) ≡ B.inst (ys (Fin.last k)) : .sort uB :=
      Defeq.inst_congr hB hx_eq
    have happ := Defeq.appDF hA hB hfn hx_eq hBconv
    have hEqT : E[Γ] ⊢ B.inst (xs (Fin.last k)) ≡ T typ :=
      (TypeEqR.ofDefEq hBconv).trans hTy.symm
    exact TypeEq.conv hEqT happ

/-- `(.var v).applyBound k` is `(.var (v.castAdd k)).apps (fun i => .var (Fin.natAdd n i))`. -/
theorem var_applyBound_eq_apps {ζ : Sigs} {ℓ n : Nat} (v : Var n) :
    ∀ (k : Nat),
      ((Expr.var v : Expr ζ ℓ n).applyBound k) =
        (Expr.var (v.castAdd k)).apps (fun i : Fin k => Expr.var (Fin.natAdd n i))
  | 0 => by rw [Expr.applyBound, Expr.apps_zero]; rfl
  | k + 1 => by
    rw [Expr.applyBound, var_applyBound_eq_apps v k, Expr.apps_last]
    have hwk : (((Expr.var (v.castAdd k) : Expr ζ ℓ (n + k)).apps
        (fun i : Fin k => Expr.var (Fin.natAdd n i))).wk) =
        (Expr.var (v.castAdd (k + 1))).apps (fun i : Fin k => Expr.var (Fin.natAdd n i.castSucc)) := by
      have hwk_apps : ∀ {m : Nat} (g : Expr ζ ℓ (n + k)) (xs : Fin m → Expr ζ ℓ (n + k)),
          (g.apps xs).wk = g.wk.apps (fun i => (xs i).wk) := by
        intro m g xs; induction m with
        | zero => simp [Expr.apps_zero]
        | succ m ihm =>
          rw [Expr.apps_last, Expr.apps_last]
          change ((g.apps fun i => xs i.castSucc).wk).app (xs (Fin.last m)).wk = _
          rw [ihm (fun i => xs i.castSucc)]
      rw [hwk_apps]
      congr 1
      · exact congrArg Expr.var (Fin.ext (by simp [Ren.wkFrom, show v.val < n + k by omega]))
      · funext i; exact congrArg Expr.var (Fin.ext (by simp [Ren.wkFrom, show n + i.val < n + k by omega]))
    rw [hwk]
    rfl

/-- Canonical public constructor application term matching `publicCaseType`. -/
def publicCtorApp {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (fds : Fin (ι.allCtorNfields s c) → Expr ζ ℓ n)
    (recFds : Fin (ι.allCtorNrecFields s c) → Expr ζ ℓ n) : Expr ζ ℓ n :=
  match s, c, fds, recFds with
  | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps fds recFds
  | .inr a, c, fds, recFds =>
    let I := (E.get η).block
    let aux := I.auxSorts a
    let h := aux.ctorArity_eq c
    .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
      (I.auxLevels a ls) (I.auxParams η a ls ps)
      (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))

open scoped Model.ProofParts

start_proof restore_ctor_term_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    {n_ctx n_base : Nat} {pref : List Nat} (hlen : pref.length = n_ctx) (hndPref : pref.Nodup)
    (hnp_le : bev.fe.np ≤ n_base)
    (hfields_le : n_base + (blockSig P b syn bev).allCtorArity sSort c ≤ n_ctx)
    (hprefP : ∀ q : Fin bev.fe.np, pref[q.val]'(by omega) =
      (syn.genP[q.val]'(by rw [bev.reads.2.2.2.2.2.2.1.1]; exact q.isLt)).1)
    (hprefF : ∀ f : Fin ((blockSig P b syn bev).allCtorArity sSort c), pref[n_base + f.val]'(by omega) =
      (gc.fields[f.val]'(by
        have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay
          (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c) gc hgc
        have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
        omega)).1)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubPub : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity sSort c) =>
        if hv : v.val < (blockSig P b syn bev).nparams then
          .var ⟨v.val, by have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩
        else
          .var ⟨n_base + (v.val - (blockSig P b syn bev).nparams), by
            have _hlt := v.isLt; have _hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩) ⊣
      (((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay} ++
        ((blockDecor P b syn bev).srcFields sSort c){recLs P b syn bev hlay})) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let M := restoreMaps b syn ctorNames
    let arity := ι.allCtorArity sSort c
    let blockLs := syn.universes.map ULevel.param
    let cv := OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
    let psVar : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [ι, blockSig] at *; omega⟩
    let fdsVar : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun f => .var ⟨n_base + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let recFdsVar : Fin (ι.allCtorNrecFields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun r => .var ⟨n_base + ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    ∃ (g_cv : GenTerm) (t_cv : Term)
      (e_cv T_cv : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx),
      restoreExprT syn.genP M.template M.recName cv = some g_cv ∧
      g_cv.ClosedAt 0 ∧
      GenTerm.toTerm? g_cv = some t_cv ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx) t_cv e_cv ∧
      (E₁[Γ_tgt] ⊢ e_cv ≡ publicCtorApp E₁ .here rLs psVar sSort c fdsVar recFdsVar : T_cv) := by
  intro I E₁ ρ₁ dec ι rLs hnd_rec M arity blockLs cv psVar fdsVar recFdsVar
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hPlen : syn.genP.length = bev.fe.np := bev.reads.2.2.2.2.2.2.1.1
  let j := fromSortIdx b.types.length syn.registry.length sSort
  let c_exp := toExpCtorIdx P b syn bev sSort c
  have ⟨⟨hfl0, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
  have hnf : arity = (bev.ctor j c_exp).nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
  have hFlen : gc.fields.length = arity := hfl0.trans hnf.symm
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hgenSorts, _, _, _, _, _⟩ := hgen
  have hctorNm : some gc.name = ctorHead b syn j.val c_exp.val :=
    ((hgenSorts j).2.2.2.2 c_exp gc hgc).1
  have hcvCl : cv.ClosedAt 0 := by
    have hgo : ∀ (hd : GenTerm) (xs : List GenTerm), hd.ClosedAt 0 → (∀ x ∈ xs, x.ClosedAt 0) →
        (hd.apps xs).ClosedAt 0 := by
      intro hd xs; induction xs generalizing hd with
      | nil => intro h _; exact h
      | cons x xs ih =>
        intro hhd hxs
        exact ih (.app hd x) ⟨hhd, hxs x List.mem_cons_self⟩ (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
    refine hgo _ _ trivial (fun x hx => ?_)
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; trivial
  have hpsRd : ∀ q : Fin bev.fe.np,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
        (.free (syn.genP[q.val]'(by omega)).1) (psVar q) := by
    intro q
    have hlm := localMapT_getElem_nodup hndPref hlen ⟨q.val, by have := q.isLt; omega⟩
    rw [hprefP q] at hlm
    simpa [localTele_ofCtx_letSubst, Expr.subst_id, psVar] using
      Reads.free (E := E₁) (R := .all) (ρ := ρ₁) (ps := syn.recUniverses) (hnd := hnd_rec)
        (Ξ := LocalContext.ofCtx Γ) (φ := localMapT pref n_ctx) hlm
  let pubFieldsVar : Fin arity → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
    fun f => .var ⟨n_base + f.val, by have hf := f.isLt; dsimp only [arity, ι] at hf ⊢; omega⟩
  have hfRd : ∀ f : Fin arity,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
        (.free (gc.fields[f.val]'(by omega)).1) (pubFieldsVar f) := by
    intro f
    have hf := f.isLt
    have hlm := localMapT_getElem_nodup hndPref hlen ⟨n_base + f.val, by dsimp only [arity, ι] at hf ⊢; omega⟩
    rw [hprefF f] at hlm
    simpa [localTele_ofCtx_letSubst, Expr.subst_id, pubFieldsVar] using
      Reads.free (E := E₁) (R := .all) (ρ := ρ₁) (ps := syn.recUniverses) (hnd := hnd_rec)
        (Ξ := LocalContext.ofCtx Γ) (φ := localMapT pref n_ctx) hlm
  have hSubPubEq : (fun v : Var (ι.nparams + arity) =>
        if hv : v.val < ι.nparams then
          (.var ⟨v.val, by have hnp : ι.nparams = bev.fe.np := rfl; omega⟩ : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx)
        else
          .var ⟨n_base + (v.val - ι.nparams), by have hlt := v.isLt; have hnp : ι.nparams = bev.fe.np := rfl; dsimp only [arity, ι] at hlt ⊢; omega⟩) =
      Fin.append psVar pubFieldsVar := by
    funext v; cases v using Fin.addCases with
    | left q => simp [Fin.append_left, psVar, q.isLt]
    | right f =>
      have hnot : ¬(ι.nparams + f.val < ι.nparams) := by omega
      simp [Fin.append_right, pubFieldsVar, hnot]
  have hSubPub' : E₁[Γ_tgt] ⊢ Fin.append psVar pubFieldsVar ⊣
      ((E₁.get .here).block.params{rLs} ++ (dec.srcFields sSort c){rLs}) := by
    rwa [hSubPubEq] at hSubPub
  cases sSort
  all_goals clear * - hctorRows hctorNm hcvCl hPlen hFlen hpsRd hfRd hE₁ hB hSubPub' hEq hΓ

resume_proof restore_ctor_term_parts := by
  rename_i s
  have hcLt : c.val < (b.types[s.val]'s.isLt).ctors.length := c.isLt
  have hgcNm : gc.name = .name ((b.types[s]).ctors[c.val]'hcLt).sig.name := by
    have h1 := hctorNm
    simp only [ctorHead, j, fromSortIdx, Fin.val_castAdd, s.isLt, ↓reduceDIte, c_exp, toExpCtorIdx,
      Fin.val_cast] at h1
    rw [List.getElem?_eq_getElem hcLt] at h1
    simpa using h1
  have hnoPriv : genTermNoPriv cv := by
    dsimp only [cv]; rw [hgcNm, genTermNoPriv_apps_iff]
    refine ⟨trivial, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h1 | h1 <;>
    · simp only [OpenTermH.vars, List.mem_map] at h1
      obtain ⟨_, _, rfl⟩ := h1; trivial
  have hrestEq : restoreExprT syn.genP M.template M.recName cv = some cv :=
    restoreExprT_eq_of_noPriv syn.genP M.template M.recName (fun _ => ⟨rfl, rfl⟩) hnoPriv
  have hhdTerm : GenTerm.toTerm? (.const gc.name blockLs) =
      some (.const ((b.types[s]).ctors[c.val]'hcLt).sig.name blockLs) := by rw [hgcNm]; rfl
  have hargsTerm : (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields).mapM GenTerm.toTerm? =
      some ((syn.genP.map fun p => Term.free p.1) ++ (gc.fields.map fun p => Term.free p.1)) := by
    rw [list_mapM_append_iff]
    exact ⟨_, _, genTerm_toTerm?_mapM_free_vars syn.genP, genTerm_toTerm?_mapM_free_vars gc.fields, rfl⟩
  have htoT : GenTerm.toTerm? cv =
      some (((syn.genP.map fun p => Term.free p.1) ++ (gc.fields.map fun p => Term.free p.1)).foldl
        Term.app (.const ((b.types[s]).ctors[c.val]'hcLt).sig.name blockLs)) :=
    genTerm_toTerm?_apps hhdTerm hargsTerm
  clear * - s hcLt hrestEq hcvCl htoT hE₁ hSubPub' hPlen hFlen hpsRd hfRd

resume_proof restore_ctor_term_parts := by
  let H := ctorHeadSpec E₁ .here s c rLs (dec.ctorPerm (.inl s) c) ((dec.srcFields (.inl s) c){rLs})
  have hco : ρ₁.coord ((b.types[s]).ctors[c.val]'hcLt).sig.name = some (.ctor .here s c) :=
    blockRoles_coord_ctor P b syn bev hlay s c
  have hdec1 : ρ₁.indDecor .here = some dec := blockRoles_indDecor_here P b syn bev
  have hhd : ρ₁.head ((b.types[s]).ctors[c.val]'hcLt).sig.name (List.ofFn rLs) = some H.term := by
    simp only [Roles.head, Bind.bind, Option.bind, hco, Roles.denote, hdec1, listToFinFun,
      List.length_ofFn, ↓reduceDIte, pure, Option.some.injEq]
    dsimp only [H]
    have hls : (fun i : Fin (blockSig P b syn bev).nlevels => (List.ofFn rLs)[i.val]'(by simp)) = rLs := by
      funext i; simp
    rw [hls]
  have hhdRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
      (.const ((b.types[s]).ctors[c.val]'hcLt).sig.name blockLs) H.term.wkClosed :=
    .const (blockLevels_denotes P b syn bev hlay) hhd
  clear * - s hcLt H hhdRd hrestEq hcvCl htoT hE₁ hSubPub' hPlen hFlen hpsRd hfRd

resume_proof restore_ctor_term_parts := by
  have hargsRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
      (((syn.genP.map fun p => Term.free p.1) ++ (gc.fields.map fun p => Term.free p.1)).foldl
        Term.app (.const ((b.types[s]).ctors[c.val]'hcLt).sig.name blockLs))
      (H.term.wkClosed.apps (Fin.append psVar pubFieldsVar)) := by
    rw [List.foldl_append, Expr.apps_append]
    have h1 := reads_apps_fin (ts := syn.genP.map fun p => Term.free p.1) (es := psVar)
      (by rw [List.length_map]; exact hPlen) hhdRd (fun q => by
      rw [List.getElem_map]; exact hpsRd q)
    exact reads_apps_fin (ts := gc.fields.map fun p => Term.free p.1) (es := pubFieldsVar)
      (by rw [List.length_map]; exact hFlen) h1 (fun f => by
      rw [List.getElem_map]; exact hfRd f)
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay (.inl s) c
  have ⟨hHtele, hHbody⟩ := ctorHeadSpec_wf_of_rfe hE₁ .here dec s c rLs hrfe
  have hsat := headSpec_saturate_beta H (Fin.append psVar pubFieldsVar) hHtele hHbody hSubPub'
  have hbodyEq : H.body.subst (Fin.append psVar pubFieldsVar) =
      publicCtorApp E₁ .here rLs psVar (.inl s) c fdsVar recFdsVar := by
    dsimp only [H, ctorHeadSpec, publicCtorApp]
    rw [Expr.subst_ctor]
    congr 1
    · funext q
      rw [Expr.subst_var]
      have hq : (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ : Fin (ι.nparams + arity)) = Fin.castAdd arity q := Fin.ext rfl
      change Fin.append psVar pubFieldsVar _ = psVar q
      rw [hq, Fin.append_left]
    · funext f
      rw [Expr.subst_var]
      let idx := (dec.ctorPerm (.inl s) c).toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩
      have hidxLt : idx.val < arity := idx.isLt
      have hf' : (⟨ι.nparams + idx.val, Nat.add_lt_add_left hidxLt ι.nparams⟩ : Fin (ι.nparams + arity)) = Fin.natAdd ι.nparams idx := Fin.ext rfl
      change Fin.append psVar pubFieldsVar ⟨ι.nparams + idx.val, _⟩ = fdsVar f
      rw [hf', Fin.append_right]
    · funext r
      rw [Expr.subst_var]
      let idx := (dec.ctorPerm (.inl s) c).toLean ⟨ι.allCtorNfields (.inl s) c + r.val, Nat.add_lt_add_left r.isLt _⟩
      have hidxLt : idx.val < arity := idx.isLt
      have hr' : (⟨ι.nparams + idx.val, Nat.add_lt_add_left hidxLt ι.nparams⟩ : Fin (ι.nparams + arity)) = Fin.natAdd ι.nparams idx := Fin.ext rfl
      change Fin.append psVar pubFieldsVar ⟨ι.nparams + idx.val, _⟩ = recFdsVar r
      rw [hr', Fin.append_right]
  exact ⟨cv, _, _, _, hrestEq, hcvCl, htoT, hargsRd, hbodyEq ▸ hsat⟩

resume_proof restore_ctor_term_parts := by
  rename_i a
  let e := bev.entry a
  let dec_aux := (bev.entryDecor a).map (Env.Prefix.step (entry := .inductive I) .refl)
  let us' : Fin e.J.nlevels → Level syn.recUniverses.length := fun k => (e.us k){rLs}
  let H := ctorHeadSpec E₁ (.there e.η) e.sort c us'
    (dec_aux.ctorPerm (.inl e.sort) c) ((dec_aux.srcFields (.inl e.sort) c){us'})
  have hgcNm : gc.name = .privCtor a.val c.val := by
    have h1 := hctorNm
    have hnot : ¬(b.types.length + a.val < b.types.length) := by omega
    simp only [ctorHead, j, fromSortIdx, Fin.val_natAdd, hnot, ↓reduceDIte,
      Nat.add_sub_cancel_left, a.isLt, ↓reduceIte, c_exp, toExpCtorIdx, Fin.val_cast,
      Option.some.injEq] at h1
    exact h1
  have hPsub_Γ : E₁[(LocalContext.ofCtx Γ).toCtx] ⊢
      (fun q => (psVar q).subst (LocalContext.ofCtx Γ).letSubst) ⊣ (E₁.get .here).block.params{rLs} := by
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst]
    intro q
    have h1 := hSubPub' (Fin.castAdd arity q)
    rw [Fin.append_left] at h1
    have hget : ((E₁.get .here).block.params{rLs} ++ (dec.srcFields (.inr a) c){rLs}).get (Fin.castAdd arity q) =
        (((E₁.get .here).block.params{rLs}).get q).rename (Fin.castAdd arity) := by
      have hL := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs} ++ (dec.srcFields (.inr a) c){rLs})
        (Fin.castAdd arity q) q.val (by have := q.isLt; omega) rfl
      have hR := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs}) q q.val q.isLt rfl
      rw [hL, hR, Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt, Expr.rename_rename]; congr 1
    rw [hget, Expr.rename_subst] at h1
    have hpre : Subst.precomp (Fin.append psVar pubFieldsVar) (Fin.castAdd arity) = psVar := by
      funext u; simp [Subst.precomp, Fin.append_left]
    rw [hpre] at h1
    simpa only [Expr.subst_id] using ctxEquiv_toLeft hEq h1
  obtain ⟨hcLen, _, hauxRd⟩ := auxTemplate_reads_ctor P b syn bev hlay ctorNames hctorRows a c
  have hpsRd_aux : ∀ q : Fin bev.fe.np,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
        ((syn.genP.map fun p => Term.free p.1)[q.val]'(by simp [hPlen])) (psVar q) := fun q => by
    simpa using hpsRd q
  obtain ⟨g_hd, t_hd, hinst, ht_hd, hrd_hd⟩ := hauxRd
    (Ξ := LocalContext.ofCtx Γ) (φ := localMapT pref n_ctx)
    (vs := OpenTermH.vars syn.genP) (ts := syn.genP.map fun p => Term.free p.1)
    (by simp [OpenTermH.vars, hPlen]) (genTerm_toTerm?_free_vars syn.genP)
    (by rwa [localTele_ofCtx_toCtx]) hpsRd_aux hPsub_Γ
  have hsp : cv.spine = (.const (.privCtor a.val c.val) blockLs,
      OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields) := by
    dsimp only [cv]; rw [hgcNm]
    exact openTerm_spine_apps_rb (.const (GenHead.privCtor a.val c.val) blockLs) rfl
      (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
  have hrestEq : restoreExprT syn.genP M.template M.recName cv =
      some (g_hd.apps (OpenTermH.vars gc.fields)) := by
    rw [restoreExprT_const_spine syn.genP M.template M.recName hsp]
    have hmapM : (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields).mapM
        (restoreExprT syn.genP M.template M.recName) =
        some (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields) := by
      rw [list_mapM_append_iff]
      exact ⟨_, _, restoreExprT_free_vars .., restoreExprT_free_vars .., rfl⟩
    have hrecN : M.recName (.privCtor a.val c.val) = none := rfl
    have htplA : M.template (.privCtor a.val c.val) =
        some (auxTemplate syn.genP (syn.registry[a]).key ((ctorNames a)[c.val]'hcLen)) := by
      simp [M, restoreMaps, a.isLt, List.getElem?_eq_getElem hcLen]
    rw [hrecN, htplA]
    simp only [OpenTermH.vars, List.length_append, List.length_map, Nat.le_add_right, ↓reduceIte]
    change Option.bind ((OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields).mapM
      (restoreExprT syn.genP M.template M.recName)) _ = _
    rw [hmapM, Option.bind_some]
    have htake : (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields).take syn.genP.length =
        OpenTermH.vars syn.genP := by simp [OpenTermH.vars]
    have hdrop : (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields).drop syn.genP.length =
        OpenTermH.vars gc.fields := by simp [OpenTermH.vars]
    rw [htake, hdrop, hinst]; rfl
  have hcl_res : (g_hd.apps (OpenTermH.vars gc.fields)).ClosedAt 0 :=
    restoreExprT_closedAt syn.genP M.template M.recName
      (restoreMaps_template_props P b syn bev ctorNames)
      cv.treeSize (Nat.le_refl _) hrestEq hcvCl
  have htoT : GenTerm.toTerm? (g_hd.apps (OpenTermH.vars gc.fields)) =
      some ((gc.fields.map fun p => Term.free p.1).foldl Term.app t_hd) :=
    genTerm_toTerm?_apps ht_hd (genTerm_toTerm?_mapM_free_vars gc.fields)
  let auxPs : Fin e.J.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
    fun q => ((auxParams P b syn bev a q){rLs}).subst psVar
  have hrd_all : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx)
      ((gc.fields.map fun p => Term.free p.1).foldl Term.app t_hd)
      (H.term.wkClosed.apps (Fin.append auxPs pubFieldsVar)) := by
    rw [Expr.apps_append]
    exact reads_apps_fin (by simp [hFlen]) hrd_hd (fun f => by simpa using hfRd f)
  -- Container `RowFieldExchange` and `ctorHeadSpec_wf_of_rfe`:
  obtain ⟨rC, hrCmem, hrCnm, _, _, _, _, _, _, _, _, hrCkind⟩ := hctorRows a
  obtain ⟨_, _, _, _, hrco, _, _, _, _, _, hrf, _, _, _⟩ := P.denotes.reads rC hrCmem
  obtain ⟨ιC, ηC, sC, decC, hrcEq, hdecC, _, _, _, _, _, hrfeC, _, _⟩ :=
    hrf _ _ _ _ _ _ _ _ _ hrCkind
  have hcoE := (bev.reads.2.2.2.2.2.1 a).1
  rw [← hrCnm, hrco, hrcEq] at hcoE
  cases hcoE
  have hdecEq : decC = bev.entryDecor a := by
    have h1 := bev.entryDecor_eq a; rw [hdecC] at h1; exact Option.some.inj h1
  subst hdecEq
  have hrfe1 : RowFieldExchange E₁ (.there e.η) dec_aux (.inl e.sort) c :=
    Leap.SessionTheory.rowFieldExchange_map (Env.Prefix.step (entry := .inductive I) .refl) (hrfeC c)
  have ⟨hHtele, hHbody⟩ := ctorHeadSpec_wf_of_rfe hE₁ (.there e.η) dec_aux e.sort c us' hrfe1
  clear * - a e dec_aux us' H auxPs g_hd t_hd hE₁ hB hSubPub' hrestEq hcl_res htoT hrd_all hHtele hHbody

finish_proof restore_ctor_term_parts := by
  -- Build `SubstWF` for `Fin.append auxPs pubFieldsVar` into `H.tele`:
  have hauxPsEq : (E₁.get .here).block.auxParams .here a rLs psVar = auxPs :=
    funext fun q => Layered.Check.auxParams_here_var P.E I a rLs psVar q
  have hpsTy : ∀ q : Fin ι.nparams, E₁[Γ_tgt] ⊢ psVar q : (E₁.get .here).block.paramType rLs psVar q := by
    intro q
    have h1 := hSubPub' (Fin.castAdd arity q)
    rw [Fin.append_left] at h1
    have hget : ((E₁.get .here).block.params{rLs} ++ (dec.srcFields (.inr a) c){rLs}).get (Fin.castAdd arity q) =
        (((E₁.get .here).block.params{rLs}).get q).rename (Fin.castAdd arity) := by
      have hL := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs} ++ (dec.srcFields (.inr a) c){rLs})
        (Fin.castAdd arity q) q.val (Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)) rfl
      have hR := Ctx.get_eq_entry_rename ((E₁.get .here).block.params{rLs}) q q.val q.isLt rfl
      rw [hL, hR, Ctx.entry_append_left _ _ (Nat.zero_le _) q.isLt, Expr.rename_rename]; congr 1
    rw [hget, Expr.rename_subst] at h1
    have hpre : Subst.precomp (Fin.append psVar pubFieldsVar) (Fin.castAdd arity) = psVar := by
      funext u; simp [Subst.precomp, Fin.append_left]
    rw [hpre] at h1
    unfold Inductive.paramType
    rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, ← Ctx.entry_instL, Expr.rename_subst] at h1
    convert h1 using 2
    rfl
  have hauxSub : E₁[Γ_tgt] ⊢ auxPs ⊣ (E₁.get (.there e.η)).block.params{us'} := by
    apply params_substWF; intro q
    have h := hB.auxParams_typed a q hpsTy
    have hauxL : (E₁.get .here).block.auxLevels a rLs = us' := rfl
    rwa [hauxPsEq, hauxL] at h
  have hargSub : E₁[Γ_tgt] ⊢ Fin.append auxPs pubFieldsVar ⊣ H.tele := by
    intro v; cases v using Fin.addCases with
    | left q =>
      simp only [Fin.append_left]
      have hv := hauxSub q
      have hget : H.tele.get (Fin.castAdd arity q) =
          (((E₁.get (.there e.η)).block.params{us'}).get q).rename (Fin.castAdd arity) := by
        dsimp only [H, ctorHeadSpec]
        have hL := Ctx.get_eq_entry_rename ((E₁.get (.there e.η)).block.params{us'} ++ (dec_aux.srcFields (.inl e.sort) c){us'})
          (Fin.castAdd arity q) q.val (Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)) rfl
        have hR := Ctx.get_eq_entry_rename ((E₁.get (.there e.η)).block.params{us'}) q q.val q.isLt rfl
        rw [hL, hR, Ctx.entry_append_left ((E₁.get (.there e.η)).block.params{us'})
          ((dec_aux.srcFields (.inl e.sort) c){us'}) (Nat.zero_le _) q.isLt, Expr.rename_rename]
        congr 1
      change E₁[Γ_tgt] ⊢ auxPs q : (H.tele.get (Fin.castAdd arity q)).subst (Fin.append auxPs pubFieldsVar)
      rw [hget, Expr.rename_subst]
      convert hv using 2
      funext u; simp [Subst.precomp, Fin.append_left]
    | right f =>
      simp only [Fin.append_right]
      have hf := hSubPub' (Fin.natAdd ι.nparams f)
      rw [Fin.append_right] at hf
      have hsrcEq : (dec.srcFields (.inr a) c){rLs} =
          Ctx.substN (fun q => (auxParams P b syn bev a q){rLs}) arity ((dec_aux.srcFields (.inl e.sort) c){us'}) := by
        change (Ctx.substN (auxParams P b syn bev a) arity ((dec_aux.srcFields (.inl e.sort) c){e.us})){rLs} = _
        rw [Ctx.instL_substN, Ctx.instL_instL]; rfl
      have hget1 : ((E₁.get .here).block.params{rLs} ++ (dec.srcFields (.inr a) c){rLs}).get (Fin.natAdd ι.nparams f) =
          ((Ctx.entry ((dec_aux.srcFields (.inl e.sort) c){us'}) (p := e.J.nparams + f.val)
            (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _)).subst
            (Subst.liftN (fun q => (auxParams P b syn bev a q){rLs}) f.val)).rename
            (Fin.castLE (Nat.add_le_add_left f.isLt.le ι.nparams)) := by
        rw [Ctx.get_eq_entry_rename _ (Fin.natAdd ι.nparams f) (ι.nparams + f.val) (Nat.add_lt_add_left f.isLt _) rfl,
          Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _),
          hsrcEq]
        exact congrArg (Expr.rename _) (Ctx.entry_substN (σ := fun q => (auxParams P b syn bev a q){rLs})
          (k := arity) (Γ := (dec_aux.srcFields (.inl e.sort) c){us'})
          (hb := Nat.le_add_right _ _) (hp := Nat.add_lt_add_left f.isLt _)
          (hb' := Nat.le_add_right _ _) (hp' := Nat.add_lt_add_left f.isLt _))
      have hget2 : H.tele.get (Fin.natAdd e.J.nparams f) =
          (Ctx.entry ((dec_aux.srcFields (.inl e.sort) c){us'}) (p := e.J.nparams + f.val)
            (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _)).rename
            (Fin.castLE (Nat.add_le_add_left f.isLt.le e.J.nparams)) := by
        dsimp only [H, ctorHeadSpec]
        rw [Ctx.get_eq_entry_rename _ (Fin.natAdd e.J.nparams f) (e.J.nparams + f.val) (Nat.add_lt_add_left f.isLt _) rfl,
          Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (Nat.add_lt_add_left f.isLt _)]
      rw [hget1, Expr.rename_subst, Expr.subst_subst] at hf
      change E₁[Γ_tgt] ⊢ pubFieldsVar f : (H.tele.get (Fin.natAdd e.J.nparams f)).subst (Fin.append auxPs pubFieldsVar)
      rw [hget2, Expr.rename_subst]
      convert hf using 2
      funext w; cases w using Fin.addCases with
      | left q =>
        simp only [Subst.comp, Subst.precomp, Subst.liftN_castAdd, Expr.wkN_eq_rename,
          Expr.rename_subst]
        have hpre2 : Subst.precomp (Subst.precomp (Fin.append psVar pubFieldsVar)
            (Fin.castLE (Nat.add_le_add_left f.isLt.le ι.nparams))) (Ren.wkN f.val) = psVar := by
          funext u
          simp only [Subst.precomp, Ren.wkN]
          have hu1 : Fin.castLE (Nat.add_le_add_left f.isLt.le ι.nparams) (Fin.castAdd f.val u) =
              Fin.castAdd arity u := Fin.ext rfl
          rw [hu1, Fin.append_left]
        rw [hpre2]
        have hq1 : Fin.castLE (Nat.add_le_add_left f.isLt.le e.J.nparams) (Fin.castAdd f.val q) =
            Fin.castAdd arity q := Fin.ext rfl
        rw [hq1, Fin.append_left]
      | right r =>
        dsimp only [Subst.comp, Subst.precomp]
        rw [Subst.liftN_var, Expr.subst_var]
        dsimp only [Subst.precomp]
        have hr1 : Fin.castLE (Nat.add_le_add_left f.isLt.le e.J.nparams) (Fin.natAdd e.J.nparams r) =
            Fin.natAdd e.J.nparams (r.castLE f.isLt.le) := Fin.ext (by simp)
        have hr2 : Fin.castLE (Nat.add_le_add_left f.isLt.le ι.nparams) (Fin.natAdd ι.nparams r) =
            Fin.natAdd ι.nparams (r.castLE f.isLt.le) := Fin.ext (by simp)
        rw [hr1, hr2, Fin.append_right, Fin.append_right]
  have hsat := headSpec_saturate_beta H (Fin.append auxPs pubFieldsVar) hHtele hHbody hargSub
  have hbodyEq : H.body.subst (Fin.append auxPs pubFieldsVar) =
      publicCtorApp E₁ .here rLs psVar (.inr a) c fdsVar recFdsVar := by
    dsimp only [H, ctorHeadSpec, publicCtorApp]
    rw [Expr.subst_ctor, hauxPsEq]
    congr 1
    · funext q
      rw [Expr.subst_var]
      have hq : (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ : Fin (e.J.nparams + arity)) = Fin.castAdd arity q := Fin.ext rfl
      change Fin.append auxPs pubFieldsVar _ = auxPs q
      rw [hq, Fin.append_left]
    · funext f
      rw [Expr.subst_var]
      let idx := (dec_aux.ctorPerm (.inl e.sort) c).toLean ⟨f.val, Nat.lt_of_lt_of_le f.isLt (Nat.le_add_right _ _)⟩
      have hidxLt : idx.val < arity := idx.isLt
      have hf' : (⟨e.J.nparams + idx.val, Nat.add_lt_add_left hidxLt e.J.nparams⟩ : Fin (e.J.nparams + arity)) = Fin.natAdd e.J.nparams idx := Fin.ext rfl
      change Fin.append auxPs pubFieldsVar ⟨e.J.nparams + idx.val, _⟩ = fdsVar _
      rw [hf', Fin.append_right]; rfl
    · funext r
      rw [Expr.subst_var]
      let idx := (dec_aux.ctorPerm (.inl e.sort) c).toLean ⟨e.J.allCtorNfields (.inl e.sort) c + r.val, Nat.add_lt_add_left r.isLt _⟩
      have hidxLt : idx.val < arity := idx.isLt
      have hr' : (⟨e.J.nparams + idx.val, Nat.add_lt_add_left hidxLt e.J.nparams⟩ : Fin (e.J.nparams + arity)) = Fin.natAdd e.J.nparams idx := Fin.ext rfl
      change Fin.append auxPs pubFieldsVar ⟨e.J.nparams + idx.val, _⟩ = recFdsVar _
      rw [hr', Fin.append_right]; rfl
  exact ⟨g_hd.apps (OpenTermH.vars gc.fields), _, _, _, hrestEq, hcl_res, htoT, hrd_all, hbodyEq ▸ hsat⟩

/-- Restore `cv = OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)`
to `publicCtorApp` for both primary and auxiliary constructors. -/
theorem restore_ctor_term (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    {n_ctx n_base : Nat} {pref : List Nat} (hlen : pref.length = n_ctx) (hndPref : pref.Nodup)
    (hnp_le : bev.fe.np ≤ n_base)
    (hfields_le : n_base + (blockSig P b syn bev).allCtorArity sSort c ≤ n_ctx)
    (hprefP : ∀ q : Fin bev.fe.np, pref[q.val]'(by omega) =
      (syn.genP[q.val]'(by rw [bev.reads.2.2.2.2.2.2.1.1]; exact q.isLt)).1)
    (hprefF : ∀ f : Fin ((blockSig P b syn bev).allCtorArity sSort c), pref[n_base + f.val]'(by omega) =
      (gc.fields[f.val]'(by
        have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay
          (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c) gc hgc
        have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
        omega)).1)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubPub : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity sSort c) =>
        if hv : v.val < (blockSig P b syn bev).nparams then
          .var ⟨v.val, by have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩
        else
          .var ⟨n_base + (v.val - (blockSig P b syn bev).nparams), by
            have _hlt := v.isLt; have _hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩) ⊣
      (((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay} ++
        ((blockDecor P b syn bev).srcFields sSort c){recLs P b syn bev hlay})) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let M := restoreMaps b syn ctorNames
    let arity := ι.allCtorArity sSort c
    let blockLs := syn.universes.map ULevel.param
    let cv := OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
    let psVar : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [ι, blockSig] at *; omega⟩
    let fdsVar : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun f => .var ⟨n_base + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let recFdsVar : Fin (ι.allCtorNrecFields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun r => .var ⟨n_base + ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    ∃ (g_cv : GenTerm) (t_cv : Term)
      (e_cv T_cv : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx),
      restoreExprT syn.genP M.template M.recName cv = some g_cv ∧
      g_cv.ClosedAt 0 ∧
      GenTerm.toTerm? g_cv = some t_cv ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx) t_cv e_cv ∧
      (E₁[Γ_tgt] ⊢ e_cv ≡ publicCtorApp E₁ .here rLs psVar sSort c fdsVar recFdsVar : T_cv) :=
  restore_ctor_term_parts P b syn bev hlay ctorNames hctorRows sSort c gc hgc hlen hndPref hnp_le
    hfields_le hprefP hprefF hEq hΓ hSubPub

/-- Restore `gc.resultIndices` in any well-formed context `Γ` equivalent to `Γ_tgt` whose
parameters and public constructor fields appear at `0..np-1` and `n_base..n_base+arity-1`. -/
theorem restore_result_indices (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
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
    (resIdx' : List GenTerm)
    (hresIdx_rest : gc.resultIndices.mapM
      (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName) = some resIdx')
    {n_ctx n_base : Nat} {pref : List Nat} (hlen : pref.length = n_ctx) (hndPref : pref.Nodup)
    (hnp_le : bev.fe.np ≤ n_base)
    (hfields_le : n_base + (blockSig P b syn bev).allCtorArity sSort c ≤ n_ctx)
    (hprefP : ∀ q : Fin bev.fe.np, pref[q.val]'(by omega) =
      (syn.genP[q.val]'(by rw [bev.reads.2.2.2.2.2.2.1.1]; exact q.isLt)).1)
    (hprefF : ∀ f : Fin ((blockSig P b syn bev).allCtorArity sSort c), pref[n_base + f.val]'(by omega) =
      (gc.fields[f.val]'(by
        have ⟨⟨hfl, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay
          (fromSortIdx b.types.length syn.registry.length sSort) (toExpCtorIdx P b syn bev sSort c) gc hgc
        have hnf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
        omega)).1)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hSubPub : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
      (fun v : Var ((blockSig P b syn bev).nparams + (blockSig P b syn bev).allCtorArity sSort c) =>
        if hv : v.val < (blockSig P b syn bev).nparams then
          .var ⟨v.val, by have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩
        else
          .var ⟨n_base + (v.val - (blockSig P b syn bev).nparams), by
            have _hlt := v.isLt; have _hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩) ⊣
      (((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params{recLs P b syn bev hlay} ++
        ((blockDecor P b syn bev).srcFields sSort c){recLs P b syn bev hlay})) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let arity := ι.allCtorArity sSort c
    let psVar : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [ι, blockSig] at *; omega⟩
    let fdsVar : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun f => .var ⟨n_base + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    ∃ (hlen' : resIdx'.length = ι.allNindices sSort),
      ∀ i : Fin (ι.allNindices sSort),
        ∃ (t_i : Term) (e_i T_i : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx),
          (resIdx'[i.val]'(by omega)).ClosedAt 0 ∧
          GenTerm.toTerm? (resIdx'[i.val]'(by omega)) = some t_i ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx) t_i e_i ∧
          (E₁[Γ_tgt] ⊢ e_i ≡ E₁.allTargetIndex .here rLs psVar sSort c fdsVar i : T_i) := by
  intro I E₁ ρ₁ dec ι rLs hnd_rec arity psVar fdsVar
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hΓ_tgt : E₁[Γ_tgt] ⊢ ok := ctxEquiv_wf_right hEq hΓ
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  let j := fromSortIdx b.types.length syn.registry.length sSort
  let c_exp := toExpCtorIdx P b syn bev sSort c
  let ev := bev.ctor j c_exp
  have hnf : arity = ev.nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
  have hnidx : ι.allNindices sSort = bev.fe.nidx j := by
    have h := blockSig_allNindices_toSortIdx P b syn bev j
    rw [toSortIdx_fromSortIdx] at h; exact h
  obtain ⟨⟨hfl0, _⟩, ⟨hriLen, hriRd⟩, _⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
  obtain ⟨_, hriAv, _⟩ := genCtor_avoidsPriv P b syn bev hlay j c_exp gc hgc
  obtain ⟨hresMapLen, hresMapGet⟩ := list_mapM_getElem hresIdx_rest
  obtain ⟨Δ_f_small, hfNames, _, hEq_f_small, hEq_pub⟩ :=
    restore_ctor_fields_small P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay sSort c
  have hPubWF : E₁[(E₁.get .here).block.params{rLs} ++ (dec.srcFields sSort c){rLs}] ⊢ ok := by
    have h1 := hrfe.1.instLevel rLs; rwa [Ctx.instL_append] at h1
  have hSmallCastWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_f_small.castEnd (congrArg (bev.fe.np + ·) hnf.symm)] ⊢ ok :=
    ctxEquiv_wf_left hEq_pub hPubWF
  have hSmallWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_f_small] ⊢ ok := by
    have hcast : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length bev.fe.np m₁),
        (E₁[(E₁.get .here).block.params{rLs} ++ D.castEnd hm] ⊢ ok) →
        (E₁[(E₁.get .here).block.params{rLs} ++ D] ⊢ ok) := by
      intro _ _ hm _ h; subst hm; exact h
    exact hcast _ _ hSmallCastWF
  have hExpMapFull : (extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ)){rLs} =
      (E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev ev.Φ){rLs} := by
    unfold extMapCtx; rw [axMapCtx_append, Ctx.instL_append]
    exact congrArg (· ++ _) (congrArg (InstLevel.inst rLs) (extMapCtx_paramsUp_rb P b syn bev))
  have hAppsExpTy : ∃ uBody,
      bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢
        ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) j).apps
          (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)) : .sort uBody := by
    have h1 := pi_body_isType_rb (E := bev.fe.expEnv) (Γ := (Ctx.nil : Ctx _ _ 0 0))
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ) ev.ty_conv.right
    rwa [Tele.nil_append] at h1
  obtain ⟨uBody, hAppsExpTy⟩ := hAppsExpTy
  let r_f : Ren (ι.nparams + arity) n_ctx := fun v =>
    if hv : v.val < ι.nparams then ⟨v.val, by have hnp : ι.nparams = bev.fe.np := rfl; omega⟩
    else ⟨n_base + (v.val - ι.nparams), by have hlt := v.isLt; have hnp : ι.nparams = bev.fe.np := rfl; dsimp only [arity, ι] at hlt ⊢; omega⟩
  have hSubRf_tgt : E₁[Γ_tgt] ⊢ (fun v => .var (r_f v)) ⊣
      ((E₁.get .here).block.params{rLs} ++ (dec.srcFields sSort c){rLs}) := by
    convert hSubPub using 1; funext v; dsimp only [r_f]; split <;> rfl
  have hSubRf_Γ : E₁[Γ] ⊢ (fun v => .var (r_f v)) ⊣
      ((E₁.get .here).block.params{rLs} ++ Δ_f_small.castEnd (congrArg (bev.fe.np + ·) hnf.symm)) := by
    intro u
    have h1 := ctxEquiv_toLeft hEq (hSubRf_tgt u)
    have hEqU := ctxEquiv_get_eq (ctxEquiv_symm hEq_pub) u
    have hEqU_sub := hEqU.substitution (fun v => ctxEquiv_toLeft hEq (hSubRf_tgt v))
    exact TypeEq.conv hEqU_sub h1
  let r_f_ev : Ren (bev.fe.np + ev.nf) n_ctx := r_f.comp (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm))
  have hmap_rf : ∀ (id : Nat) (v : Var (bev.fe.np + ev.nf)),
      localMapT (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) (bev.fe.np + ev.nf) id = some v →
      localMapT pref n_ctx id = some (r_f_ev v) := by
    intro id v hlm
    simp only [localMapT] at hlm ⊢
    cases hidx : (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst).idxOf? id with
    | none => rw [hidx] at hlm; simp at hlm
    | some pos =>
      rw [hidx] at hlm; dsimp only at hlm
      split at hlm
      · rename_i hposLt; cases hlm
        have ⟨hposLen, hgetPos, _⟩ := List.idxOf?_eq_some_iff.mp hidx
        by_cases hlt : pos < bev.fe.np
        · have hgetP : (syn.genP[pos]'(by rw [bev.reads.2.2.2.2.2.2.1.1]; exact hlt)).1 = id := by
            rw [List.getElem_append_left (by omega), List.getElem_map] at hgetPos; exact hgetPos
          have hlm' := localMapT_getElem_nodup hndPref hlen ⟨pos, by omega⟩
          rw [hprefP ⟨pos, hlt⟩, hgetP] at hlm'
          simp only [localMapT] at hlm'
          have hrEq : r_f_ev ⟨pos, hposLt⟩ = ⟨pos, by omega⟩ := by
            simp [r_f_ev, Ren.comp, r_f, show pos < ι.nparams from hlt]
          rwa [hrEq]
        · have hfLt : pos - bev.fe.np < arity := by dsimp only [ev] at hposLt hnf; omega
          have hgetF : (gc.fields[pos - bev.fe.np]'(by dsimp only [ev] at hfl0 hnf; omega)).1 = id := by
            rw [List.getElem_append_right (by omega)] at hgetPos
            simp only [hPlen, List.getElem_map] at hgetPos; exact hgetPos
          have hbasePos : n_base + (pos - bev.fe.np) < n_ctx := by
            have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
            dsimp only [arity, ι] at hfields_le hfLt ⊢; omega
          have hlm' := localMapT_getElem_nodup hndPref hlen ⟨n_base + (pos - bev.fe.np), hbasePos⟩
          rw [hprefF ⟨pos - bev.fe.np, hfLt⟩, hgetF] at hlm'
          simp only [localMapT] at hlm'
          have hnot : ¬(pos < ι.nparams) := hlt
          have hrEq : r_f_ev ⟨pos, hposLt⟩ = ⟨n_base + (pos - bev.fe.np), hbasePos⟩ := by
            simp [r_f_ev, Ren.comp, r_f, hnot]; rfl
          rwa [hrEq]
      · simp at hlm
  have hStageIdx := blockOf_stage_targetIndex_defeq P b syn bev hlay sSort c
  refine ⟨by omega, fun i => ?_⟩
  let i_ev : Fin (bev.fe.nidx j) := i.cast hnidx
  obtain ⟨it, hitEq, hitCl, hitPl, hitRd⟩ := hriRd i_ev
  have hitAv : it.AvoidsPriv bev.priv := hriAv i.val (by omega) it hitEq
  have hrestI : restoreExprT syn.genP (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName (OpenTerm.toGen it) = some (resIdx'[i.val]'(by omega)) := by
    rw [← hitEq]; exact hresMapGet i.val (by omega) (by omega)
  have ⟨T_exp, hIdxExpTy⟩ : ∃ T_exp,
      bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢ ev.is i_ev : T_exp := by
    obtain ⟨T_i, hTi⟩ := apps_arg_typed_rb hAppsExpTy (Fin.natAdd bev.fe.np i_ev)
    change bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢
      Fin.append (Leap.SessionTheory.paramVars bev.fe.np _) ev.is (Fin.natAdd bev.fe.np i_ev) : T_i at hTi
    rw [Fin.append_right] at hTi
    exact ⟨T_i, hTi⟩
  have hIdxExtTy : E₁[(E₁.get .here).block.params{rLs} ++ (extMapCtx P b syn bev ev.Φ){rLs}] ⊢
      (extMap P b syn bev (ev.is i_ev)){rLs} : (extMap P b syn bev T_exp){rLs} := by
    have h1 := ((extMap_defeq P b syn bev hlay hIdxExpTy).mono (K₂ := .all) (fun _ _ _ => trivial)).instLevel rLs
    rwa [hExpMapFull] at h1
  have hIdxTySmall : E₁[(E₁.get .here).block.params{rLs} ++ Δ_f_small] ⊢
      (extMap P b syn bev (ev.is i_ev)){rLs} : (extMap P b syn bev T_exp){rLs} :=
    ctxEquiv_toLeft hEq_f_small hIdxExtTy
  obtain ⟨t_i, e_i_small, ht_i, hrd_i_small, hconv_i_small⟩ :=
    restoreExpr_reads_conv_ofCtx P b syn bev hlay ctorNames
      (Γ_exp := bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ)
      (Γ := (E₁.get .here).block.params{rLs} ++ Δ_f_small)
      hrestI hitPl hitAv hSmallWF (hExpMapFull.symm ▸ hEq_f_small) hitRd hIdxTySmall
  have hcl_i : (resIdx'[i.val]'(by omega)).ClosedAt 0 :=
    restoreExprT_closedAt syn.genP (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName (restoreMaps_template_props P b syn bev ctorNames)
      (OpenTerm.toGen it).treeSize (Nat.le_refl _) hrestI
      (openTerm_closedAt_mapHead SessionHead.toGen hitCl)
  have hSubRfEv : E₁[Γ] ⊢ (fun v => .var (r_f_ev v)) ⊣ ((E₁.get .here).block.params{rLs} ++ Δ_f_small) := by
    have hgo : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length bev.fe.np m₁)
        (r : Ren m₂ n_ctx),
        (E₁[Γ] ⊢ (fun v => .var (r v)) ⊣ ((E₁.get .here).block.params{rLs} ++ D.castEnd hm)) →
        (E₁[Γ] ⊢ (fun v => .var ((r.comp (Fin.cast hm)) v)) ⊣ ((E₁.get .here).block.params{rLs} ++ D)) := by
      intro _ _ hm _ _ h; subst hm; exact h
    exact hgo (congrArg (bev.fe.np + ·) hnf.symm) Δ_f_small r_f hSubRf_Γ
  have hrd_i_ren := reads_rename_ofCtx hE₁ r_f_ev (genTerm_toTerm?_closedAt_rb ht_i hcl_i)
    hSmallWF hSubRfEv hmap_rf hrd_i_small hconv_i_small.left
  have hconv_i_ren : E₁[Γ_tgt] ⊢ e_i_small.rename r_f_ev ≡
      ((extMap P b syn bev (ev.is i_ev)){rLs}).rename r_f_ev :
      ((extMap P b syn bev T_exp){rLs}).rename r_f_ev := by
    have h1 := ctxEquiv_toRight hEq (hconv_i_small.substitution hSubRfEv)
    rwa [Expr.subst_vars, Expr.subst_vars, Expr.subst_vars] at h1
  obtain ⟨T_stage, hStageI⟩ := hStageIdx i
  have hStageI_rLs := hStageI.instLevel rLs
  rw [Ctx.instL_append] at hStageI_rLs
  have hStageI_sub := hStageI_rLs.substitution hSubRf_tgt
  rw [Env.allTargetIndex_instL, Env.allTargetIndex_subst, Expr.subst_vars] at hStageI_sub
  have hpsEq : (fun q : Fin ι.nparams => (Expr.var ⟨q.val, by have := q.isLt; omega⟩ : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.nparams + arity)).subst (fun v => .var (r_f v))) = psVar := by
    funext q; simp [r_f, psVar, q.isLt]
  have hfdsEq : (fun f : Fin (ι.allCtorNfields sSort c) =>
      (Expr.var ⟨ι.nparams + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩ :
          Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.nparams + arity)).subst (fun v => .var (r_f v))) = fdsVar := by
    funext f
    have hnot : ¬(ι.nparams + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val < ι.nparams) := by omega
    simp [r_f, fdsVar, hnot]
  have hLhsEq : (((extMap P b syn bev (ev.is i_ev)).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm))){rLs}).rename r_f =
      ((extMap P b syn bev (ev.is i_ev)){rLs}).rename r_f_ev := by
    rw [Expr.instL_rename, Expr.rename_rename]
  dsimp only [InstLevel.inst, Expr.instL] at hStageI_sub
  rw [hpsEq, hfdsEq] at hStageI_sub
  have hStageI_sub' : E₁[Γ_tgt] ⊢ ((extMap P b syn bev (ev.is i_ev)){rLs}).rename r_f_ev ≡
      E₁.allTargetIndex .here rLs psVar sSort c fdsVar i : (T_stage{rLs}).rename r_f := by
    have hcastEq : i.cast (by have h := blockSig_allNindices_toSortIdx P b syn bev j; rw [toSortIdx_fromSortIdx] at h; exact h) = i_ev :=
      Fin.ext rfl
    have hlsEq : (fun i : Fin ι.nlevels => Level.inst rLs (Level.param i)) = rLs := funext fun _ => rfl
    rw [hcastEq, hlsEq] at hStageI_sub
    change E₁[Γ_tgt] ⊢ (((extMap P b syn bev (ev.is i_ev)).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm))){rLs}).rename r_f ≡
      E₁.allTargetIndex .here rLs psVar sSort c fdsVar i : (T_stage{rLs}).subst (fun v => .var (r_f v)) at hStageI_sub
    rw [hLhsEq, Expr.subst_vars] at hStageI_sub
    exact hStageI_sub
  have hTyEq : E₁[Γ_tgt] ⊢ ((extMap P b syn bev T_exp){rLs}).rename r_f_ev ≡ (T_stage{rLs}).rename r_f typ :=
    Defeq.uniqTy hE₁ hΓ_tgt hconv_i_ren.right hStageI_sub'.left
  exact ⟨t_i, e_i_small.rename r_f_ev, (T_stage{rLs}).rename r_f, hcl_i, ht_i, hrd_i_ren,
    (TypeEq.conv hTyEq hconv_i_ren).trans hStageI_sub'⟩

/-! ### 2. `allIhType_subst_fieldPerm` and `restore_minor_term` -/

/-- Substituting `allIhType` by `fieldPermSubst` exposes `allIhArgTele`, `allIhArgIndices`,
and the permuted recursive field applied to its `recArity` bound arguments. -/
theorem allIhType_subst_fieldPerm {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t))
    (k : Fin (ι.allCtorNIhs t c)) :
    let arity := ι.allCtorArity t c
    let p := d.ctorPerm t c
    let fieldPermSubst : Subst ζ ℓ (n + ι.allCtorNfields t c + ι.allCtorNrecFields t c) (n + arity) :=
      fun v =>
        if hlt : v.val < n then .var ⟨v.val, by omega⟩
        else
          let pos : Fin arity := ⟨v.val - n, by dsimp [arity, IndSig.allCtorArity]; omega⟩
          .var ⟨n + (p.toLean pos).val, by have := (p.toLean pos).isLt; omega⟩
    let ps' : Fin ι.nparams → Expr ζ ℓ (n + arity) := fun q => (ps q).wkN arity
    let ms' : ι.SortIdx → Expr ζ ℓ (n + arity) := fun s => (ms s).wkN arity
    let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (n + arity) := fun f =>
      .var ⟨n + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (n + arity) := fun r =>
      .var ⟨n + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    (allIhType E η ls ps ms t c k).subst fieldPermSubst =
      (allIhArgTele E η ls ps' t c fds recFds k).pi
        (((ms' (ι.allCtorIhTarget t c k)).wkN (ι.allCtorIhArity t c k)).apps
          (allIhArgIndices E η ls ps' t c fds recFds k) |>.app
          ((Expr.var ⟨n + (p.toLean (ι.allCtorIhFieldPos t c k)).val,
            by have := (p.toLean (ι.allCtorIhFieldPos t c k)).isLt; omega⟩).applyBound
              (ι.allCtorIhArity t c k))) := by
  intro arity p fieldPermSubst ps' ms' fds recFds
  have hwkSub : ∀ (e : Expr ζ ℓ n),
      (((e.wkN (ι.allCtorNfields t c)).wkN (ι.allCtorNrecFields t c)).subst fieldPermSubst) = e.wkN arity := by
    intro e
    rw [Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_subst,
      Expr.wkN_eq_rename, ← Expr.subst_vars]
    congr 1; funext u
    have hlt : (Ren.comp (Ren.wkN (ι.allCtorNrecFields t c)) (Ren.wkN (ι.allCtorNfields t c)) u).val < n := u.isLt
    simp only [Subst.precomp, fieldPermSubst, hlt, ↓reduceDIte]
    rfl
  cases t with
  | inl s₀ =>
    unfold allIhType Ctor.ihType
    rw [Ctor.ihTypeWith_subst]
    have hmsEq : (fun s => (((ms s).wkN (ι.allCtorNfields (.inl s₀) c)).wkN (ι.allCtorNrecFields (.inl s₀) c)).subst fieldPermSubst) = ms' :=
      funext fun s => hwkSub (ms s)
    have hpsEq : (fun q => (((ι.ctors s₀ c).fieldParams ps q).subst fieldPermSubst)) = ps' :=
      funext fun q => hwkSub (ps q)
    have hfdsEq : (fun f => ((ι.ctors s₀ c).fieldOrdinary f).subst fieldPermSubst) = fds := by
      funext f
      have hnot : ¬(n + f.val < n) := by omega
      simp [CtorSig.fieldOrdinary, fieldPermSubst, fds, hnot]
    have hrecEq : (fun r => ((ι.ctors s₀ c).fieldRecursive r).subst fieldPermSubst) = recFds := by
      funext r
      have hnot : ¬(n + (ι.ctors s₀ c).nfields + r.val < n) := by omega
      simp only [CtorSig.fieldRecursive, Expr.subst_var, fieldPermSubst, Fin.val_natAdd, hnot, ↓reduceDIte, recFds]
      congr 1; apply Fin.ext; dsimp only
      congr 1; congr 1; congr 1; apply Fin.ext; dsimp only [IndSig.allCtorNfields]; omega
    rw [hmsEq, hpsEq, hfdsEq, hrecEq]
    unfold Ctor.ihTypeWith RecField.ihType Inductive.motiveResult allIhArgTele allIhArgIndices
    rfl
  | inr a =>
    unfold allIhType AuxCtor.ihType
    rw [AuxCtor.ihTypeWith_subst]
    have hmsEq : (fun s => (((ms s).wkN (ι.allCtorNfields (.inr a) c)).wkN (ι.allCtorNrecFields (.inr a) c)).subst fieldPermSubst) = ms' :=
      funext fun s => hwkSub (ms s)
    have hpsEq : (fun q => (((ι.auxCtors a c).fieldParams ps q).subst fieldPermSubst)) = ps' :=
      funext fun q => hwkSub (ps q)
    have hfdsEq : (fun f => ((ι.auxCtors a c).fieldOrdinary f).subst fieldPermSubst) = fds := by
      funext f
      have hnot : ¬(n + f.val < n) := by omega
      simp [AuxCtorSig.fieldOrdinary, fieldPermSubst, fds, hnot]
    have hrecEq : (fun r => ((ι.auxCtors a c).fieldRecursive r).subst fieldPermSubst) = recFds := by
      funext r
      have hnot : ¬(n + (ι.auxCtors a c).ctorNfields + r.val < n) := by omega
      simp only [AuxCtorSig.fieldRecursive, Expr.subst_var, fieldPermSubst, Fin.val_natAdd, hnot, ↓reduceDIte, recFds]
      congr 1; apply Fin.ext; dsimp only
      congr 1; congr 1; congr 1; apply Fin.ext; dsimp only [IndSig.allCtorNfields]; omega
    rw [hmsEq, hpsEq, hfdsEq, hrecEq]
    unfold AuxCtor.ihTypeWith Inductive.motiveResult allIhArgTele allIhArgIndices
    have hposEq : Fin.append fds recFds ((ι.auxCtors a c).ihFieldPos k) =
        Expr.var ⟨n + (p.toLean (ι.allCtorIhFieldPos (.inr a) c k)).val,
          by have := (p.toLean (ι.allCtorIhFieldPos (.inr a) c k)).isLt; omega⟩ := by
      cases hpos : (ι.auxCtors a c).ihFieldPos k using Fin.addCases with
      | left f =>
        rw [Fin.append_left]
        dsimp only [fds]
        congr 1; apply Fin.ext; dsimp only; congr 1; congr 1; congr 1
        apply Fin.ext; simp [IndSig.allCtorIhFieldPos, hpos]
      | right r =>
        rw [Fin.append_right]
        dsimp only [recFds]
        congr 1; apply Fin.ext; dsimp only; congr 1; congr 1; congr 1
        apply Fin.ext; simp [IndSig.allCtorIhFieldPos, hpos]
    rw [hposEq]

/-- Well-formedness of `Γ ++ Δ` from `E[Γ] ⊢ Δ.pi B : .sort u`. -/
private theorem pi_tele_ctxWF_rp {ζ : Sigs} {E : Env ζ} {ℓ a : Nat} :
    ∀ {b : Nat} {Γ : Ctx ζ ℓ 0 a} (Δ : Ctx ζ ℓ a b) {B : Expr ζ ℓ b} {u : Level ℓ},
      (E[Γ] ⊢ ok) → (E[Γ] ⊢ Δ.pi B : .sort u) → (E[Γ ++ Δ] ⊢ ok)
  | _, _, .nil, _, _, hΓ, _ => hΓ
  | _, Γ, .snoc Δ' A, B, u, hΓ, hty => by
    have hprev := pi_tele_ctxWF_rp Δ' hΓ (B := .forallE A B) hty
    obtain ⟨_, hPiSort⟩ := pi_body_isType_rb Δ' hty
    obtain ⟨⟨uA, hA⟩, _⟩ := Defeq.forallE_inv hPiSort
    exact hprev.snoc ⟨uA, hA⟩

private theorem sublist_of_mem_flatMap_rp {α β : Type*} (f : α → List β) :
    ∀ {l : List α} {x : α}, x ∈ l → (f x).Sublist (l.flatMap f)
  | [], _, hx => nomatch hx
  | y :: ys, x, hx => by
    simp only [List.flatMap_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact List.sublist_append_left _ _
    · exact (sublist_of_mem_flatMap_rp f hx').trans (List.sublist_append_right _ _)

private theorem list_mapM_toTerm?_ofFn {k : Nat} (l : List GenTerm) (f : Fin k → Term)
    (hl : l.length = k) (h : ∀ i : Fin k, GenTerm.toTerm? (l[i.val]'(by omega)) = some (f i)) :
    l.mapM GenTerm.toTerm? = some (List.ofFn f) := by
  induction k generalizing l with
  | zero => cases l with | nil => rfl | cons _ _ => simp at hl
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons x xs =>
      rw [List.ofFn_succ, List.mapM_cons]
      have h0 : GenTerm.toTerm? x = some (f 0) := h 0
      have hrest := ih xs (fun i => f i.succ) (by simpa using hl) (fun i => h i.succ)
      simp [h0, hrest]

/-- Restoring `(.free fid).apps (OpenTermH.vars bs)` is the identity. -/
theorem restoreExprT_free_vars_apps (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (fid : Nat) (bs : List (OpenBinderH GenHead)) :
    restoreExprT P template recName (OpenTermH.apps (.free fid) (OpenTermH.vars bs)) =
      some (OpenTermH.apps (.free fid) (OpenTermH.vars bs)) := by
  rw [restoreExprT_apps_of_head P template recName (hd := .free fid) rfl (fun _ _ h => by cases h)
    (restoreExprT_free P template recName fid)]
  rw [restoreExprT_free_vars]; rfl

start_proof restore_minor_ih_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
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
    (hmot_le : (blockSig P b syn bev).motivesEnd ≤ n_ctx)
    (hndPref : pref.Nodup)
    (hprefPM : ∃ rest, pref = syn.genP.map Prod.fst ++
      (List.ofFn fun j' : Fin (memberCountT b syn.registry) => (syn.genSorts j').motiveId) ++ rest)
    (hfresh : ∀ x ∈ gc.fields, x.1 ∉ pref)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    {Δ_f : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
      n_ctx (n_ctx + (blockSig P b syn bev).allCtorArity sSort c)}
    (hEq_f : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) (Γ ++ Δ_f)
      (Γ_tgt ++ Ctx.substN (fun q : Fin (blockSig P b syn bev).nparams =>
          (Expr.var (Fin.castLE (by dsimp [blockSig, IndSig.motivesEnd] at hmot_le ⊢; omega) q) :
            Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx))
        ((blockSig P b syn bev).allCtorArity sSort c)
        (((blockDecor P b syn bev).srcFields sSort c){recLs P b syn bev hlay})))
    (hΓ_tgt : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢ ok)
    (hΓfWF : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ ++ Δ_f] ⊢ ok)
    (hpsBase : ∀ q : Fin (blockSig P b syn bev).nparams,
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        Expr.var ⟨q.val, by have hq := q.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq hmot_le; omega⟩ :
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.paramType
          (recLs P b syn bev hlay)
          (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq' hmot_le; omega⟩) q)
    (hmsBase : ∀ t : (blockSig P b syn bev).SortIdx,
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        Expr.var ⟨(blockSig P b syn bev).nparams + (fromSortIdx b.types.length syn.registry.length t).val,
          by have := (fromSortIdx b.types.length syn.registry.length t).isLt
             dsimp [blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ⊢; omega⟩ :
        (P.E.snoc (.inductive (blockOf P b syn bev))).allMotiveType .here
          (recLs P b syn bev hlay)
          (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq' hmot_le; omega⟩)
          (recL P b syn bev hlay) t)
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c))
    (hih_lt : k.val < gc.ihs.length)
    (hfresh_args : ∀ x ∈ (gc.ihs[k.val]'hih_lt).args, x.1 ∉ pref)
    (ihRest : GenTerm)
    (hihRest :
      let ih := gc.ihs[k.val]'hih_lt
      restoreExprT syn.genP (restoreMaps b syn ctorNames).template (restoreMaps b syn ctorNames).recName
        (OpenTermH.bindRaw false ih.args
          (OpenTermH.apps (.free (syn.genSorts ih.target).motiveId)
            (ih.indices ++ [OpenTermH.apps (.free (gc.fields[ih.field]).1) (OpenTermH.vars ih.args)]))) = some ihRest) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let arity := ι.allCtorArity sSort c
    let psBase : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq hmot_le; omega⟩
    let msBase : ι.SortIdx → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun t => .var ⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length t).val,
        by have := (fromSortIdx b.types.length syn.registry.length t).isLt
           dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ⊢; omega⟩
    let pubFields : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx (n_ctx + arity) :=
      Ctx.substN psBase arity ((dec.srcFields sSort c){rLs})
    let fieldPermSubst : Subst (P.ζ.snoc (.inductive ι)) syn.recUniverses.length
        (n_ctx + ι.allCtorNfields sSort c + ι.allCtorNrecFields sSort c) (n_ctx + arity) :=
      fun v =>
        if hlt : v.val < n_ctx then .var ⟨v.val, by omega⟩
        else
          let pos : Fin arity := ⟨v.val - n_ctx, by dsimp [arity, IndSig.allCtorArity]; omega⟩
          .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean pos).val,
            by have hlt' := ((dec.ctorPerm sSort c).toLean pos).isLt; dsimp [arity, ι] at hlt' ⊢; omega⟩
    ∃ (tA : Term) (A' : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity)),
      ihRest.ClosedAt 0 ∧
      GenTerm.toTerm? ihRest = some tA ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f))
        (localMapT (pref ++ fields'.map Prod.fst) (n_ctx + arity)) tA A' ∧
      (E₁[Γ_tgt ++ pubFields] ⊢ A' ≡
        (allIhType E₁ .here rLs psBase msBase sSort c (publicIhCoreIdx dec sSort c k)).subst fieldPermSubst typ) := by
  intro I E₁ ρ₁ dec ι rLs hnd_rec arity psBase msBase pubFields fieldPermSubst
  let M := restoreMaps b syn ctorNames
  let j := fromSortIdx b.types.length syn.registry.length sSort
  let c_exp := toExpCtorIdx P b syn bev sSort c
  let ih := gc.ihs[k.val]'hih_lt
  have hihMem : ih ∈ gc.ihs := List.getElem_mem hih_lt
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay sSort c
  have hnp_le : bev.fe.np ≤ n_ctx := by dsimp [blockSig, IndSig.motivesEnd] at hmot_le; omega
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  have hprefP : ∃ rest, pref = syn.genP.map Prod.fst ++ rest := by
    obtain ⟨rest, hrestP⟩ := hprefPM
    exact ⟨_, by simpa [List.append_assoc] using hrestP⟩
  have hSubP : E₁[Γ_tgt] ⊢ (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣ (E₁.get .here).block.params{rLs} :=
    params_substWF hpsBase
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hgcMem : gc ∈ (syn.genSorts j).ctors := List.mem_of_getElem? hgc
  have hCtorNd := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1 j gc hgcMem
  obtain ⟨⟨hfl0, _⟩, _, _⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
  have hnf : arity = (bev.ctor j c_exp).nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
  have hfNames : fields'.map Prod.fst = gc.fields.map Prod.fst := by
    obtain ⟨hml, hget⟩ := list_mapM_getElem hfields_rest
    apply List.ext_getElem (by simp [hml])
    intro i hi1 hi2
    simp only [List.getElem_map]
    have hg := hget i (by simpa using hi2) (by simpa using hi1)
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨_, _, hEqP⟩ := hg
    have hEqP' : (fields'[i]'(by simpa using hi1)).1 = (gc.fields[i]'(by simpa using hi2)).1 := by
      simpa using congrArg Prod.fst hEqP.symm
    exact hEqP'
  have hprefM : ∀ (j' : Fin (memberCountT b syn.registry)),
      pref[ι.nparams + j'.val]'(by
        have hj' := j'.isLt; dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at hmot_le hj' ⊢; omega) =
        (syn.genSorts j').motiveId := by
    intro j'
    obtain ⟨rest, hrestP⟩ := hprefPM
    have hnp : ι.nparams = bev.fe.np := rfl
    have hidx1 : (syn.genP.map Prod.fst).length ≤ ι.nparams + j'.val := by rw [hPlen, hnp]; exact Nat.le_add_right _ _
    have hidx2 : ι.nparams + j'.val - (syn.genP.map Prod.fst).length <
        (List.ofFn fun j'' : Fin (memberCountT b syn.registry) => (syn.genSorts j'').motiveId).length := by
      simp [hPlen, hnp]
    simp only [hrestP, List.append_assoc]
    rw [List.getElem_append_right hidx1, List.getElem_append_left hidx2, List.getElem_ofFn]
    congr 2; apply Fin.ext; dsimp only; rw [hPlen, hnp]; omega
  clear * - hgc hfields_rest hndPref hfresh hEq_f hΓ_tgt hΓfWF hpsBase hmsBase hfresh_args hihRest M hihMem hE₁ hB hrfe
    hnp_le hPlen hprefP hSubP hCtorNd hfl0 hnf hfNames hprefM

resume_proof restore_minor_ih_parts := by
  -- Decompose `hihRest`:
  have hihRest' : restoreExprT syn.genP M.template M.recName
      (OpenTermH.bindRaw false ih.args
        (OpenTermH.apps (.free (syn.genSorts ih.target).motiveId)
          (ih.indices ++ [OpenTermH.apps (.free (gc.fields[ih.field]).1) (OpenTermH.vars ih.args)]))) = some ihRest := hihRest
  rw [restoreExprT_bindRaw syn.genP M.template M.recName (restoreMaps_template_props P b syn bev ctorNames) false] at hihRest'
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hihRest'
  obtain ⟨args', hargs_rest, ihBody', hihBody', rfl⟩ := hihRest'
  rw [restoreExprT_apps_of_head syn.genP M.template M.recName (hd := .free (syn.genSorts ih.target).motiveId)
    rfl (fun _ _ h => by cases h) (restoreExprT_free syn.genP M.template M.recName _)] at hihBody'
  simp only [Option.map_eq_some_iff] at hihBody'
  obtain ⟨ihArgs', hihArgs', rfl⟩ := hihBody'
  rw [list_mapM_append_iff] at hihArgs'
  obtain ⟨indices', fxList', hidx_rest, hfxList', rfl⟩ := hihArgs'
  simp only [List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hfxList'
  obtain ⟨fx', hfx', _, hnilFx, rfl⟩ := hfxList'
  cases hnilFx
  clear * - hgc hfields_rest hndPref hfresh hEq_f hΓ_tgt hΓfWF hpsBase hmsBase hfresh_args hihMem hE₁ hB hrfe
    hnp_le hprefP hSubP hCtorNd hfl0 hnf hfNames hprefM hargs_rest hidx_rest hfx' args' indices' fx'

resume_proof restore_minor_ih_parts := by
  let fx := OpenTermH.apps (.free (gc.fields[ih.field]).1) (OpenTermH.vars ih.args)
  have hfxEq : fx' = fx := by
    have h1 := restoreExprT_free_vars_apps syn.genP M.template M.recName (gc.fields[ih.field]).1 ih.args
    rw [hfx'] at h1; exact Option.some.inj h1
  subst hfxEq
  -- Restore `ih.args` and `ih.indices`:
  obtain ⟨hfieldVal, htargetEq, hargsNames, hidxLen', Δ_args, htr_args, hEq_args, hidxRes⟩ :=
    restore_ih_tele_and_indices P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest
      hlen hnp_le hprefP hfresh hEq_f hΓfWF hSubP k args' indices' hih_lt hargs_rest hidx_rest hfresh_args
  let recArity := ι.allCtorIhArity sSort c k
  let targetSort := ι.allCtorIhTarget sSort c k
  let psVar : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; dsimp [ι, blockSig] at *; omega⟩
  let msVar : ι.SortIdx → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) :=
    fun t => (msBase t).wkN arity
  let fdsVar : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) :=
    fun f => .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
      by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
  let recFdsVar : Fin (ι.allCtorNrecFields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) :=
    fun r => .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
      by have hlt := ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
  let ihFieldVar : Var (n_ctx + arity) :=
    ⟨n_ctx + ((dec.ctorPerm sSort c).toLean (ι.allCtorIhFieldPos sSort c k)).val,
      by have hlt := ((dec.ctorPerm sSort c).toLean (ι.allCtorIhFieldPos sSort c k)).isLt; dsimp [arity, ι] at hlt ⊢; omega⟩
  have hpubEq : (allIhType E₁ .here rLs psBase msBase sSort c (publicIhCoreIdx dec sSort c k)).subst fieldPermSubst =
      (allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k).pi
        (((msVar targetSort).wkN recArity).apps
          (allIhArgIndices E₁ .here rLs psVar sSort c fdsVar recFdsVar k) |>.app
          ((Expr.var ihFieldVar).applyBound recArity)) := by
    rw [publicIhCoreIdx_blockDecor P b syn bev sSort c k]
    have h1 := allIhType_subst_fieldPerm E₁ .here rLs psBase msBase dec sSort c k
    have hpsWk : (fun q : Fin ι.nparams => (psBase q).wkN arity) = psVar := by
      funext q; simp [psBase, psVar, Expr.wkN_eq_rename, Ren.wkN]
    dsimp only [msVar, targetSort, recArity, ihFieldVar, arity, ι] at h1 ⊢
    rw [← hpsWk]
    exact h1
  clear * - hndPref hfresh hfresh_args hihMem hCtorNd hfl0 hnf hfNames hprefM hEq_f hΓ_tgt hΓfWF hpsBase hmsBase hE₁ hB hrfe
    hfieldVal htargetEq hargsNames hidxLen' Δ_args htr_args hEq_args hidxRes hpubEq
    args' indices' fx recArity targetSort psVar msVar fdsVar recFdsVar ihFieldVar

resume_proof restore_minor_ih_parts := by
  have hpubTy : ∃ uIh, E₁[Γ_tgt ++ pubFields] ⊢
      (allIhType E₁ .here rLs psBase msBase sSort c (publicIhCoreIdx dec sSort c k)).subst fieldPermSubst : .sort uIh := by
    have hcoreTy : ∃ u, E₁[Γ_tgt ++ E₁.allFieldTele .here rLs psBase sSort c] ⊢
        allIhType E₁ .here rLs psBase msBase sSort c (publicIhCoreIdx dec sSort c k) : .sort u := by
      cases sSort with
      | inl s₀ => exact hB.primaryIhType_congr s₀ c (publicIhCoreIdx dec (.inl s₀) c k) hΓ_tgt hpsBase hmsBase
      | inr a => exact hB.auxIhType_congr a c (publicIhCoreIdx dec (.inr a) c k) hΓ_tgt hpsBase hmsBase
    obtain ⟨u, hcoreTy⟩ := hcoreTy
    have ⟨_, hToPos, _⟩ := rowFieldExchange_subst sSort c hrfe hΓ_tgt hpsBase
    exact ⟨u, hcoreTy.substitution hToPos⟩
  obtain ⟨uIh, hpubTy⟩ := hpubTy
  rw [hpubEq] at hpubTy
  have hTgtFieldsWF : E₁[Γ_tgt ++ pubFields] ⊢ ok := ctxEquiv_wf_right hEq_f hΓfWF
  have hTgtArgsWF : E₁[Γ_tgt ++ pubFields ++ allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k] ⊢ ok :=
    pi_tele_ctxWF_rp (allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k) hTgtFieldsWF hpubTy
  have ⟨uIhBody, hIhBodyTy⟩ := pi_body_isType_rb (allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k) hpubTy
  clear * - hndPref hfresh hfresh_args hihMem hCtorNd hfl0 hnf hfNames hprefM hEq_f hE₁
    hfieldVal htargetEq hargsNames hidxLen' Δ_args htr_args hEq_args hidxRes hpubEq hTgtArgsWF uIhBody hIhBodyTy
    args' indices' fx recArity targetSort psVar msVar fdsVar recFdsVar ihFieldVar

resume_proof restore_minor_ih_parts := by
  let pref_f := pref ++ fields'.map Prod.fst
  have hlen_f : pref_f.length = n_ctx + arity := by
    simp only [pref_f, List.length_append, hlen, hfNames, List.length_map, hfl0, hnf]
  let pref_args := pref_f ++ args'.map Prod.fst
  have hargsLen' : args'.length = recArity := by
    have h1 := htr_args.length_eq; dsimp only [recArity, ι] at h1 ⊢; omega
  have hlen_args : pref_args.length = n_ctx + arity + recArity := by
    simp only [pref_args, List.length_append, List.length_map, hlen_f, hargsLen']
  have hndArgs : pref_args.Nodup := by
    have hsub1 : (gc.fields.map Prod.fst ++ ih.args.map Prod.fst).Sublist
        (gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])) := by
      have h1 : (ih.args.map Prod.fst).Sublist (ih.args.map Prod.fst ++ [ih.ihId]) := List.sublist_append_left _ _
      have h2 : (ih.args.map Prod.fst ++ [ih.ihId]).Sublist (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) :=
        sublist_of_mem_flatMap_rp (fun h => h.args.map Prod.fst ++ [h.ihId]) hihMem
      exact List.Sublist.append_left (h1.trans h2) _
    have hsub2 : (gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])).Sublist
        (syn.genP.map Prod.fst ++ (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
          gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])) := by
      simpa only [List.append_assoc] using List.sublist_append_right
        (syn.genP.map Prod.fst ++ (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId)) _
    have hndFA := hCtorNd.sublist (hsub1.trans hsub2)
    simp only [pref_args, pref_f, hfNames, hargsNames, List.append_assoc]
    rw [List.nodup_append]
    refine ⟨hndPref, hndFA, fun x hx1 y hy2 hxy => by
      subst hxy
      rcases List.mem_append.mp hy2 with hy2 | hy2
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy2; exact hfresh p hp hx1
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy2; exact hfresh_args p hp hx1⟩
  have hfxCl : fx.ClosedAt 0 :=
    openTerm_closedAt_apps (by simp [OpenTermH.ClosedAt]) (fun x hx => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx; simp [OpenTermH.ClosedAt])
  have hfxTerm : GenTerm.toTerm? fx =
      some ((ih.args.map fun p => Term.free p.1).foldl Term.app (.free (gc.fields[ih.field]).1)) :=
    genTerm_toTerm?_apps rfl (genTerm_toTerm?_mapM_free_vars ih.args)
  clear * - hE₁ hEq_f hfl0 hnf hfNames hprefM hfieldVal htargetEq hargsNames hidxLen' Δ_args htr_args hEq_args hidxRes
    hpubEq hTgtArgsWF uIhBody hIhBodyTy args' indices' fx pref_f hlen_f pref_args hargsLen' hlen_args hndArgs hfxCl hfxTerm
    recArity targetSort psVar msVar fdsVar recFdsVar ihFieldVar

resume_proof restore_minor_ih_parts := by
  have hfxHeadRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_args))
      (localMapT pref_args (n_ctx + arity + recArity)) (.free (gc.fields[ih.field]).1)
      (.var (ihFieldVar.castAdd recArity)) := by
    have hlm := localMapT_getElem_nodup hndArgs hlen_args (ihFieldVar.castAdd recArity)
    have hget : pref_args[(ihFieldVar.castAdd recArity).val]'(by rw [hlen_args]; exact (ihFieldVar.castAdd recArity).isLt) =
        (gc.fields[ih.field]).1 := by
      have hlt1 : (ihFieldVar.castAdd recArity).val < pref_f.length := by rw [hlen_f]; exact ihFieldVar.isLt
      have hge : pref.length ≤ (ihFieldVar.castAdd recArity).val := by rw [hlen]; dsimp [ihFieldVar]; omega
      simp only [pref_args]
      rw [List.getElem_append_left hlt1]
      simp only [pref_f]
      rw [List.getElem_append_right hge]
      have hsubLt : (ihFieldVar.castAdd recArity).val - pref.length < (fields'.map Prod.fst).length := by
        have hlt := ihFieldVar.isLt
        rw [hfNames, List.length_map, hfl0, ← hnf, hlen]; dsimp [ihFieldVar] at hlt ⊢; omega
      have hEqIdx : (fields'.map Prod.fst)[(ihFieldVar.castAdd recArity).val - pref.length]'hsubLt =
          (gc.fields.map Prod.fst)[(ihFieldVar.castAdd recArity).val - pref.length]'(hfNames ▸ hsubLt) := by
        simp only [hfNames]
      rw [hEqIdx, List.getElem_map]
      congr 1; congr 1
      simp only [Fin.val_castAdd, ihFieldVar, hlen, Nat.add_sub_cancel_left]
      exact hfieldVal.symm
    rw [hget] at hlm
    exact .free hlm
  have hfxArgsRd : ∀ r : Fin recArity,
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_args))
        (localMapT pref_args (n_ctx + arity + recArity))
        ((ih.args.map fun p => Term.free p.1)[r.val]'(by
          have hr := r.isLt; rw [List.length_map, ← List.length_map Prod.fst, ← hargsNames, List.length_map]; omega))
        (.var (Fin.natAdd (n_ctx + arity) r)) := by
    intro r
    rw [List.getElem_map]
    have hlm := localMapT_getElem_nodup hndArgs hlen_args (Fin.natAdd (n_ctx + arity) r)
    have hget : pref_args[(Fin.natAdd (n_ctx + arity) r).val]'(by rw [hlen_args]; exact (Fin.natAdd (n_ctx + arity) r).isLt) =
        (ih.args[r.val]'(by have hr := r.isLt; rw [← List.length_map Prod.fst, ← hargsNames, List.length_map]; omega)).1 := by
      simp only [pref_args]
      rw [List.getElem_append_right (by rw [hlen_f]; simp)]
      have hsubLt : (Fin.natAdd (n_ctx + arity) r).val - pref_f.length < (args'.map Prod.fst).length := by
        rw [hlen_f, List.length_map, hargsLen']; simp [r.isLt]
      have hEqIdx : (args'.map Prod.fst)[(Fin.natAdd (n_ctx + arity) r).val - pref_f.length]'hsubLt =
          (ih.args.map Prod.fst)[(Fin.natAdd (n_ctx + arity) r).val - pref_f.length]'(by rw [← hargsNames]; exact hsubLt) := by
        dsimp only [ih]; simp only [hargsNames]
      rw [hEqIdx, List.getElem_map]
      congr 1; congr 1; simp [hlen_f, Fin.val_natAdd]
    rw [hget] at hlm
    exact .free hlm
  clear * - hE₁ hEq_f hprefM htargetEq hargsNames hidxLen' Δ_args htr_args hEq_args hidxRes
    hpubEq hTgtArgsWF uIhBody hIhBodyTy args' indices' fx pref_f hlen_f pref_args hargsLen' hlen_args hndArgs hfxCl hfxTerm
    hfxHeadRd hfxArgsRd recArity targetSort psVar msVar fdsVar recFdsVar ihFieldVar

resume_proof restore_minor_ih_parts := by
  have hfxRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_args))
      (localMapT pref_args (n_ctx + arity + recArity))
      ((ih.args.map fun p => Term.free p.1).foldl Term.app (.free (gc.fields[ih.field]).1))
      ((Expr.var ihFieldVar).applyBound recArity) := by
    rw [var_applyBound_eq_apps]
    exact reads_apps_fin (ts := ih.args.map fun p => Term.free p.1)
      (es := fun r : Fin recArity => Expr.var (Fin.natAdd (n_ctx + arity) r))
      (by rw [List.length_map, ← List.length_map Prod.fst, ← hargsNames, List.length_map]; omega)
      hfxHeadRd hfxArgsRd
  have hmotRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_args))
      (localMapT pref_args (n_ctx + arity + recArity))
      (.free (syn.genSorts ih.target).motiveId) ((msVar targetSort).wkN recArity) := by
    let vMot : Var (n_ctx + arity + recArity) :=
      ⟨ι.nparams + ih.target.val, by
        have ht := ih.target.isLt; dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ht ⊢; omega⟩
    have hlm := localMapT_getElem_nodup hndArgs hlen_args vMot
    have hget : pref_args[vMot.val]'(by rw [hlen_args]; exact vMot.isLt) = (syn.genSorts ih.target).motiveId := by
      have hvLt1 : vMot.val < pref.length := by
        rw [hlen]; have ht := ih.target.isLt; dsimp [vMot, ι, blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ht ⊢; omega
      have hvLt2 : vMot.val < pref_f.length := by rw [hlen_f]; omega
      simp only [pref_args]
      rw [List.getElem_append_left hvLt2]
      simp only [pref_f]
      rw [List.getElem_append_left hvLt1]
      exact hprefM ih.target
    rw [hget] at hlm
    have hvEq : (msVar targetSort).wkN recArity = .var vMot := by
      simp only [msVar, msBase, Expr.wkN_eq_rename, Expr.rename.var, Ren.wkN]
      congr 1; apply Fin.ext; dsimp [vMot]
      have h1 : fromSortIdx b.types.length syn.registry.length targetSort = ih.target := by
        dsimp only [targetSort]; rw [← htargetEq, fromSortIdx_toSortIdx]
      rw [h1]
    rw [hvEq]
    exact .free hlm
  clear * - hE₁ hEq_f hidxLen' Δ_args htr_args hEq_args hidxRes hpubEq hTgtArgsWF uIhBody hIhBodyTy
    args' indices' fx pref_f pref_args hfxCl hfxTerm hfxRd hmotRd
    recArity targetSort psVar msVar fdsVar recFdsVar ihFieldVar

finish_proof restore_minor_ih_parts := by
  let tIdx : Fin (ι.allNindices targetSort) → Term := fun i => (hidxRes i).choose
  let eIdx : Fin (ι.allNindices targetSort) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity + recArity) :=
    fun i => (hidxRes i).choose_spec.choose
  have hidxSpec : ∀ i : Fin (ι.allNindices targetSort),
      (indices'[i.val]'(by have hi := i.isLt; dsimp only [targetSort, ι] at hidxLen' hi ⊢; omega)).ClosedAt 0 ∧
      GenTerm.toTerm? (indices'[i.val]'(by have hi := i.isLt; dsimp only [targetSort, ι] at hidxLen' hi ⊢; omega)) = some (tIdx i) ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_args))
        (localMapT pref_args (n_ctx + arity + recArity)) (tIdx i) (eIdx i) ∧
      ∃ T_i, E₁[Γ_tgt ++ pubFields ++ allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k] ⊢
        eIdx i ≡ allIhArgIndices E₁ .here rLs psVar sSort c fdsVar recFdsVar k i : T_i := fun i => by
    obtain ⟨T_i, h1, h2, h3, h4⟩ := (hidxRes i).choose_spec.choose_spec
    exact ⟨h1, h2, h3, T_i, ctxEquiv_toRight hEq_args h4⟩
  have hidxMapT : indices'.mapM GenTerm.toTerm? = some (List.ofFn tIdx) :=
    list_mapM_toTerm?_ofFn indices' tIdx hidxLen' (fun i => (hidxSpec i).2.1)
  have hbodyCl : (OpenTermH.apps (.free (syn.genSorts ih.target).motiveId) (indices' ++ [fx])).ClosedAt 0 :=
    openTerm_closedAt_apps (by simp [OpenTermH.ClosedAt]) (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact (hidxSpec ⟨i, by dsimp only [targetSort, ι] at hidxLen' ⊢; omega⟩).1
      · simp only [List.mem_singleton] at hx; subst hx; exact hfxCl)
  let tFx := (ih.args.map fun p => Term.free p.1).foldl Term.app (.free (gc.fields[ih.field]).1)
  have hbodyToT : GenTerm.toTerm? (OpenTermH.apps (.free (syn.genSorts ih.target).motiveId) (indices' ++ [fx])) =
      some ((List.ofFn tIdx ++ [tFx]).foldl Term.app (.free (syn.genSorts ih.target).motiveId)) := by
    apply genTerm_toTerm?_apps rfl
    rw [list_mapM_append_iff]
    refine ⟨List.ofFn tIdx, [tFx], hidxMapT, ?_, rfl⟩
    rw [List.mapM_cons, hfxTerm, List.mapM_nil]; rfl
  have hbodyRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_args))
      (localMapT pref_args (n_ctx + arity + recArity))
      ((List.ofFn tIdx ++ [tFx]).foldl Term.app (.free (syn.genSorts ih.target).motiveId))
      ((((msVar targetSort).wkN recArity).apps eIdx).app ((Expr.var ihFieldVar).applyBound recArity)) := by
    rw [List.foldl_append]
    have h1 := reads_apps_fin (ts := List.ofFn tIdx) (es := eIdx) (by simp) hmotRd (fun i => by
      rw [List.getElem_ofFn]; exact (hidxSpec i).2.2.1)
    exact .app h1 hfxRd
  have hIhBodyConv : E₁[Γ_tgt ++ pubFields ++ allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k] ⊢
      ((((msVar targetSort).wkN recArity).apps eIdx).app ((Expr.var ihFieldVar).applyBound recArity)) ≡
      ((((msVar targetSort).wkN recArity).apps (allIhArgIndices E₁ .here rLs psVar sSort c fdsVar recFdsVar k)).app
        ((Expr.var ihFieldVar).applyBound recArity)) : .sort uIhBody := by
    have hsnocL : ((((msVar targetSort).wkN recArity).apps eIdx).app ((Expr.var ihFieldVar).applyBound recArity)) =
        ((msVar targetSort).wkN recArity).apps (Fin.snoc eIdx ((Expr.var ihFieldVar).applyBound recArity)) := by
      rw [Expr.apps_last]; simp [Fin.snoc_last, Fin.snoc_castSucc]
    have hsnocR : ((((msVar targetSort).wkN recArity).apps (allIhArgIndices E₁ .here rLs psVar sSort c fdsVar recFdsVar k)).app
          ((Expr.var ihFieldVar).applyBound recArity)) =
        ((msVar targetSort).wkN recArity).apps
          (Fin.snoc (allIhArgIndices E₁ .here rLs psVar sSort c fdsVar recFdsVar k) ((Expr.var ihFieldVar).applyBound recArity)) := by
      rw [Expr.apps_last]; simp [Fin.snoc_last, Fin.snoc_castSucc]
    obtain ⟨_, _, _, hfxTy, _⟩ := Defeq.app_inv hIhBodyTy
    rw [hsnocL, hsnocR]
    rw [hsnocR] at hIhBodyTy
    refine apps_congr_of_typed hE₁ hTgtArgsWF hIhBodyTy (fun i => ?_)
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last]
      exact ⟨_, hfxTy⟩
    | cast i' =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact (hidxSpec i').2.2.2
  obtain ⟨tIh, htIh, hrdIh⟩ := htr_args.bindRaw (isLam := false) hbodyCl hbodyToT hbodyRd
  have hihCl : (OpenTermH.bindRaw false args'
      (OpenTermH.apps (.free (syn.genSorts ih.target).motiveId) (indices' ++ [fx]))).ClosedAt 0 :=
    openTerm_closedAt_bindRaw htr_args.closedAt hbodyCl
  have hihConv : E₁[Γ_tgt ++ pubFields] ⊢ Δ_args.pi
      ((((msVar targetSort).wkN recArity).apps eIdx).app ((Expr.var ihFieldVar).applyBound recArity)) ≡
      (allIhType E₁ .here rLs psBase msBase sSort c (publicIhCoreIdx dec sSort c k)).subst fieldPermSubst typ := by
    rw [hpubEq]
    have hEq_args_same : CtxEquiv E₁ ((Γ_tgt ++ pubFields) ++ Δ_args)
        ((Γ_tgt ++ pubFields) ++ allIhArgTele E₁ .here rLs psVar sSort c fdsVar recFdsVar k) :=
      ctxEquiv_trans
        (ctxEquiv_symm (ctxEquiv_append_same_right hEq_f (ctxEquiv_wf_left hEq_args hTgtArgsWF)))
        hEq_args
    have hWF_args_same : E₁[(Γ_tgt ++ pubFields) ++ Δ_args] ⊢ ok :=
      ctxEquiv_wf_left hEq_args_same hTgtArgsWF
    have hBodyLeft : E₁[(Γ_tgt ++ pubFields) ++ Δ_args] ⊢
        ((((msVar targetSort).wkN recArity).apps eIdx).app ((Expr.var ihFieldVar).applyBound recArity)) ≡
        ((((msVar targetSort).wkN recArity).apps (allIhArgIndices E₁ .here rLs psVar sSort c fdsVar recFdsVar k)).app
          ((Expr.var ihFieldVar).applyBound recArity)) typ :=
      ctxEquiv_typeEq_toLeft hEq_args_same (TypeEqR.ofDefEq hIhBodyConv)
    exact ctxEquiv_pi_congr hEq_args_same hWF_args_same hBodyLeft
  exact ⟨tIh, _, hihCl, htIh, by simpa only [pref_f, Bool.false_eq_true, ↓reduceIte] using hrdIh, hihConv⟩

/-- Restore a single IH binder inside `minor j gc` (in `Γ ++ Δ_f`), producing a reading
convertible to `pubBaseIh k` (`(allIhType ... k).subst fieldPermSubst`). -/
theorem restore_minor_ih (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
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
    (hmot_le : (blockSig P b syn bev).motivesEnd ≤ n_ctx)
    (hndPref : pref.Nodup)
    (hprefPM : ∃ rest, pref = syn.genP.map Prod.fst ++
      (List.ofFn fun j' : Fin (memberCountT b syn.registry) => (syn.genSorts j').motiveId) ++ rest)
    (hfresh : ∀ x ∈ gc.fields, x.1 ∉ pref)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    {Δ_f : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length
      n_ctx (n_ctx + (blockSig P b syn bev).allCtorArity sSort c)}
    (hEq_f : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) (Γ ++ Δ_f)
      (Γ_tgt ++ Ctx.substN (fun q : Fin (blockSig P b syn bev).nparams =>
          (Expr.var (Fin.castLE (by dsimp [blockSig, IndSig.motivesEnd] at hmot_le ⊢; omega) q) :
            Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx))
        ((blockSig P b syn bev).allCtorArity sSort c)
        (((blockDecor P b syn bev).srcFields sSort c){recLs P b syn bev hlay})))
    (hΓ_tgt : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢ ok)
    (hΓfWF : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ ++ Δ_f] ⊢ ok)
    (hpsBase : ∀ q : Fin (blockSig P b syn bev).nparams,
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        Expr.var ⟨q.val, by have hq := q.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq hmot_le; omega⟩ :
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.paramType
          (recLs P b syn bev hlay)
          (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq' hmot_le; omega⟩) q)
    (hmsBase : ∀ t : (blockSig P b syn bev).SortIdx,
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        Expr.var ⟨(blockSig P b syn bev).nparams + (fromSortIdx b.types.length syn.registry.length t).val,
          by have := (fromSortIdx b.types.length syn.registry.length t).isLt
             dsimp [blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ⊢; omega⟩ :
        (P.E.snoc (.inductive (blockOf P b syn bev))).allMotiveType .here
          (recLs P b syn bev hlay)
          (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq' hmot_le; omega⟩)
          (recL P b syn bev hlay) t)
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c))
    (hih_lt : k.val < gc.ihs.length)
    (hfresh_args : ∀ x ∈ (gc.ihs[k.val]'hih_lt).args, x.1 ∉ pref)
    (ihRest : GenTerm)
    (hihRest :
      let ih := gc.ihs[k.val]'hih_lt
      restoreExprT syn.genP (restoreMaps b syn ctorNames).template (restoreMaps b syn ctorNames).recName
        (OpenTermH.bindRaw false ih.args
          (OpenTermH.apps (.free (syn.genSorts ih.target).motiveId)
            (ih.indices ++ [OpenTermH.apps (.free (gc.fields[ih.field]).1) (OpenTermH.vars ih.args)]))) = some ihRest) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let arity := ι.allCtorArity sSort c
    let psBase : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq hmot_le; omega⟩
    let msBase : ι.SortIdx → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun t => .var ⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length t).val,
        by have := (fromSortIdx b.types.length syn.registry.length t).isLt
           dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ⊢; omega⟩
    let pubFields : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx (n_ctx + arity) :=
      Ctx.substN psBase arity ((dec.srcFields sSort c){rLs})
    let fieldPermSubst : Subst (P.ζ.snoc (.inductive ι)) syn.recUniverses.length
        (n_ctx + ι.allCtorNfields sSort c + ι.allCtorNrecFields sSort c) (n_ctx + arity) :=
      fun v =>
        if hlt : v.val < n_ctx then .var ⟨v.val, by omega⟩
        else
          let pos : Fin arity := ⟨v.val - n_ctx, by dsimp [arity, IndSig.allCtorArity]; omega⟩
          .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean pos).val,
            by have hlt' := ((dec.ctorPerm sSort c).toLean pos).isLt; dsimp [arity, ι] at hlt' ⊢; omega⟩
    ∃ (tA : Term) (A' : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity)),
      ihRest.ClosedAt 0 ∧
      GenTerm.toTerm? ihRest = some tA ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f))
        (localMapT (pref ++ fields'.map Prod.fst) (n_ctx + arity)) tA A' ∧
      (E₁[Γ_tgt ++ pubFields] ⊢ A' ≡
        (allIhType E₁ .here rLs psBase msBase sSort c (publicIhCoreIdx dec sSort c k)).subst fieldPermSubst typ) :=
  restore_minor_ih_parts P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest hlen
    hmot_le hndPref hprefPM hfresh hEq_f hΓ_tgt hΓfWF hpsBase hmsBase k hih_lt hfresh_args ihRest
    hihRest

private theorem publicCaseType_eq_publicCtorApp {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    let arity := ι.allCtorArity t c
    let nIhs := ι.allCtorNIhs t c
    let p := d.ctorPerm t c
    let ps' : Fin ι.nparams → Expr ζ ℓ (n + arity + nIhs) := fun q => ((ps q).wkN arity).wkN nIhs
    let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (n + arity + nIhs) := fun f =>
      .var ⟨n + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (n + arity + nIhs) := fun r =>
      .var ⟨n + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
        by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
    publicCaseType E η ls ps ms d t c =
      (publicCaseTele E η ls ps ms d t c).pi
        ((((ms t).wkN arity).wkN nIhs).apps (fun i => E.allTargetIndex η ls ps' t c fds i) |>.app
          (publicCtorApp E η ls ps' t c fds recFds)) := by
  cases t <;> rfl

start_proof restore_minor_term_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    {n_ctx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx)
    (hmot_le : (blockSig P b syn bev).motivesEnd ≤ n_ctx)
    (hndPref : pref.Nodup)
    (hprefPM : ∃ rest, pref = syn.genP.map Prod.fst ++
      (List.ofFn fun j' : Fin (memberCountT b syn.registry) => (syn.genSorts j').motiveId) ++ rest)
    (hfresh : ∀ x ∈ gc.fields, x.1 ∉ pref)
    (hfresh_ih : ∀ ih ∈ gc.ihs, ih.ihId ∉ pref ∧ ∀ x ∈ ih.args, x.1 ∉ pref)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hpsBase : ∀ q : Fin (blockSig P b syn bev).nparams,
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        Expr.var ⟨q.val, by have hq := q.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq hmot_le; omega⟩ :
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.paramType
          (recLs P b syn bev hlay)
          (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq' hmot_le; omega⟩) q)
    (hmsBase : ∀ t : (blockSig P b syn bev).SortIdx,
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        Expr.var ⟨(blockSig P b syn bev).nparams + (fromSortIdx b.types.length syn.registry.length t).val,
          by have := (fromSortIdx b.types.length syn.registry.length t).isLt
             dsimp [blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ⊢; omega⟩ :
        (P.E.snoc (.inductive (blockOf P b syn bev))).allMotiveType .here
          (recLs P b syn bev hlay)
          (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq' hmot_le; omega⟩)
          (recL P b syn bev hlay) t)
    (minRest : GenTerm)
    (hrest :
      let blockLs := syn.universes.map ULevel.param
      let j := fromSortIdx b.types.length syn.registry.length sSort
      let cv := OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
      let target := OpenTermH.apps (.free (syn.genSorts j).motiveId) (gc.resultIndices ++ [cv])
      let hs := gc.ihs.map fun h =>
        (h.ihId, OpenTermH.bindRaw false h.args
          (OpenTermH.apps (.free (syn.genSorts h.target).motiveId)
            (h.indices ++ [OpenTermH.apps (.free (gc.fields[h.field]).1) (OpenTermH.vars h.args)])))
      restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName
        (OpenTermH.bindRaw false (gc.fields ++ hs) target) = some minRest) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let psBase : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq hmot_le; omega⟩
    let msBase : ι.SortIdx → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun t => .var ⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length t).val,
        by have := (fromSortIdx b.types.length syn.registry.length t).isLt
           dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ⊢; omega⟩
    ∃ (t_min : Term) (e_min : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx),
      minRest.ClosedAt 0 ∧
      GenTerm.toTerm? minRest = some t_min ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx) t_min e_min ∧
      (E₁[Γ_tgt] ⊢ e_min ≡ publicCaseType E₁ .here rLs psBase msBase dec sSort c typ) := by
  intro I E₁ ρ₁ dec ι rLs hnd_rec psBase msBase
  let M := restoreMaps b syn ctorNames
  let blockLs := syn.universes.map ULevel.param
  let j := fromSortIdx b.types.length syn.registry.length sSort
  let c_exp := toExpCtorIdx P b syn bev sSort c
  let arity := ι.allCtorArity sSort c
  let nIhs := ι.allCtorNIhs sSort c
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hΓ_tgt : E₁[Γ_tgt] ⊢ ok := ctxEquiv_wf_right hEq hΓ
  have hnp_le : bev.fe.np ≤ n_ctx := by
    dsimp [blockSig, IndSig.motivesEnd] at hmot_le; omega
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  have hprefP : ∃ rest, pref = syn.genP.map Prod.fst ++ rest := by
    obtain ⟨rest, hrestP⟩ := hprefPM
    exact ⟨_, by simpa [List.append_assoc] using hrestP⟩
  have hSubP : E₁[Γ_tgt] ⊢ (fun q : Fin bev.fe.np => .var (Fin.castLE hnp_le q)) ⊣ (E₁.get .here).block.params{rLs} :=
    params_substWF hpsBase
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  have hgcMem : gc ∈ (syn.genSorts j).ctors := List.mem_of_getElem? hgc
  have hCtorNd := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1 j gc hgcMem
  obtain ⟨⟨hfl0, _⟩, ⟨hriLen, _⟩, ⟨hihLen0, _⟩⟩ := genCtor_reads_spec P b syn bev hlay j c_exp gc hgc
  have hnf : arity = (bev.ctor j c_exp).nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
  have hIhsLen : gc.ihs.length = nIhs := by
    have h1 : nIhs = (bev.ctor j c_exp).recFields.length := by
      cases sSort <;> rfl
    omega
  -- 1. Decompose `hrest` across `bindRaw`, `fields ++ hs`, `target`, and each IH binder:
  let cv := OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
  let target := OpenTermH.apps (.free (syn.genSorts j).motiveId) (gc.resultIndices ++ [cv])
  let hs := gc.ihs.map fun h =>
    (h.ihId, OpenTermH.bindRaw false h.args
      (OpenTermH.apps (.free (syn.genSorts h.target).motiveId)
        (h.indices ++ [OpenTermH.apps (.free (gc.fields[h.field]).1) (OpenTermH.vars h.args)])))
  have hrest' : restoreExprT syn.genP M.template M.recName (OpenTermH.bindRaw false (gc.fields ++ hs) target) = some minRest := hrest
  rw [restoreExprT_bindRaw syn.genP M.template M.recName (restoreMaps_template_props P b syn bev ctorNames) false] at hrest'
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest'
  obtain ⟨fhs', hfhs', target', htarget', rfl⟩ := hrest'
  rw [list_mapM_append_iff] at hfhs'
  obtain ⟨fields', hs', hfields_rest, hhs_rest, rfl⟩ := hfhs'
  have hfNames : fields'.map Prod.fst = gc.fields.map Prod.fst := by
    obtain ⟨hml, hget⟩ := list_mapM_getElem hfields_rest
    apply List.ext_getElem (by simp [hml])
    intro i hi1 hi2
    simp only [List.getElem_map]
    have hg := hget i (by simpa using hi2) (by simpa using hi1)
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨_, _, hEqP⟩ := hg
    have hEqP' : (fields'[i]'(by simpa using hi1)).1 = (gc.fields[i]'(by simpa using hi2)).1 := by
      simpa using congrArg Prod.fst hEqP.symm
    exact hEqP'
  have hhsNames : hs'.map Prod.fst = gc.ihs.map GenIHT.ihId := by
    obtain ⟨hml, hget⟩ := list_mapM_getElem hhs_rest
    apply List.ext_getElem (by simp [← hml, hs])
    intro i hi1 hi2
    simp only [List.getElem_map]
    have hg := hget i (by simp [hs] at hi2 ⊢; exact hi2) (by simpa using hi1)
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨_, _, hEqP⟩ := hg
    have h1 : (hs'[i]'(by simpa using hi1)).1 = (hs[i]'(by simp [hs] at hi2 ⊢; exact hi2)).1 := by
      simpa using congrArg Prod.fst hEqP.symm
    simpa [hs] using h1
  clear * - hctorRows hgc hlen hndPref hprefPM hfresh hfresh_ih hEq hΓ hpsBase hmsBase hE₁ hB hΓ_tgt hnp_le hPlen hprefP hSubP
    hCtorNd hfl0 hnf hIhsLen fields' hs' hfields_rest hhs_rest target' htarget' hfNames hhsNames

resume_proof restore_minor_term_parts := by
  -- Decompose `htarget'`:
  rw [restoreExprT_apps_of_head syn.genP M.template M.recName (hd := .free (syn.genSorts j).motiveId)
    rfl (fun _ _ h => by cases h) (restoreExprT_free syn.genP M.template M.recName _)] at htarget'
  simp only [Option.map_eq_some_iff] at htarget'
  obtain ⟨tgtArgs', htgtArgs', rfl⟩ := htarget'
  rw [list_mapM_append_iff] at htgtArgs'
  obtain ⟨resIdx', cvList', hresIdx_rest, hcvList', rfl⟩ := htgtArgs'
  simp only [List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hcvList'
  obtain ⟨cv', hcv_rest, _, hnil, rfl⟩ := hcvList'
  cases hnil
  -- 2. Restore constructor fields `fields'` -> `Δ_f`:
  obtain ⟨Δ_f, htr_f, hEq_f⟩ := restore_ctor_fields_tele P b syn bev hlay ctorNames sSort c gc hgc
    fields' hfields_rest hlen hnp_le hprefP hfresh hEq hΓ hSubP
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay sSort c
  have hCaseTeleWF : TeleWF E₁ (fun _ => True) Γ_tgt (publicCaseTele E₁ .here rLs psBase msBase dec sSort c) :=
    publicCaseTele_wf hB dec sSort c hrfe hΓ_tgt hpsBase hmsBase
  have hCaseCtxWF : E₁[Γ_tgt ++ publicCaseTele E₁ .here rLs psBase msBase dec sSort c] ⊢ ok :=
    hCaseTeleWF.appendCtxWF hΓ_tgt
  let pubFields : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx (n_ctx + arity) :=
    Ctx.substN psBase arity ((dec.srcFields sSort c){rLs})
  let fieldPermSubst : Subst (P.ζ.snoc (.inductive ι)) syn.recUniverses.length
      (n_ctx + ι.allCtorNfields sSort c + ι.allCtorNrecFields sSort c) (n_ctx + arity) :=
    fun v =>
      if hlt : v.val < n_ctx then .var ⟨v.val, by omega⟩
      else
        let pos : Fin arity := ⟨v.val - n_ctx, by dsimp [arity, IndSig.allCtorArity]; omega⟩
        .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean pos).val,
          by have hlt' := ((dec.ctorPerm sSort c).toLean pos).isLt; dsimp [arity, ι] at hlt' ⊢; omega⟩
  let pubBaseIh : Fin nIhs → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity) := fun k =>
    (allIhType E₁ .here rLs psBase msBase sSort c (publicIhCoreIdx dec sSort c k)).subst fieldPermSubst
  have hTgtIhsWF : E₁[(Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh] ⊢ ok := by
    simpa only [publicCaseTele, Tele.append_assoc] using hCaseCtxWF
  have hTgtFieldsWF : E₁[Γ_tgt ++ pubFields] ⊢ ok := ctxWF_prefix_rb hTgtIhsWF
  have hΓfWF : E₁[Γ ++ Δ_f] ⊢ ok := ctxEquiv_wf_left hEq_f hTgtFieldsWF
  -- Helper: lookup `motiveId` in any nodup prefix extending `pref`:
  have hprefM : ∀ (j' : Fin (memberCountT b syn.registry)),
      pref[ι.nparams + j'.val]'(by
        have hj' := j'.isLt; dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at hmot_le hj' ⊢; omega) =
        (syn.genSorts j').motiveId := by
    intro j'
    obtain ⟨rest, hrestP⟩ := hprefPM
    have hnp : ι.nparams = bev.fe.np := rfl
    have hidx1 : (syn.genP.map Prod.fst).length ≤ ι.nparams + j'.val := by rw [hPlen, hnp]; exact Nat.le_add_right _ _
    have hidx2 : ι.nparams + j'.val - (syn.genP.map Prod.fst).length < (List.ofFn fun j'' : Fin (memberCountT b syn.registry) => (syn.genSorts j'').motiveId).length := by
      simp [hPlen, hnp]
    simp only [hrestP, List.append_assoc]
    rw [List.getElem_append_right hidx1, List.getElem_append_left hidx2, List.getElem_ofFn]
    congr 2; apply Fin.ext; dsimp only; rw [hPlen, hnp]; omega
  clear * - hctorRows hgc hlen hndPref hprefPM hfresh hfresh_ih hEq hpsBase hmsBase hE₁ hB hΓ_tgt hnp_le hPlen hprefP hSubP
    hCtorNd hfl0 hnf hIhsLen fields' hs' hfields_rest hhs_rest resIdx' hresIdx_rest cv' hcv_rest
    Δ_f htr_f hEq_f hrfe hCaseCtxWF hTgtIhsWF hTgtFieldsWF hΓfWF hprefM hfNames hhsNames

resume_proof restore_minor_term_parts := by
  -- 3. Restore IH binders `hs'` -> `Δ_ihs` using `teleReads_ofTypes_ctxEquiv_wk`:
  let pref_f := pref ++ fields'.map Prod.fst
  have hlen_f : pref_f.length = n_ctx + arity := by
    simp only [pref_f, List.length_append, hlen, hfNames, List.length_map, hfl0, hnf]
  have hndF : (gc.fields.map Prod.fst ++ gc.ihs.map GenIHT.ihId).Nodup := by
    have hsub1 : (gc.ihs.map GenIHT.ihId).Sublist (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) := by
      clear * -; induction gc.ihs with
      | nil => exact .slnil
      | cons h ihs ih =>
        simp only [List.map_cons, List.flatMap_cons]
        have h1 : [h.ihId].Sublist (h.args.map Prod.fst ++ [h.ihId]) := List.sublist_append_right _ _
        simpa using h1.append ih
    have hsub2 : (gc.fields.map Prod.fst ++ gc.ihs.map GenIHT.ihId).Sublist
        (gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])) :=
      List.Sublist.append_left hsub1 _
    have hsub3 : (gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])).Sublist
        (syn.genP.map Prod.fst ++ (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
          gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])) := by
      simpa only [List.append_assoc] using List.sublist_append_right
        (syn.genP.map Prod.fst ++ (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) ++
          ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId)) _
    exact hCtorNd.sublist (hsub2.trans hsub3)
  have hndAll_ih : (pref_f ++ hs'.map Prod.fst).Nodup := by
    simp only [pref_f, hfNames, hhsNames, List.append_assoc]
    rw [List.nodup_append]
    refine ⟨hndPref, hndF, fun x hx1 y hy2 hxy => by
      subst hxy
      rcases List.mem_append.mp hy2 with hy2 | hy2
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy2; exact hfresh p hp hx1
      · obtain ⟨ih, hih, rfl⟩ := List.mem_map.mp hy2; exact (hfresh_ih ih hih).1 hx1⟩
  have hhsLen' : hs'.length = nIhs := by
    have ⟨hml, _⟩ := list_mapM_getElem hhs_rest
    rw [← hml, List.length_map, hIhsLen]
  have hbase_ih : ∀ k : Fin nIhs,
      ∃ (tA : Term) (A' : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity)),
        (hs'[k.val]'(by omega)).2.ClosedAt 0 ∧
        GenTerm.toTerm? (hs'[k.val]'(by omega)).2 = some tA ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f)) (localMapT pref_f (n_ctx + arity)) tA A' ∧
        (E₁[Γ_tgt ++ pubFields] ⊢ A' ≡ pubBaseIh k typ) := by
    intro k
    have hih_lt : k.val < gc.ihs.length := by omega
    have hhsGet := (list_mapM_getElem hhs_rest).2 k.val (by simp [hs, hih_lt]) (by omega)
    simp only [hs, List.getElem_map, Option.map_eq_some_iff] at hhsGet
    obtain ⟨ihRest, hihRest, hpairEq⟩ := hhsGet
    have hhs2 : (hs'[k.val]'(by omega)).2 = ihRest := by
      simpa using congrArg Prod.snd hpairEq.symm
    rw [hhs2]
    exact restore_minor_ih P b syn bev hlay ctorNames sSort c gc hgc fields' hfields_rest
      hlen hmot_le hndPref hprefPM hfresh hEq_f hΓ_tgt hΓfWF hpsBase hmsBase k hih_lt
      (hfresh_ih _ (List.getElem_mem hih_lt)).2 ihRest hihRest
  obtain ⟨Δ_ihs, htr_ihs, hEq_case⟩ :=
    teleReads_ofTypes_ctxEquiv_wk hE₁ hlen_f hhsLen' hndAll_ih hEq_f hΓfWF hTgtIhsWF hbase_ih
  clear * - hctorRows hgc hlen hnp_le hPlen hprefP hSubP hEq hpsBase hmsBase hE₁ hB hΓ_tgt hrfe hfl0 hnf
    fields' hs' hfields_rest resIdx' hresIdx_rest cv' hcv_rest Δ_f htr_f hCaseCtxWF hTgtIhsWF hTgtFieldsWF hprefM hfNames
    hlen_f hndAll_ih hhsLen' Δ_ihs htr_ihs hEq_case

resume_proof restore_minor_term_parts := by
  -- 4. Restore `target'` (`resIdx'` and `cv'`) in `Γ ++ Δ_f ++ Δ_ihs`:
  let pref_case := pref_f ++ hs'.map Prod.fst
  have hlen_case : pref_case.length = n_ctx + arity + nIhs := by
    simp only [pref_case, List.length_append, List.length_map, hlen_f, hhsLen']
  have hCaseΓWF : E₁[Γ ++ Δ_f ++ Δ_ihs] ⊢ ok := ctxEquiv_wf_left hEq_case hTgtIhsWF
  let subPubCase : Subst (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.nparams + arity) (n_ctx + arity + nIhs) :=
    fun v =>
      if hv : v.val < ι.nparams then
        .var ⟨v.val, by have hnp : ι.nparams = bev.fe.np := rfl; omega⟩
      else
        .var ⟨n_ctx + (v.val - ι.nparams), by have _hlt := v.isLt; have _hnp : ι.nparams = bev.fe.np := rfl; omega⟩
  have hSubPubCase : E₁[(Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh] ⊢ subPubCase ⊣
      ((E₁.get .here).block.params{rLs} ++ (dec.srcFields sSort c){rLs}) := by
    have hSubFields : E₁[Γ_tgt ++ pubFields] ⊢
        (fun v : Var (ι.nparams + arity) =>
          if hv : v.val < ι.nparams then .var ⟨v.val, by have hnp : ι.nparams = bev.fe.np := rfl; omega⟩
          else .var ⟨n_ctx + (v.val - ι.nparams), by have _hlt := v.isLt; have _hnp : ι.nparams = bev.fe.np := rfl; omega⟩) ⊣
        ((E₁.get .here).block.params{rLs} ++ (dec.srcFields sSort c){rLs}) := by
      have h1 := substWF_liftN_rb hSubP hTgtFieldsWF
      convert h1 using 1
      · rfl
      · funext v
        by_cases hv : v.val < ι.nparams
        · have hv' : v = Fin.castAdd arity ⟨v.val, hv⟩ := Fin.ext rfl
          rw [hv', Subst.liftN_castAdd]
          simp [hv, Expr.wkN_eq_rename, Ren.wkN]
        · have hv' : v = Fin.natAdd ι.nparams ⟨v.val - ι.nparams, by have := v.isLt; omega⟩ := Fin.ext (by simp; omega)
          rw [hv', Subst.liftN_var]
          simp only [Fin.val_natAdd, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceDIte]
          congr 1; ext; simp only [Fin.val_natAdd]; omega
    intro v
    have h1 := (hSubFields v).wkN (Δ := Ctx.ofTypes pubBaseIh)
    have hwkEq : (Expr.subst (fun w : Var (ι.nparams + arity) =>
          if h : w.val < ι.nparams then .var ⟨w.val, by have hnp : ι.nparams = bev.fe.np := rfl; omega⟩
          else .var ⟨n_ctx + (w.val - ι.nparams), by have _hlt := w.isLt; have _hnp : ι.nparams = bev.fe.np := rfl; omega⟩)
        (((E₁.get .here).block.params{rLs} ++ (dec.srcFields sSort c){rLs}).get v)).wkN nIhs =
        (((E₁.get .here).block.params{rLs} ++ (dec.srcFields sSort c){rLs}).get v).subst subPubCase := by
      rw [Expr.wkN_eq_rename, Expr.subst_rename]
      congr 1; funext w; dsimp only [Subst.rename, subPubCase]
      split <;> simp [Ren.wkN]
    rw [hwkEq] at h1
    have hvEq : (if hv : v.val < ι.nparams then (Expr.var ⟨v.val, by have hnp : ι.nparams = bev.fe.np := rfl; omega⟩ : Expr _ _ (n_ctx + arity))
          else .var ⟨n_ctx + (v.val - ι.nparams), by have hlt := v.isLt; have _hnp : ι.nparams = bev.fe.np := rfl; dsimp only [arity, ι] at hlt ⊢; omega⟩).wkN nIhs =
        subPubCase v := by
      dsimp only [subPubCase]; split <;> simp [Expr.wkN_eq_rename, Ren.wkN]
    rwa [hvEq] at h1
  have hEq_case_pub : CtxEquiv E₁ (Γ ++ Δ_f ++ Δ_ihs) ((Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh) := hEq_case
  have hprefP_case : ∀ q : Fin bev.fe.np,
      pref_case[q.val]'(by rw [hlen_case]; omega) = (syn.genP[q.val]'(by rw [bev.reads.2.2.2.2.2.2.1.1]; exact q.isLt)).1 := by
    intro q
    obtain ⟨rest, hrestP⟩ := hprefP
    have hqLt1 : q.val < pref_f.length := by rw [hlen_f]; omega
    have hqLt2 : q.val < pref.length := by rw [hlen]; omega
    have hqLt3 : q.val < (syn.genP.map Prod.fst).length := by rw [hPlen]; exact q.isLt
    simp only [pref_case]
    rw [List.getElem_append_left hqLt1]
    simp only [pref_f]
    rw [List.getElem_append_left hqLt2]
    simp only [hrestP]
    rw [List.getElem_append_left hqLt3, List.getElem_map]
  have hprefF_case : ∀ f : Fin arity,
      pref_case[n_ctx + f.val]'(by rw [hlen_case]; omega) =
        (gc.fields[f.val]'(by rw [hfl0, ← hnf]; exact f.isLt)).1 := by
    intro f
    have hfLt1 : n_ctx + f.val < pref_f.length := by rw [hlen_f]; omega
    simp only [pref_case]
    rw [List.getElem_append_left hfLt1]
    simp only [pref_f]
    rw [List.getElem_append_right (by rw [hlen]; omega)]
    simp only [hlen, hfNames, List.getElem_map, Nat.add_sub_cancel_left]
  obtain ⟨hresIdxLen, hresIdxRes⟩ := restore_result_indices P b syn bev hlay ctorNames sSort c gc hgc
    fields' hfields_rest resIdx' hresIdx_rest hlen_case hndAll_ih hnp_le (by dsimp only [arity, ι]; omega)
    hprefP_case hprefF_case hEq_case_pub hCaseΓWF hSubPubCase
  obtain ⟨g_cv, t_cv, e_cv, T_cv, hrest_cv, hcvCl, ht_cv, hrd_cv, hconv_cv⟩ :=
    restore_ctor_term P b syn bev hlay ctorNames hctorRows sSort c gc hgc
      hlen_case hndAll_ih hnp_le (by dsimp only [arity, ι]; omega) hprefP_case hprefF_case hEq_case_pub hCaseΓWF hSubPubCase
  have hcvEq : cv' = g_cv := Option.some.inj (hcv_rest.symm.trans hrest_cv)
  subst hcvEq
  -- Read motive `.free (syn.genSorts j).motiveId` in `Γ ++ Δ_f ++ Δ_ihs`:
  have hmotCaseRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_ihs))
      (localMapT pref_case (n_ctx + arity + nIhs))
      (.free (syn.genSorts j).motiveId) (((msBase sSort).wkN arity).wkN nIhs) := by
    let vMot : Var (n_ctx + arity + nIhs) :=
      ⟨ι.nparams + j.val, by
        have := j.isLt; dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ⊢; omega⟩
    have hlm := localMapT_getElem_nodup hndAll_ih hlen_case vMot
    have hget : pref_case[vMot.val]'(by rw [hlen_case]; exact vMot.isLt) = (syn.genSorts j).motiveId := by
      have hvLt1 : vMot.val < pref.length := by
        rw [hlen]; have := j.isLt; dsimp [vMot, ι, blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ⊢; omega
      have hvLt2 : vMot.val < pref_f.length := by rw [hlen_f]; omega
      simp only [pref_case]
      rw [List.getElem_append_left hvLt2]
      simp only [pref_f]
      rw [List.getElem_append_left hvLt1]
      exact hprefM j
    rw [hget] at hlm
    have hvEq : ((msBase sSort).wkN arity).wkN nIhs = .var vMot := by
      simp only [msBase, Expr.wkN_eq_rename, Expr.rename.var, Ren.wkN]; rfl
    rw [hvEq]
    exact .free hlm
  clear * - hE₁ hB hΓ_tgt hrfe hEq hpsBase hmsBase hCaseCtxWF hTgtIhsWF Δ_f htr_f Δ_ihs htr_ihs hEq_case hEq_case_pub
    fields' hs' resIdx' cv' hresIdxLen hresIdxRes t_cv e_cv hcvCl ht_cv hrd_cv hconv_cv hmotCaseRd

finish_proof restore_minor_term_parts := by
  -- Assemble `target'` reading and convert to `publicCaseType`'s return type:
  let psCase : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity + nIhs) :=
    fun q => ((psBase q).wkN arity).wkN nIhs
  let fdsCase : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity + nIhs) :=
    fun f => .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
      by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
  let recFdsCase : Fin (ι.allCtorNrecFields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity + nIhs) :=
    fun r => .var ⟨n_ctx + ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
      by have hlt := ((dec.ctorPerm sSort c).toLean ⟨ι.allCtorNfields sSort c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
  have hpsCaseEq : (fun q : Fin ι.nparams => (Expr.var ⟨q.val, by have := q.isLt; dsimp [ι, blockSig] at *; omega⟩ :
      Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity + nIhs))) = psCase := by
    funext q; simp [psCase, psBase, Expr.wkN_eq_rename, Ren.wkN]
  let tRes : Fin (ι.allNindices sSort) → Term := fun i => (hresIdxRes i).choose
  let eRes : Fin (ι.allNindices sSort) → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (n_ctx + arity + nIhs) :=
    fun i => (hresIdxRes i).choose_spec.choose
  have hresSpec : ∀ i : Fin (ι.allNindices sSort),
      (resIdx'[i.val]'(by have hi := i.isLt; dsimp only [ι] at hresIdxLen hi ⊢; omega)).ClosedAt 0 ∧
      GenTerm.toTerm? (resIdx'[i.val]'(by have hi := i.isLt; dsimp only [ι] at hresIdxLen hi ⊢; omega)) = some (tRes i) ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_ihs))
        (localMapT pref_case (n_ctx + arity + nIhs)) (tRes i) (eRes i) ∧
      ∃ T_i, E₁[(Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh] ⊢
        eRes i ≡ E₁.allTargetIndex .here rLs psCase sSort c fdsCase i : T_i := fun i => by
    obtain ⟨T_i, h1, h2, h3, h4⟩ := (hresIdxRes i).choose_spec.choose_spec
    have h4' : E₁[(Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh] ⊢
        eRes i ≡ E₁.allTargetIndex .here rLs psCase sSort c fdsCase i : T_i := by
      convert h4 using 2
      funext q; simp [psCase, psBase, Expr.wkN_eq_rename, Ren.wkN]
    exact ⟨h1, h2, h3, T_i, h4'⟩
  have hresMapT : resIdx'.mapM GenTerm.toTerm? = some (List.ofFn tRes) :=
    list_mapM_toTerm?_ofFn resIdx' tRes hresIdxLen (fun i => (hresSpec i).2.1)
  have htgtCl : (OpenTermH.apps (.free (syn.genSorts j).motiveId) (resIdx' ++ [cv'])).ClosedAt 0 :=
    openTerm_closedAt_apps (by simp [OpenTermH.ClosedAt]) (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact (hresSpec ⟨i, by dsimp only [ι] at hresIdxLen ⊢; omega⟩).1
      · simp only [List.mem_singleton] at hx; subst hx; exact hcvCl)
  have htgtToT : GenTerm.toTerm? (OpenTermH.apps (.free (syn.genSorts j).motiveId) (resIdx' ++ [cv'])) =
      some ((List.ofFn tRes ++ [t_cv]).foldl Term.app (.free (syn.genSorts j).motiveId)) := by
    apply genTerm_toTerm?_apps rfl
    rw [list_mapM_append_iff]
    refine ⟨List.ofFn tRes, [t_cv], hresMapT, ?_, rfl⟩
    rw [List.mapM_cons, ht_cv, List.mapM_nil]; rfl
  have htgtRd : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ Δ_f ++ Δ_ihs))
      (localMapT pref_case (n_ctx + arity + nIhs))
      ((List.ofFn tRes ++ [t_cv]).foldl Term.app (.free (syn.genSorts j).motiveId))
      (((((msBase sSort).wkN arity).wkN nIhs).apps eRes).app e_cv) := by
    rw [List.foldl_append]
    have h1 := reads_apps_fin (ts := List.ofFn tRes) (es := eRes) (by simp) hmotCaseRd (fun i => by
      rw [List.getElem_ofFn]; exact (hresSpec i).2.2.1)
    exact .app h1 hrd_cv
  -- Typing of `publicCaseType`'s return body in `(Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh`:
  obtain ⟨uCase, hCaseIsType⟩ := publicCaseType_isType hB dec sSort c hrfe hΓ_tgt hpsBase hmsBase
  rw [publicCaseType_eq_publicCtorApp] at hCaseIsType
  have ⟨uRet, hRetTy⟩ := pi_body_isType_rb (publicCaseTele E₁ .here rLs psBase msBase dec sSort c) hCaseIsType
  have hRetTy' : E₁[(Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh] ⊢
      (((((msBase sSort).wkN arity).wkN nIhs).apps (fun i => E₁.allTargetIndex .here rLs psCase sSort c fdsCase i)).app
        (publicCtorApp E₁ .here rLs psCase sSort c fdsCase recFdsCase)) : .sort uRet := by
    have hctxEq : Γ_tgt ++ publicCaseTele E₁ .here rLs psBase msBase dec sSort c =
        (Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh := by
      unfold publicCaseTele; rw [Tele.append_assoc]
    rw [hctxEq] at hRetTy
    exact hRetTy
  have htgtConv : E₁[(Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh] ⊢
      (((((msBase sSort).wkN arity).wkN nIhs).apps eRes).app e_cv) ≡
      (((((msBase sSort).wkN arity).wkN nIhs).apps (fun i => E₁.allTargetIndex .here rLs psCase sSort c fdsCase i)).app
        (publicCtorApp E₁ .here rLs psCase sSort c fdsCase recFdsCase)) : .sort uRet := by
    have hsnocL : (((((msBase sSort).wkN arity).wkN nIhs).apps eRes).app e_cv) =
        (((msBase sSort).wkN arity).wkN nIhs).apps (Fin.snoc eRes e_cv) := by
      rw [Expr.apps_last]; simp [Fin.snoc_last, Fin.snoc_castSucc]
    have hsnocR : (((((msBase sSort).wkN arity).wkN nIhs).apps (fun i => E₁.allTargetIndex .here rLs psCase sSort c fdsCase i)).app
          (publicCtorApp E₁ .here rLs psCase sSort c fdsCase recFdsCase)) =
        (((msBase sSort).wkN arity).wkN nIhs).apps
          (Fin.snoc (fun i => E₁.allTargetIndex .here rLs psCase sSort c fdsCase i)
            (publicCtorApp E₁ .here rLs psCase sSort c fdsCase recFdsCase)) := by
      rw [Expr.apps_last]; simp [Fin.snoc_last, Fin.snoc_castSucc]
    rw [hsnocL, hsnocR]
    rw [hsnocR] at hRetTy'
    refine apps_congr_of_typed hE₁ hTgtIhsWF hRetTy' (fun i => ?_)
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last]
      have hcv' : E₁[(Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh] ⊢
          e_cv ≡ publicCtorApp E₁ .here rLs psCase sSort c fdsCase recFdsCase : T_cv := by
        convert hconv_cv using 2
        funext q; simp [psCase, psBase, Expr.wkN_eq_rename, Ren.wkN]
      exact ⟨T_cv, hcv'⟩
    | cast i' =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact (hresSpec i').2.2.2
  -- 5. Wrap `fields' ++ hs'` around `target'`:
  have htr_case : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref hlen Γ (fields' ++ hs') (Δ_f ++ Δ_ihs) :=
    htr_f.append (by simpa only [pref_f] using htr_ihs)
  have htr_body : Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ ++ (Δ_f ++ Δ_ihs)))
      (localMapT (pref ++ (fields' ++ hs').map Prod.fst) (n_ctx + arity + nIhs))
      ((List.ofFn tRes ++ [t_cv]).foldl Term.app (.free (syn.genSorts j).motiveId))
      (((((msBase sSort).wkN arity).wkN nIhs).apps eRes).app e_cv) := by
    simpa only [pref_case, pref_f, List.map_append, List.append_assoc, Tele.append_assoc] using htgtRd
  obtain ⟨t_min, ht_min, hrd_min⟩ := htr_case.bindRaw (isLam := false) htgtCl htgtToT htr_body
  have hminCl : (OpenTermH.bindRaw false (fields' ++ hs')
      (OpenTermH.apps (.free (syn.genSorts j).motiveId) (resIdx' ++ [cv']))).ClosedAt 0 :=
    openTerm_closedAt_bindRaw htr_case.closedAt htgtCl
  have hEq_case' : CtxEquiv E₁ (Γ ++ (Δ_f ++ Δ_ihs)) (Γ_tgt ++ publicCaseTele E₁ .here rLs psBase msBase dec sSort c) := by
    have hL : Γ ++ Δ_f ++ Δ_ihs = Γ ++ (Δ_f ++ Δ_ihs) := Tele.append_assoc Γ Δ_f Δ_ihs
    have hR : (Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh =
        Γ_tgt ++ publicCaseTele E₁ .here rLs psBase msBase dec sSort c := by
      unfold publicCaseTele; rw [Tele.append_assoc]
    rw [hL, hR] at hEq_case_pub
    exact hEq_case_pub
  have htgtConv' : E₁[Γ_tgt ++ publicCaseTele E₁ .here rLs psBase msBase dec sSort c] ⊢
      (((((msBase sSort).wkN arity).wkN nIhs).apps eRes).app e_cv) ≡
      (((((msBase sSort).wkN arity).wkN nIhs).apps (fun i => E₁.allTargetIndex .here rLs psCase sSort c fdsCase i)).app
        (publicCtorApp E₁ .here rLs psCase sSort c fdsCase recFdsCase)) : .sort uRet := by
    have hR : (Γ_tgt ++ pubFields) ++ Ctx.ofTypes pubBaseIh =
        Γ_tgt ++ publicCaseTele E₁ .here rLs psBase msBase dec sSort c := by
      unfold publicCaseTele; rw [Tele.append_assoc]
    rw [hR] at htgtConv
    exact htgtConv
  have hEq_case_same : CtxEquiv E₁ (Γ_tgt ++ (Δ_f ++ Δ_ihs))
      (Γ_tgt ++ publicCaseTele E₁ .here rLs psBase msBase dec sSort c) :=
    ctxEquiv_trans
      (ctxEquiv_symm (ctxEquiv_append_same_right hEq (ctxEquiv_wf_left hEq_case' hCaseCtxWF)))
      hEq_case'
  have hWF_case_same : E₁[Γ_tgt ++ (Δ_f ++ Δ_ihs)] ⊢ ok :=
    ctxEquiv_wf_left hEq_case_same hCaseCtxWF
  have hminConv : E₁[Γ_tgt] ⊢ (Δ_f ++ Δ_ihs).pi (((((msBase sSort).wkN arity).wkN nIhs).apps eRes).app e_cv) ≡
      publicCaseType E₁ .here rLs psBase msBase dec sSort c typ := by
    rw [publicCaseType_eq_publicCtorApp]
    exact ctxEquiv_pi_congr hEq_case_same hWF_case_same
      (ctxEquiv_typeEq_toLeft hEq_case_same (TypeEqR.ofDefEq htgtConv'))
  exact ⟨t_min, (Δ_f ++ Δ_ihs).pi (((((msBase sSort).wkN arity).wkN nIhs).apps eRes).app e_cv),
    hminCl, ht_min, by simpa using hrd_min, hminConv⟩

/-- Restore a single minor premise `minor j gc` (for either a primary or auxiliary constructor)
in any well-formed context `Γ` equivalent to `Γ_tgt` whose prefix begins with `syn.genP` and
the `k` motives `M`. Produces a reading `e_min` convertible to `publicCaseType`. -/
theorem restore_minor_term (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts (fromSortIdx b.types.length syn.registry.length sSort)).ctors[(toExpCtorIdx P b syn bev sSort c).val]? = some gc)
    {n_ctx : Nat} {pref : List Nat} (hlen : pref.length = n_ctx)
    (hmot_le : (blockSig P b syn bev).motivesEnd ≤ n_ctx)
    (hndPref : pref.Nodup)
    (hprefPM : ∃ rest, pref = syn.genP.map Prod.fst ++
      (List.ofFn fun j' : Fin (memberCountT b syn.registry) => (syn.genSorts j').motiveId) ++ rest)
    (hfresh : ∀ x ∈ gc.fields, x.1 ∉ pref)
    (hfresh_ih : ∀ ih ∈ gc.ihs, ih.ihId ∉ pref ∧ ∀ x ∈ ih.args, x.1 ∉ pref)
    {Γ Γ_tgt : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length 0 n_ctx}
    (hEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev))) Γ Γ_tgt)
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hpsBase : ∀ q : Fin (blockSig P b syn bev).nparams,
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        Expr.var ⟨q.val, by have hq := q.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq hmot_le; omega⟩ :
        ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.paramType
          (recLs P b syn bev hlay)
          (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq' hmot_le; omega⟩) q)
    (hmsBase : ∀ t : (blockSig P b syn bev).SortIdx,
      (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ_tgt] ⊢
        Expr.var ⟨(blockSig P b syn bev).nparams + (fromSortIdx b.types.length syn.registry.length t).val,
          by have := (fromSortIdx b.types.length syn.registry.length t).isLt
             dsimp [blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ⊢; omega⟩ :
        (P.E.snoc (.inductive (blockOf P b syn bev))).allMotiveType .here
          (recLs P b syn bev hlay)
          (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [blockSig, IndSig.motivesEnd] at hq' hmot_le; omega⟩)
          (recL P b syn bev hlay) t)
    (minRest : GenTerm)
    (hrest :
      let blockLs := syn.universes.map ULevel.param
      let j := fromSortIdx b.types.length syn.registry.length sSort
      let cv := OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
      let target := OpenTermH.apps (.free (syn.genSorts j).motiveId) (gc.resultIndices ++ [cv])
      let hs := gc.ihs.map fun h =>
        (h.ihId, OpenTermH.bindRaw false h.args
          (OpenTermH.apps (.free (syn.genSorts h.target).motiveId)
            (h.indices ++ [OpenTermH.apps (.free (gc.fields[h.field]).1) (OpenTermH.vars h.args)])))
      restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName
        (OpenTermH.bindRaw false (gc.fields ++ hs) target) = some minRest) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let psBase : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq hmot_le; omega⟩
    let msBase : ι.SortIdx → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx :=
      fun t => .var ⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length t).val,
        by have := (fromSortIdx b.types.length syn.registry.length t).isLt
           dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at hmot_le ⊢; omega⟩
    ∃ (t_min : Term) (e_min : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length n_ctx),
      minRest.ClosedAt 0 ∧
      GenTerm.toTerm? minRest = some t_min ∧
      Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ) (localMapT pref n_ctx) t_min e_min ∧
      (E₁[Γ_tgt] ⊢ e_min ≡ publicCaseType E₁ .here rLs psBase msBase dec sSort c typ) :=
  restore_minor_term_parts P b syn bev hlay ctorNames hctorRows sSort c gc hgc hlen hmot_le
    hndPref hprefPM hfresh hfresh_ih hEq hΓ hpsBase hmsBase minRest hrest

/-! ### 3. `restore_m_tele` and `restore_prefix_tele` -/

theorem flatMap_ofFn_length {α : Type*} :
    ∀ {k : Nat} (f : Fin k → Nat) (xs : Fin k → List α),
      (∀ i, (xs i).length = f i) →
      ((List.ofFn fun i : Fin k => i).flatMap xs).length = Fin.sum f
  | 0, _, _, _ => rfl
  | k + 1, f, xs, hlen => by
    have hmap : (List.ofFn fun i : Fin k => i.succ) = (List.ofFn fun i : Fin k => i).map Fin.succ := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp
    rw [List.ofFn_succ, List.flatMap_cons, List.length_append, hlen 0, Fin.sum_succ, hmap, List.flatMap_map]
    congr 1
    exact flatMap_ofFn_length (fun i => f i.succ) (fun i => xs i.succ) (fun i => hlen i.succ)

theorem flatMap_ofFn_getElem_decodeSigma {α : Type*} :
    ∀ {k : Nat} (f : Fin k → Nat) (xs : Fin k → List α)
      (hlen : ∀ i, (xs i).length = f i)
      (tag : Fin (Fin.sum f)),
      ((List.ofFn fun i : Fin k => i).flatMap xs)[tag.val]'(by
        rw [flatMap_ofFn_length f xs hlen]; exact tag.isLt) =
      (xs (Fin.decodeSigma f tag).1)[(Fin.decodeSigma f tag).2.val]'(by
        rw [hlen]; exact (Fin.decodeSigma f tag).2.isLt)
  | 0, _, _, _, tag => absurd tag.isLt (by simp)
  | k + 1, f, xs, hlen, ⟨t, ht⟩ => by
    have hmap : (List.ofFn fun i : Fin k => i.succ) = (List.ofFn fun i : Fin k => i).map Fin.succ := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp
    have hflat : (List.ofFn fun i : Fin (k + 1) => i).flatMap xs =
        xs 0 ++ (List.ofFn fun i : Fin k => i).flatMap (fun i => xs i.succ) := by
      rw [List.ofFn_succ, List.flatMap_cons, hmap, List.flatMap_map]
    have hcongr : ∀ (p q : Σ i : Fin (k + 1), Fin (f i)), p = q →
        (xs p.1)[p.2.val]'(by rw [hlen]; exact p.2.isLt) =
        (xs q.1)[q.2.val]'(by rw [hlen]; exact q.2.isLt) := by
      intro _ _ hp; subst hp; rfl
    by_cases h0 : t < f 0
    · have hdec : Fin.decodeSigma f ⟨t, ht⟩ = ⟨0, ⟨t, h0⟩⟩ := by
        simp [Fin.decodeSigma, h0]
      rw [hcongr _ _ hdec]
      simp only [hflat]
      exact List.getElem_append_left (by rw [hlen 0]; exact h0)
    · have hsum : Fin.sum f = f 0 + Fin.sum (fun i : Fin k => f i.succ) := Fin.sum_succ f
      have hxf : t - f 0 < Fin.sum (fun i : Fin k => f i.succ) := by omega
      have hdec : Fin.decodeSigma f ⟨t, ht⟩ =
          ⟨(Fin.decodeSigma (fun i : Fin k => f i.succ) ⟨t - f 0, hxf⟩).1.succ,
            (Fin.decodeSigma (fun i : Fin k => f i.succ) ⟨t - f 0, hxf⟩).2⟩ := by
        simp [Fin.decodeSigma, h0]; rfl
      rw [hcongr _ _ hdec]
      simp only [hflat]
      rw [List.getElem_append_right (by rw [hlen 0]; omega)]
      have ih := flatMap_ofFn_getElem_decodeSigma (fun i => f i.succ) (fun i => xs i.succ)
        (fun i => hlen i.succ) ⟨t - f 0, hxf⟩
      have hidxEq : t - (xs 0).length = t - f 0 := by rw [hlen 0]
      have hL : ((List.ofFn fun i : Fin k => i).flatMap fun i => xs i.succ)[t - (xs 0).length]'(by
          rw [flatMap_ofFn_length (fun i => f i.succ) (fun i => xs i.succ) (fun i => hlen i.succ), hidxEq]; exact hxf) =
        ((List.ofFn fun i : Fin k => i).flatMap fun i => xs i.succ)[t - f 0]'(by
          rw [flatMap_ofFn_length (fun i => f i.succ) (fun i => xs i.succ) (fun i => hlen i.succ)]; exact hxf) := by
        simp only [hidxEq]
      exact hL.trans ih

theorem flatMap_ofFn_getElem_encodeSigma {α : Type*} {k : Nat} (f : Fin k → Nat) (xs : Fin k → List α)
    (hlen : ∀ i, (xs i).length = f i) (i : Fin k) (c : Fin (f i)) :
    ((List.ofFn fun j : Fin k => j).flatMap xs)[(Fin.encodeSigma f ⟨i, c⟩).val]'(by
      rw [flatMap_ofFn_length f xs hlen]; exact (Fin.encodeSigma f ⟨i, c⟩).isLt) =
    (xs i)[c.val]'(by rw [hlen]; exact c.isLt) := by
  have h := flatMap_ofFn_getElem_decodeSigma f xs hlen (Fin.encodeSigma f ⟨i, c⟩)
  have hcongr : ∀ (p q : Σ j : Fin k, Fin (f j)), p = q →
      (xs p.1)[p.2.val]'(by rw [hlen]; exact p.2.isLt) =
      (xs q.1)[q.2.val]'(by rw [hlen]; exact q.2.isLt) := by
    intro _ _ hp; subst hp; rfl
  exact h.trans (hcongr _ _ (Fin.decodeSigma_encodeSigma f ⟨i, c⟩))

/-- Restore parameters and motives `P ++ M` together, yielding `Γ_PM` equivalent to
`params{rLs} ++ primaryMotiveBinders ++ auxMotiveBinders`. -/
theorem restore_PM_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (M_rest : List (OpenBinderH GenHead))
    (hM_rest :
      let blockLs := syn.universes.map ULevel.param
      let ids := List.ofFn (fun j : Fin (memberCountT b syn.registry) => j)
      let M_gen := ids.map fun j =>
        ((syn.genSorts j).motiveId, OpenTermH.bindRaw false
          ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId,
            OpenTermH.apps (.const (syn.genSorts j).family blockLs)
              (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))])
          (.sort syn.elim))
      M_gen.mapM (fun p => (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some M_rest) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let ids := List.ofFn (fun j : Fin (memberCountT b syn.registry) => j)
    let M_ids := ids.map fun j => (syn.genSorts j).motiveId
    M_rest.map Prod.fst = M_ids ∧
    ∃ Γ_PM : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length 0 ι.motivesEnd,
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil (syn.genP ++ M_rest) Γ_PM ∧
      CtxEquiv E₁ Γ_PM
        ((E₁.get .here).block.params{rLs} ++
          E₁.primaryMotiveBinders .here rLs rL ++
          E₁.auxMotiveBinders .here rLs rL) := by
  intro I E₁ ρ₁ ι rLs rL hnd_rec ids M_ids
  let M := restoreMaps b syn ctorNames
  let blockLs := syn.universes.map ULevel.param
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ := hgen
  obtain ⟨Γ_P, htr_P, hEq_P⟩ := restore_genP_tele P b syn bev hlay
  obtain ⟨M_rest', Δ_M, hM_rest', hM_names', htr_M, hEq_M⟩ := restore_M_tele P b syn bev hlay ctorNames
  have hM_rest_ofFn :
      (List.ofFn fun j : Fin (memberCountT b syn.registry) =>
        ((syn.genSorts j).motiveId, OpenTermH.bindRaw false
          ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId,
            OpenTermH.apps (.const (syn.genSorts j).family blockLs)
              (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))])
          (.sort syn.elim))).mapM
        (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some M_rest := by
    have hEqL : (ids.map fun j =>
        ((syn.genSorts j).motiveId, OpenTermH.bindRaw false
          ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId,
            OpenTermH.apps (.const (syn.genSorts j).family blockLs)
              (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))])
          (.sort syn.elim))) =
        List.ofFn fun j : Fin (memberCountT b syn.registry) =>
          ((syn.genSorts j).motiveId, OpenTermH.bindRaw false
            ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId,
              OpenTermH.apps (.const (syn.genSorts j).family blockLs)
                (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))])
            (.sort syn.elim)) := by
      simp [ids, List.map_ofFn]; rfl
    rwa [← hEqL]
  have hMeq : M_rest = M_rest' := Option.some.inj (hM_rest_ofFn.symm.trans hM_rest')
  subst hMeq
  have hM_names : M_rest.map Prod.fst = M_ids := by
    rw [hM_names']
    apply List.ext_getElem (by simp [M_ids, ids])
    intro i hi1 hi2; simp [M_ids, ids]
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  have hPwf : E₁[(E₁.get .here).block.params{rLs}] ⊢ ok := by
    simpa using (hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial).appendCtxWF .nil
  have hΓPwf : E₁[Γ_P] ⊢ ok := ctxEquiv_wf_left hEq_P hPwf
  have hparamVars0 : ∀ q : Fin ι.nparams,
      E₁[(E₁.get .here).block.params{rLs}] ⊢ Expr.var q : (E₁.get .here).block.paramType rLs Expr.var q := fun q => by
    have hv := hPwf.var q
    unfold Inductive.paramType
    rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, ← Ctx.entry_instL, ← Expr.subst_vars] at hv
    exact hv
  have hMfullWF : E₁[(E₁.get .here).block.params{rLs} ++ Δ_M] ⊢ ok := by
    have hms1 : TeleWF E₁ (fun _ => True) (E₁.get .here).block.params{rLs} (E₁.primaryMotiveBinders .here rLs rL) := by
      apply TeleWF.ofTypes; intro s₀
      have ⟨v, ht⟩ := Ctx.pi_isType ((hB.allMotiveTele (.inl s₀) hPwf hparamVars0).appendCtxWF hPwf) (Defeq.sortDF (l := rL))
      exact ⟨v, trivial, ht⟩
    have hΓ1 := hms1.appendCtxWF hPwf
    have hparam1 : ∀ q : Fin ι.nparams,
        E₁[(E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL] ⊢
          Expr.var (q.castAdd ι.nsorts) :
          (E₁.get .here).block.paramType rLs (fun q => Expr.var (q.castAdd ι.nsorts)) q := fun q => by
      simpa using (hparamVars0 q).wkN (Δ := E₁.primaryMotiveBinders .here rLs rL)
    have hms2 : TeleWF E₁ (fun _ => True)
        ((E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL)
        (E₁.auxMotiveBinders .here rLs rL) := by
      apply TeleWF.ofTypes; intro a
      have ⟨v, ht⟩ := Ctx.pi_isType ((hB.allMotiveTele (.inr a) hΓ1 hparam1).appendCtxWF hΓ1) (Defeq.sortDF (l := rL))
      exact ⟨v, trivial, ht⟩
    exact ctxEquiv_wf_left hEq_M (hms2.appendCtxWF hΓ1)
  have hidsFinRange0 : ids = List.finRange (memberCountT b syn.registry) := by
    apply List.ext_getElem (by simp [ids])
    intro i hi1 hi2; simp [ids]
  have hndPM0 : (syn.genP.map Prod.fst ++ M_ids).Nodup := by
    have h0 : 0 < memberCountT b syn.registry := by
      have := List.length_pos_of_ne_nil hlay.1; dsimp [memberCountT]; omega
    have hndRec := genIds_recursor_nodup syn.genP syn.genSorts hgenWF.1 ⟨0, h0⟩
    dsimp only [M_ids]; rw [hidsFinRange0]
    exact hndRec.sublist (((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _))
  have htr_M_P : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen Γ_P M_rest Δ_M := by
    have hsubId : E₁[Γ_P] ⊢ (fun v : Var bev.fe.np => .var (Ren.id v)) ⊣ (E₁.get .here).block.params{rLs} := fun v => by
      have hv := hΓPwf.var v
      have hty := ctxEquiv_get_eq hEq_P v
      have hv' := TypeEq.conv hty hv
      change E₁[Γ_P] ⊢ Expr.var v : ((((E₁.get .here).block.params{rLs}).get v).subst (fun u => Expr.var (Ren.id u)))
      rw [Expr.subst_vars, Expr.rename_id]
      exact hv'
    have hfreshM : ∀ x ∈ M_rest, x.1 ∉ syn.genP.map Prod.fst := by
      intro x hx hmem
      have hx' : x.1 ∈ M_ids := by rw [← hM_names]; exact List.mem_map_of_mem hx
      exact (List.nodup_append.mp hndPM0).2.2 x.1 hmem x.1 hx' rfl
    have h1 := TeleReads.rename hE₁ (r := Ren.id) (Γ₂ := Γ_P) htr_M hPlen hMfullWF hΓPwf hsubId (fun _ _ h => h) hfreshM
    have hrenId : ∀ {a k : Nat} (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length a (a + k)),
        Ctx.renameN (Ren.id : Ren a a) D = D := by
      intro a k D
      have hlift : ∀ m : Nat, Ren.liftN (Ren.id : Ren a a) m = Ren.id := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          funext v; simp only [Ren.liftN]
          rw [ihm]
          cases v using Fin.lastCases with
          | last => simp [Ren.lift_last, Ren.id]
          | cast w => simp [Ren.lift_castSucc, Ren.id]
      induction D using Tele.addInduction with
      | nil => rfl
      | snoc m D' A ih =>
        simp only [Ctx.renameN, hlift m, ih]
        exact congrArg (Tele.snoc D') (Expr.rename_id A)
    rw [hrenId] at h1
    have hcastTR : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (D : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length bev.fe.np m₁),
        TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen Γ_P M_rest (D.castEnd hm) →
        TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec (syn.genP.map Prod.fst) hPlen Γ_P M_rest D := by
      intro _ _ hm _ h; subst hm; exact h
    exact hcastTR htr_M.length_eq Δ_M h1
  have htr_PM : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil (syn.genP ++ M_rest) (Γ_P ++ Δ_M) :=
    htr_P.append (by simpa using htr_M_P)
  have hEq_PM : CtxEquiv E₁ (Γ_P ++ Δ_M)
      ((E₁.get .here).block.params{rLs} ++
        E₁.primaryMotiveBinders .here rLs rL ++
        E₁.auxMotiveBinders .here rLs rL) :=
    ctxEquiv_trans (ctxEquiv_symm (ctxEquiv_append_same_right (ctxEquiv_symm hEq_P) hMfullWF)) hEq_M
  exact ⟨hM_names, Γ_P ++ Δ_M, htr_PM, hEq_PM⟩

/-- Generic well-formedness and variable-typing facts for the canonical recursor prefix contexts
(parameterized over abstract `E, η, ι, ls, l, d` so Lean never unfolds `blockOf`). -/
private theorem prefix_ctx_wf_facts_gen {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    (η : Head ζ (.inductive ι)) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) (hB : InductiveWF E η)
    (hrfeAll : ∀ (t : ι.SortIdx) (c : Fin (ι.allNctors t)), RowFieldExchange E η d t c) :
    let Γ_PM := (E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l
    let Γ_PMp := Γ_PM ++ publicPrimaryCaseBinders E η ls d
    (E[Γ_PM] ⊢ ok) ∧
    (∀ q : Fin ι.nparams, E[Γ_PM] ⊢
      Expr.var ((q.castAdd ι.nsorts).castAdd ι.nnested) :
      (E.get η).block.paramType ls (fun q => Expr.var ((q.castAdd ι.nsorts).castAdd ι.nnested)) q) ∧
    (∀ t : ι.SortIdx, E[Γ_PM] ⊢
      (match t with
        | .inl s₀ => Expr.var ((s₀.natAdd ι.nparams).castAdd ι.nnested)
        | .inr a => Expr.var (a.natAdd (ι.nparams + ι.nsorts))) :
      E.allMotiveType η ls (fun q => Expr.var ((q.castAdd ι.nsorts).castAdd ι.nnested)) l t) ∧
    (E[Γ_PMp] ⊢ ok) ∧
    (∀ q : Fin ι.nparams, E[Γ_PMp] ⊢
      Expr.var (((q.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)) :
      (E.get η).block.paramType ls
        (fun q => Expr.var (((q.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) q) ∧
    (∀ t : ι.SortIdx, E[Γ_PMp] ⊢
      (match t with
        | .inl s₀ => Expr.var (((s₀.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
        | .inr a => Expr.var ((a.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors))) :
      E.allMotiveType η ls
        (fun q => Expr.var (((q.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) l t) ∧
    (E[Γ_PMp ++ publicAuxCaseBinders E η ls d] ⊢ ok) := by
  have hPwf : E[(E.get η).block.params{ls}] ⊢ ok := by
    simpa using (hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial).appendCtxWF .nil
  have hparamVars : ∀ q : Fin ι.nparams,
      E[(E.get η).block.params{ls}] ⊢ Expr.var q : (E.get η).block.paramType ls Expr.var q := fun q => by
    have hv := hPwf.var q
    unfold Inductive.paramType
    rw [Ctx.get_eq_entry_rename _ q q.val q.isLt rfl, ← Ctx.entry_instL, ← Expr.subst_vars] at hv
    exact hv
  have hms₁ : TeleWF E (fun _ => True) (E.get η).block.params{ls} (E.primaryMotiveBinders η ls l) := by
    apply TeleWF.ofTypes; intro s₀
    have ⟨v, ht⟩ := Ctx.pi_isType ((hB.allMotiveTele (.inl s₀) hPwf hparamVars).appendCtxWF hPwf) (Defeq.sortDF (l := l))
    exact ⟨v, trivial, ht⟩
  have hΓms₁ := hms₁.appendCtxWF hPwf
  have hparamMs₁ : ∀ q : Fin ι.nparams,
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l] ⊢
        Expr.var (q.castAdd ι.nsorts) :
        (E.get η).block.paramType ls (fun q => Expr.var (q.castAdd ι.nsorts)) q := fun q => by
    simpa using (hparamVars q).wkN (Δ := E.primaryMotiveBinders η ls l)
  have hms₂ : TeleWF E (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l)
      (E.auxMotiveBinders η ls l) := by
    apply TeleWF.ofTypes; intro a
    have ⟨v, ht⟩ := Ctx.pi_isType ((hB.allMotiveTele (.inr a) hΓms₁ hparamMs₁).appendCtxWF hΓms₁) (Defeq.sortDF (l := l))
    exact ⟨v, trivial, ht⟩
  have hΓmotives := hms₂.appendCtxWF hΓms₁
  have hparamMotives : ∀ q : Fin ι.nparams,
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l] ⊢
        Expr.var ((q.castAdd ι.nsorts).castAdd ι.nnested) :
        (E.get η).block.paramType ls (fun q => Expr.var ((q.castAdd ι.nsorts).castAdd ι.nnested)) q := fun q => by
    simpa using (hparamMs₁ q).wkN (Δ := E.auxMotiveBinders η ls l)
  have hmotiveVars : ∀ t : ι.SortIdx,
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l] ⊢
        (match t with
          | .inl s₀ => Expr.var ((s₀.natAdd ι.nparams).castAdd ι.nnested)
          | .inr a => Expr.var (a.natAdd (ι.nparams + ι.nsorts))) :
        E.allMotiveType η ls (fun q => Expr.var ((q.castAdd ι.nsorts).castAdd ι.nnested)) l t := by
    intro t; cases t with
    | inl s₀ =>
      have hv := (hΓms₁.var (Fin.natAdd ι.nparams s₀)).wkN (Δ := E.auxMotiveBinders η ls l)
      simpa [Env.primaryMotiveBinders] using hv
    | inr a =>
      have hv := hΓmotives.var (Fin.natAdd (ι.nparams + ι.nsorts) a)
      simpa [Env.auxMotiveBinders] using hv
  have hmins₁ : TeleWF E (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l)
      (publicPrimaryCaseBinders E η ls d) := by
    apply TeleWF.ofTypes; intro tag
    obtain ⟨⟨s₀, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.nctors point = tag := ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    have ⟨v, ht⟩ := publicCaseType_isType hB d (.inl s₀) c (hrfeAll (.inl s₀) c) hΓmotives hparamMotives hmotiveVars
    rw [Fin.decodeSigma_encodeSigma]
    exact ⟨v, trivial, ht⟩
  have hΓcases₁ := hmins₁.appendCtxWF hΓmotives
  have hparamCases₁ : ∀ q : Fin ι.nparams,
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
          publicPrimaryCaseBinders E η ls d] ⊢
        Expr.var (((q.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)) :
        (E.get η).block.paramType ls
          (fun q => Expr.var (((q.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) q := fun q => by
    simpa using (hparamMotives q).wkN (Δ := publicPrimaryCaseBinders E η ls d)
  have hmotiveCases₁ : ∀ t : ι.SortIdx,
      E[(E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
          publicPrimaryCaseBinders E η ls d] ⊢
        (match t with
          | .inl s₀ => Expr.var (((s₀.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
          | .inr a => Expr.var ((a.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors))) :
        E.allMotiveType η ls
          (fun q => Expr.var (((q.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) l t := fun t => by
    have h := (hmotiveVars t).wkN (Δ := publicPrimaryCaseBinders E η ls d)
    cases t <;> simpa using h
  have hmins₂ : TeleWF E (fun _ => True)
      ((E.get η).block.params{ls} ++ E.primaryMotiveBinders η ls l ++ E.auxMotiveBinders η ls l ++
        publicPrimaryCaseBinders E η ls d)
      (publicAuxCaseBinders E η ls d) := by
    apply TeleWF.ofTypes; intro tag
    obtain ⟨⟨a, c⟩, rfl⟩ : ∃ point, Fin.encodeSigma ι.auxNctors point = tag := ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    have ⟨v, ht⟩ := publicCaseType_isType hB d (.inr a) c (hrfeAll (.inr a) c) hΓcases₁ hparamCases₁ hmotiveCases₁
    rw [Fin.decodeSigma_encodeSigma]
    exact ⟨v, trivial, ht⟩
  have hΓcases := hmins₂.appendCtxWF hΓcases₁
  exact ⟨hΓmotives, hparamMotives, hmotiveVars, hΓcases₁, hparamCases₁, hmotiveCases₁, hΓcases⟩

/-- Well-formedness and variable-typing facts for `Γ_PM_tgt`. -/
private theorem prefix_ctx_wf_facts_pm (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let Γ_PM_tgt := (E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL ++ E₁.auxMotiveBinders .here rLs rL
    (E₁[Γ_PM_tgt] ⊢ ok) ∧
    (∀ q : Fin ι.nparams, E₁[Γ_PM_tgt] ⊢
      Expr.var ⟨q.val, by have hq := q.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq ⊢; omega⟩ :
      (E₁.get .here).block.paramType rLs
        (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq' ⊢; omega⟩) q) ∧
    (∀ t : ι.SortIdx, E₁[Γ_PM_tgt] ⊢
      Expr.var ⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length t).val,
        by have := (fromSortIdx b.types.length syn.registry.length t).isLt
           dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at *; omega⟩ :
      E₁.allMotiveType .here rLs
        (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq' ⊢; omega⟩)
        rL t) := by
  intro I E₁ ι rLs rL Γ_PM_tgt
  let dec := blockDecor P b syn bev
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have ⟨hΓ_PM_tgt, hparamMotives, hmotiveVars, _, _, _, _⟩ :=
    prefix_ctx_wf_facts_gen .here rLs rL dec (hE₁.inductiveWF .here)
      (fun t c => blockOf_all_rowFieldExchange P b syn bev hlay t c)
  have hpsEq1 : (fun q' : Fin ι.nparams => (Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq' ⊢; omega⟩ :
      Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length ι.motivesEnd)) =
      (fun q' => Expr.var ((q'.castAdd ι.nsorts).castAdd ι.nnested)) :=
    funext fun q' => congrArg Expr.var (Fin.ext rfl)
  refine ⟨hΓ_PM_tgt, fun q => ?_, fun t => ?_⟩
  · rw [hpsEq1]
    have hqEq : (⟨q.val, by have hq := q.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq ⊢; omega⟩ : Var ι.motivesEnd) =
        (q.castAdd ι.nsorts).castAdd ι.nnested := Fin.ext rfl
    rw [hqEq]; exact hparamMotives q
  · rw [hpsEq1]
    have h := hmotiveVars t
    cases t with
    | inl s₀ =>
      have hvar : (⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length (.inl s₀)).val,
          by have := (fromSortIdx b.types.length syn.registry.length (.inl s₀)).isLt
             dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at *; omega⟩ : Var ι.motivesEnd) =
          (s₀.natAdd ι.nparams).castAdd ι.nnested := Fin.ext rfl
      rw [hvar]; exact h
    | inr a =>
      have hvar : (⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length (.inr a)).val,
          by have := (fromSortIdx b.types.length syn.registry.length (.inr a)).isLt
             dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at *; omega⟩ : Var ι.motivesEnd) =
          a.natAdd (ι.nparams + ι.nsorts) :=
        Fin.ext (by change bev.fe.np + (b.types.length + a.val) = bev.fe.np + b.types.length + a.val; omega)
      rw [hvar]; exact h

/-- Well-formedness and variable-typing facts for `Γ_PMp_tgt` and `Γ_Pre_tgt`. -/
private theorem prefix_ctx_wf_facts_pmp (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let Γ_PM_tgt := (E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL ++ E₁.auxMotiveBinders .here rLs rL
    let Γ_PMp_tgt := Γ_PM_tgt ++ publicPrimaryCaseBinders E₁ .here rLs dec
    (E₁[Γ_PMp_tgt] ⊢ ok) ∧
    (∀ q : Fin ι.nparams, E₁[Γ_PMp_tgt] ⊢
      Expr.var ⟨q.val, by have hq := q.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq ⊢; omega⟩ :
      (E₁.get .here).block.paramType rLs
        (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq' ⊢; omega⟩) q) ∧
    (∀ t : ι.SortIdx, E₁[Γ_PMp_tgt] ⊢
      Expr.var ⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length t).val,
        by have := (fromSortIdx b.types.length syn.registry.length t).isLt
           dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at *; omega⟩ :
      E₁.allMotiveType .here rLs
        (fun q' => Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq' ⊢; omega⟩)
        rL t) ∧
    (E₁[Γ_PMp_tgt ++ publicAuxCaseBinders E₁ .here rLs dec] ⊢ ok) := by
  intro I E₁ dec ι rLs rL Γ_PM_tgt Γ_PMp_tgt
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have ⟨_, _, _, hΓ_PMp_tgt, hparamCases₁, hmotiveCases₁, hΓ_Pre_tgt⟩ :=
    prefix_ctx_wf_facts_gen .here rLs rL dec (hE₁.inductiveWF .here)
      (fun t c => blockOf_all_rowFieldExchange P b syn bev hlay t c)
  have hpsEq2 : (fun q' : Fin ι.nparams => (Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq' ⊢; omega⟩ :
      Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.motivesEnd + Fin.sum ι.nctors))) =
      (fun q' => Expr.var (((q'.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))) :=
    funext fun q' => congrArg Expr.var (Fin.ext rfl)
  refine ⟨hΓ_PMp_tgt, fun q => ?_, fun t => ?_, hΓ_Pre_tgt⟩
  · rw [hpsEq2]
    have hqEq : (⟨q.val, by have hq := q.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq ⊢; omega⟩ : Var (ι.motivesEnd + Fin.sum ι.nctors)) =
        ((q.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors) := Fin.ext rfl
    rw [hqEq]; exact hparamCases₁ q
  · rw [hpsEq2]
    have h := hmotiveCases₁ t
    cases t with
    | inl s₀ =>
      have hvar : (⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length (.inl s₀)).val,
          by have := (fromSortIdx b.types.length syn.registry.length (.inl s₀)).isLt
             dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at *; omega⟩ : Var (ι.motivesEnd + Fin.sum ι.nctors)) =
          ((s₀.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors) := Fin.ext rfl
      rw [hvar]; exact h
    | inr a =>
      have hvar : (⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length (.inr a)).val,
          by have := (fromSortIdx b.types.length syn.registry.length (.inr a)).isLt
             dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at *; omega⟩ : Var (ι.motivesEnd + Fin.sum ι.nctors)) =
          (a.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors) :=
        Fin.ext (by change bev.fe.np + (b.types.length + a.val) = bev.fe.np + b.types.length + a.val; omega)
      rw [hvar]; exact h

start_proof restore_prefix_tele_parts (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (M_rest m_rest : List (OpenBinderH GenHead))
    (hM_rest :
      let blockLs := syn.universes.map ULevel.param
      let ids := List.ofFn (fun j : Fin (memberCountT b syn.registry) => j)
      let M_gen := ids.map fun j =>
        ((syn.genSorts j).motiveId, OpenTermH.bindRaw false
          ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId,
            OpenTermH.apps (.const (syn.genSorts j).family blockLs)
              (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))])
          (.sort syn.elim))
      M_gen.mapM (fun p => (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some M_rest)
    (hm_rest :
      let blockLs := syn.universes.map ULevel.param
      let ids := List.ofFn (fun j : Fin (memberCountT b syn.registry) => j)
      let minor := fun (j : Fin (memberCountT b syn.registry)) (gc : GenCtorT (memberCountT b syn.registry)) =>
        let cv := OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
        let target := OpenTermH.apps (.free (syn.genSorts j).motiveId) (gc.resultIndices ++ [cv])
        let hs := gc.ihs.map fun h =>
          (h.ihId, OpenTermH.bindRaw false h.args
            (OpenTermH.apps (.free (syn.genSorts h.target).motiveId)
              (h.indices ++ [OpenTermH.apps (.free (gc.fields[h.field]).1) (OpenTermH.vars h.args)])))
        (gc.minorId, OpenTermH.bindRaw false (gc.fields ++ hs) target)
      let m_gen := ids.flatMap fun j => (syn.genSorts j).ctors.map (minor j)
      m_gen.mapM (fun p => (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some m_rest) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let ids := List.ofFn (fun j : Fin (memberCountT b syn.registry) => j)
    let M_ids := ids.map fun j => (syn.genSorts j).motiveId
    let m_ids := ids.flatMap fun j => (syn.genSorts j).ctors.map GenCtorT.minorId
    M_rest.map Prod.fst = M_ids ∧
    m_rest.map Prod.fst = m_ids ∧
    m_rest.length = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
    ∃ Γ_pre : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length 0 ι.casesEnd,
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil (syn.genP ++ M_rest ++ m_rest) Γ_pre ∧
      CtxEquiv E₁ Γ_pre
        ((E₁.get .here).block.params{rLs} ++
          E₁.primaryMotiveBinders .here rLs rL ++
          E₁.auxMotiveBinders .here rLs rL ++
          publicPrimaryCaseBinders E₁ .here rLs dec ++
          publicAuxCaseBinders E₁ .here rLs dec) := by
  intro I E₁ ρ₁ dec ι rLs rL hnd_rec ids M_ids m_ids
  let M := restoreMaps b syn ctorNames
  let blockLs := syn.universes.map ULevel.param
  let minor := fun (j : Fin (memberCountT b syn.registry)) (gc : GenCtorT (memberCountT b syn.registry)) =>
    let cv := OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
    let target := OpenTermH.apps (.free (syn.genSorts j).motiveId) (gc.resultIndices ++ [cv])
    let hs := gc.ihs.map fun h =>
      (h.ihId, OpenTermH.bindRaw false h.args
        (OpenTermH.apps (.free (syn.genSorts h.target).motiveId)
          (h.indices ++ [OpenTermH.apps (.free (gc.fields[h.field]).1) (OpenTermH.vars h.args)])))
    (gc.minorId, OpenTermH.bindRaw false (gc.fields ++ hs) target)
  let m_gen := ids.flatMap fun j => (syn.genSorts j).ctors.map (minor j)
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hgen : GenRestoreOK P.rows b syn rs :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hgenSorts, hgenWF, _, _, _, _⟩ := hgen
  -- 1. Parameters + motives `Γ_PM`:
  obtain ⟨hM_names, Γ_PM, htr_PM, hEq_PM⟩ := restore_PM_tele P b syn bev hlay ctorNames M_rest hM_rest
  have hPlen : (syn.genP.map Prod.fst).length = bev.fe.np := by
    rw [List.length_map]; exact bev.reads.2.2.2.2.2.2.1.1
  have hMlen : (M_rest.map Prod.fst).length = ι.nsorts + ι.nnested := by
    rw [hM_names]; simp [ι, memberCountT]
  -- Split `m_gen = m_prim ++ m_aux`:
  let m_prim_fn : Fin b.types.length → List (OpenBinderH GenHead) :=
    fun s => (syn.genSorts (Fin.castAdd syn.registry.length s)).ctors.map (minor (Fin.castAdd syn.registry.length s))
  let m_aux_fn : Fin syn.registry.length → List (OpenBinderH GenHead) :=
    fun a => (syn.genSorts (Fin.natAdd b.types.length a)).ctors.map (minor (Fin.natAdd b.types.length a))
  let m_prim := (List.ofFn fun s : Fin b.types.length => s).flatMap m_prim_fn
  let m_aux := (List.ofFn fun a : Fin syn.registry.length => a).flatMap m_aux_fn
  have hidsSplit : ids = (List.ofFn fun s : Fin b.types.length => Fin.castAdd syn.registry.length s) ++
      (List.ofFn fun a : Fin syn.registry.length => Fin.natAdd b.types.length a) := by
    apply List.ext_getElem (by simp [ids, memberCountT])
    intro i hi1 hi2
    simp only [ids, List.getElem_ofFn]
    by_cases hlt : i < b.types.length
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]; rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      apply Fin.ext; simp; omega
  have hmSplit : m_gen = m_prim ++ m_aux := by
    dsimp only [m_gen]
    rw [hidsSplit, List.flatMap_append]
    congr 1
    · dsimp only [m_prim, m_prim_fn]
      have h1 : (List.ofFn fun s : Fin b.types.length => Fin.castAdd syn.registry.length s) =
          (List.ofFn fun s : Fin b.types.length => s).map (Fin.castAdd syn.registry.length) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp
      rw [h1, List.flatMap_map]
    · dsimp only [m_aux, m_aux_fn]
      have h1 : (List.ofFn fun a : Fin syn.registry.length => Fin.natAdd b.types.length a) =
          (List.ofFn fun a : Fin syn.registry.length => a).map (Fin.natAdd b.types.length) := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp
      rw [h1, List.flatMap_map]
  have hm_prim_ctors : ∀ s : Fin b.types.length, (m_prim_fn s).length = ι.nctors s := by
    intro s
    have h2 : (syn.genSorts (Fin.castAdd syn.registry.length s)).ctors.length =
        ctorsOfT syn.outss (Fin.castAdd syn.registry.length s).val :=
      (hgenSorts (Fin.castAdd syn.registry.length s)).2.2.2.1
    dsimp only [m_prim_fn]; rw [List.length_map, h2]
    exact (bev.dims_prim_ctors s).symm
  have hm_aux_ctors : ∀ a : Fin syn.registry.length, (m_aux_fn a).length = ι.auxNctors a := by
    intro a
    have h2 : (syn.genSorts (Fin.natAdd b.types.length a)).ctors.length =
        ctorsOfT syn.outss (Fin.natAdd b.types.length a).val :=
      (hgenSorts (Fin.natAdd b.types.length a)).2.2.2.1
    dsimp only [m_aux_fn]; rw [List.length_map, h2]
    exact (bev.dims_aux_ctors a).symm
  have hm_prim_len : m_prim.length = Fin.sum ι.nctors :=
    flatMap_ofFn_length ι.nctors m_prim_fn hm_prim_ctors
  have hm_aux_len : m_aux.length = Fin.sum ι.auxNctors :=
    flatMap_ofFn_length ι.auxNctors m_aux_fn hm_aux_ctors
  change m_gen.mapM (fun p => (restoreExprT syn.genP M.template M.recName p.2).map (p.1, ·)) = some m_rest at hm_rest
  rw [hmSplit, list_mapM_append_iff] at hm_rest
  obtain ⟨m_prim_rest, m_aux_rest, hm_prim_rest, hm_aux_rest, rfl⟩ := hm_rest
  have hm_prim_names : m_prim_rest.map Prod.fst = m_prim.map Prod.fst := by
    obtain ⟨hml, hget⟩ := list_mapM_getElem hm_prim_rest
    apply List.ext_getElem (by simp [hml])
    intro i hi1 hi2; simp only [List.getElem_map]
    have hg := hget i (by simpa using hi2) (by simpa using hi1)
    simp only [Option.map_eq_some_iff] at hg; obtain ⟨_, _, hEqP⟩ := hg
    simpa using congrArg Prod.fst hEqP.symm
  have hm_aux_names : m_aux_rest.map Prod.fst = m_aux.map Prod.fst := by
    obtain ⟨hml, hget⟩ := list_mapM_getElem hm_aux_rest
    apply List.ext_getElem (by simp [hml])
    intro i hi1 hi2; simp only [List.getElem_map]
    have hg := hget i (by simpa using hi2) (by simpa using hi1)
    simp only [Option.map_eq_some_iff] at hg; obtain ⟨_, _, hEqP⟩ := hg
    simpa using congrArg Prod.fst hEqP.symm
  have hm_names : (m_prim_rest ++ m_aux_rest).map Prod.fst = m_ids := by
    rw [List.map_append, hm_prim_names, hm_aux_names, ← List.map_append, ← hmSplit]
    dsimp only [m_gen, m_ids]
    rw [List.map_flatMap]
    congr 1; funext j; simp [minor, List.map_map]
  have hm_prim_rest_len : m_prim_rest.length = Fin.sum ι.nctors := by
    rw [← (list_mapM_getElem hm_prim_rest).1, hm_prim_len]
  have hm_aux_rest_len : m_aux_rest.length = Fin.sum ι.auxNctors := by
    rw [← (list_mapM_getElem hm_aux_rest).1, hm_aux_len]
  refine ⟨hM_names, hm_names, by rw [List.length_append, hm_prim_rest_len, hm_aux_rest_len], ?_⟩
  -- 2. Context well-formedness & variable typing for `Γ_PM_tgt` and `Γ_PMp_tgt`:
  let Γ_PM_tgt := (E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL ++ E₁.auxMotiveBinders .here rLs rL
  let Γ_PMp_tgt := Γ_PM_tgt ++ publicPrimaryCaseBinders E₁ .here rLs dec
  obtain ⟨hΓ_PM_tgt, hpsPM, hmsPM⟩ := prefix_ctx_wf_facts_pm P b syn bev hlay
  obtain ⟨hΓ_PMp_tgt, hpsPMp, hmsPMp, hΓ_Pre_tgt⟩ := prefix_ctx_wf_facts_pmp P b syn bev hlay
  -- Nodup of `P ++ M ++ m`:
  have hidsFinRange : ids = List.finRange (memberCountT b syn.registry) := by
    apply List.ext_getElem (by simp [ids])
    intro i hi1 hi2; simp [ids]
  have hndPMm : (syn.genP.map Prod.fst ++ M_ids ++ m_ids).Nodup := by
    have h0 : 0 < memberCountT b syn.registry := by
      have := List.length_pos_of_ne_nil hlay.1; dsimp [memberCountT]; omega
    have hndRec := genIds_recursor_nodup syn.genP syn.genSorts hgenWF.1 ⟨0, h0⟩
    dsimp only [M_ids, m_ids]; rw [hidsFinRange]
    exact hndRec.sublist ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))
  have hndPM : (syn.genP.map Prod.fst ++ M_ids).Nodup :=
    hndPMm.sublist (List.sublist_append_left _ _)
  have hndPMp : (syn.genP.map Prod.fst ++ M_ids ++ m_prim_rest.map Prod.fst).Nodup := by
    have hsub : (syn.genP.map Prod.fst ++ M_ids ++ m_prim_rest.map Prod.fst).Sublist
        (syn.genP.map Prod.fst ++ M_ids ++ m_ids) := by
      rw [← hm_names, List.map_append]
      exact List.Sublist.append_left (List.sublist_append_left _ _) _
    exact hndPMm.sublist hsub
  have hΓ_PM_wf : E₁[Γ_PM] ⊢ ok := ctxEquiv_wf_left hEq_PM hΓ_PM_tgt
  clear * - hctorRows M m_prim_fn m_aux_fn m_prim m_aux hE₁ hgenWF hM_names Γ_PM htr_PM hEq_PM
    hPlen hMlen hm_prim_ctors hm_aux_ctors hm_prim_len hm_aux_len m_prim_rest m_aux_rest
    hm_prim_rest hm_aux_rest hm_names hm_prim_rest_len hm_aux_rest_len
    Γ_PM_tgt Γ_PMp_tgt hpsPM hmsPM hΓ_PMp_tgt hpsPMp hmsPMp hΓ_Pre_tgt
    hidsFinRange hndPMm hndPM hndPMp hΓ_PM_wf

resume_proof restore_prefix_tele_parts := by
  let Γ_PM_tgt := (E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL ++ E₁.auxMotiveBinders .here rLs rL
  let Γ_PMp_tgt := Γ_PM_tgt ++ publicPrimaryCaseBinders E₁ .here rLs dec
  -- 3. Restore primary minors `m_prim_rest` -> `Δ_mp`:
  let pref_PM := syn.genP.map Prod.fst ++ M_rest.map Prod.fst
  have hlen_PM : pref_PM.length = ι.motivesEnd := by
    simp only [pref_PM, List.length_append, hPlen, hMlen]; dsimp [ι, blockSig, IndSig.motivesEnd]; omega
  have hndPM_p : (pref_PM ++ m_prim_rest.map Prod.fst).Nodup := by
    simpa only [pref_PM, hM_names] using hndPMp
  let ps_PM : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length ι.motivesEnd :=
    fun p => .var ((p.castAdd ι.nsorts).castAdd ι.nnested)
  let ms_PM : ι.SortIdx → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length ι.motivesEnd :=
    fun | .inl t => .var ((t.natAdd ι.nparams).castAdd ι.nnested)
        | .inr a => .var (a.natAdd (ι.nparams + ι.nsorts))
  have hM_ofFn : M_ids = List.ofFn (fun j' => (syn.genSorts j').motiveId) := by
    apply List.ext_getElem (by simp [M_ids, ids])
    intro i hi1 hi2; simp [M_ids, ids]
  have hbase_prim : ∀ tag : Fin (Fin.sum ι.nctors),
      ∃ (tA : Term) (A' : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length ι.motivesEnd),
        (m_prim_rest[tag.val]'(by omega)).2.ClosedAt 0 ∧
        GenTerm.toTerm? (m_prim_rest[tag.val]'(by omega)).2 = some tA ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx Γ_PM) (localMapT pref_PM ι.motivesEnd) tA A' ∧
        (E₁[Γ_PM_tgt] ⊢ A' ≡
          (let ⟨s₀, c⟩ := Fin.decodeSigma ι.nctors tag
           publicCaseType E₁ .here rLs ps_PM ms_PM dec (.inl s₀) c) typ) := by
    intro tag
    obtain ⟨⟨s₀, c⟩, rfl⟩ : ∃ pt, Fin.encodeSigma ι.nctors pt = tag := ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    let j := fromSortIdx b.types.length syn.registry.length (.inl s₀)
    have hcLt : c.val < (syn.genSorts j).ctors.length := by
      have h1 := hm_prim_ctors s₀; dsimp only [m_prim_fn] at h1; rw [List.length_map] at h1
      have hc := c.isLt; exact Nat.lt_of_lt_of_eq hc h1.symm
    let gc := (syn.genSorts j).ctors[c.val]'hcLt
    have hgc : (syn.genSorts j).ctors[(toExpCtorIdx P b syn bev (.inl s₀) c).val]? = some gc := by
      change (syn.genSorts j).ctors[c.val]? = some gc
      exact List.getElem?_eq_getElem hcLt
    have htagLt : (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).val < m_prim_rest.length := by
      rw [hm_prim_rest_len]; exact (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).isLt
    have htagLtP : (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).val < m_prim.length := by
      rw [hm_prim_len]; exact (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).isLt
    have hmpGet := (list_mapM_getElem hm_prim_rest).2 (Fin.encodeSigma ι.nctors ⟨s₀, c⟩).val htagLtP htagLt
    have hflatGet := flatMap_ofFn_getElem_encodeSigma ι.nctors m_prim_fn hm_prim_ctors s₀ c
    change Option.map (fun x => ((m_prim[(Fin.encodeSigma ι.nctors ⟨s₀, c⟩).val]'htagLtP).1, x))
        (restoreExprT syn.genP M.template M.recName (m_prim[(Fin.encodeSigma ι.nctors ⟨s₀, c⟩).val]'htagLtP).2) =
      some (m_prim_rest[(Fin.encodeSigma ι.nctors ⟨s₀, c⟩).val]'htagLt) at hmpGet
    rw [hflatGet] at hmpGet
    simp only [m_prim_fn, List.getElem_map, Option.map_eq_some_iff] at hmpGet
    obtain ⟨minRest, hminRest, hpairEq⟩ := hmpGet
    have hmp2 : (m_prim_rest[(Fin.encodeSigma ι.nctors ⟨s₀, c⟩).val]'htagLt).2 = minRest := by
      simpa using congrArg Prod.snd hpairEq.symm
    have hCtorNd := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1 j gc (List.getElem_mem hcLt)
    have hpref_PM_eq : pref_PM = syn.genP.map Prod.fst ++ M_ids := by
      dsimp only [pref_PM]; rw [hM_names]
    have hfresh_pm : (∀ x ∈ gc.fields, x.1 ∉ pref_PM) ∧
        (∀ ih ∈ gc.ihs, ih.ihId ∉ pref_PM ∧ ∀ x ∈ ih.args, x.1 ∉ pref_PM) := by
      have hsub : (pref_PM ++ (gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]))).Sublist
          (syn.genP.map Prod.fst ++ (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) ++
            ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
            gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])) := by
        rw [hpref_PM_eq, show M_ids = (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) from by
          dsimp only [M_ids]; rw [hidsFinRange]]
        simp only [List.append_assoc]
        exact List.Sublist.append_left (List.Sublist.append_left (List.sublist_append_right _ _) _) _
      have hnd := (List.nodup_append.mp (hCtorNd.sublist hsub)).2.2
      refine ⟨fun x hx hmem => hnd x.1 hmem x.1 (List.mem_append_left _ (List.mem_map_of_mem hx)) rfl,
        fun ih hih => ⟨fun hmem => hnd ih.ihId hmem ih.ihId
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ih, hih, by simp⟩)) rfl,
          fun x hx hmem => hnd x.1 hmem x.1
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ih, hih, List.mem_append_left _ (List.mem_map_of_mem hx)⟩)) rfl⟩⟩
    obtain ⟨t_min, e_min, hcl, ht_min, hrd, hconv⟩ :=
      restore_minor_term P b syn bev hlay ctorNames hctorRows (.inl s₀) c gc hgc
        hlen_PM (Nat.le_refl _) (hpref_PM_eq.symm ▸ hndPM)
        ⟨[], by rw [hpref_PM_eq, hM_ofFn, List.append_nil]⟩
        hfresh_pm.1 hfresh_pm.2 hEq_PM hΓ_PM_wf hpsPM hmsPM minRest hminRest
    rw [hmp2, Fin.decodeSigma_encodeSigma]
    dsimp only
    refine ⟨t_min, e_min, hcl, ht_min, hrd, ?_⟩
    have hpsEq : (fun q' : Fin ι.nparams => (Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq' ⊢; omega⟩ :
        Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length ι.motivesEnd)) = ps_PM :=
      funext fun p => congrArg Expr.var (Fin.ext rfl)
    have hmsEq : (fun t : ι.SortIdx => (Expr.var ⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length t).val,
        by have := (fromSortIdx b.types.length syn.registry.length t).isLt
           dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at *; omega⟩ :
        Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length ι.motivesEnd)) = ms_PM := by
      funext t; cases t with
      | inl s' => exact congrArg Expr.var (Fin.ext (by simp [fromSortIdx]))
      | inr a' =>
        exact congrArg Expr.var (Fin.ext (by change bev.fe.np + (b.types.length + a'.val) = bev.fe.np + b.types.length + a'.val; omega))
    rw [hpsEq, hmsEq] at hconv
    exact hconv
  have hprimCtxEq : Ctx.ofTypes (fun tag : Fin (Fin.sum ι.nctors) =>
      let ⟨s₀, c⟩ := Fin.decodeSigma ι.nctors tag
      publicCaseType E₁ .here rLs ps_PM ms_PM dec (.inl s₀) c) =
      publicPrimaryCaseBinders E₁ .here rLs dec := by
    unfold publicPrimaryCaseBinders
    congr 1
  obtain ⟨Δ_mp, htr_mp, hEq_PMp⟩ :=
    teleReads_ofTypes_ctxEquiv_wk hE₁ hlen_PM hm_prim_rest_len hndPM_p hEq_PM hΓ_PM_wf
      (hprimCtxEq.symm ▸ hΓ_PMp_tgt) hbase_prim
  rw [hprimCtxEq] at hEq_PMp
  have hΓ_PMp_wf : E₁[Γ_PM ++ Δ_mp] ⊢ ok := ctxEquiv_wf_left hEq_PMp hΓ_PMp_tgt
  clear * - hctorRows M m_aux_fn m_aux hE₁ hgenWF hM_names Γ_PM htr_PM hm_aux_ctors hm_aux_len
    m_prim_rest m_aux_rest hm_aux_rest hm_names hm_prim_rest_len hm_aux_rest_len
    Γ_PM_tgt Γ_PMp_tgt hpsPMp hmsPMp hΓ_Pre_tgt hidsFinRange hndPMm
    pref_PM hlen_PM hndPM_p hM_ofFn Δ_mp htr_mp hEq_PMp hΓ_PMp_wf

finish_proof restore_prefix_tele_parts := by
  let Γ_PM_tgt := (E₁.get .here).block.params{rLs} ++ E₁.primaryMotiveBinders .here rLs rL ++ E₁.auxMotiveBinders .here rLs rL
  let Γ_PMp_tgt := Γ_PM_tgt ++ publicPrimaryCaseBinders E₁ .here rLs dec
  -- 4. Restore auxiliary minors `m_aux_rest` -> `Δ_ma`:
  let pref_PMp := pref_PM ++ m_prim_rest.map Prod.fst
  have hlen_PMp : pref_PMp.length = ι.motivesEnd + Fin.sum ι.nctors := by
    simp only [pref_PMp, List.length_append, List.length_map, hlen_PM, hm_prim_rest_len]
  have hndPMpa : (pref_PMp ++ m_aux_rest.map Prod.fst).Nodup := by
    have hEqL : pref_PMp ++ m_aux_rest.map Prod.fst = syn.genP.map Prod.fst ++ M_ids ++ m_ids := by
      simp only [pref_PMp, pref_PM, hM_names, ← hm_names, List.map_append, List.append_assoc]; rfl
    rw [hEqL]; exact hndPMm
  let ps_PMp : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.motivesEnd + Fin.sum ι.nctors) :=
    fun p => .var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
  let ms_PMp : ι.SortIdx → Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.motivesEnd + Fin.sum ι.nctors) :=
    fun | .inl t => .var (((t.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
        | .inr b => .var ((b.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors))
  have hbase_aux : ∀ tag : Fin (Fin.sum ι.auxNctors),
      ∃ (tA : Term) (A' : Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.motivesEnd + Fin.sum ι.nctors)),
        (m_aux_rest[tag.val]'(by omega)).2.ClosedAt 0 ∧
        GenTerm.toTerm? (m_aux_rest[tag.val]'(by omega)).2 = some tA ∧
        Reads E₁ .all ρ₁ syn.recUniverses hnd_rec (LocalContext.ofCtx (Γ_PM ++ Δ_mp))
          (localMapT pref_PMp (ι.motivesEnd + Fin.sum ι.nctors)) tA A' ∧
        (E₁[Γ_PMp_tgt] ⊢ A' ≡
          (let ⟨a, c⟩ := Fin.decodeSigma ι.auxNctors tag
           publicCaseType E₁ .here rLs ps_PMp ms_PMp dec (.inr a) c) typ) := by
    intro tag
    obtain ⟨⟨a, c⟩, rfl⟩ : ∃ pt, Fin.encodeSigma ι.auxNctors pt = tag := ⟨_, Fin.encodeSigma_decodeSigma ..⟩
    let j := fromSortIdx b.types.length syn.registry.length (.inr a)
    have hcLt : c.val < (syn.genSorts j).ctors.length := by
      have h1 := hm_aux_ctors a; dsimp only [m_aux_fn] at h1; rw [List.length_map] at h1
      have hc := c.isLt; exact Nat.lt_of_lt_of_eq hc h1.symm
    let gc := (syn.genSorts j).ctors[c.val]'hcLt
    have hgc : (syn.genSorts j).ctors[(toExpCtorIdx P b syn bev (.inr a) c).val]? = some gc := by
      change (syn.genSorts j).ctors[c.val]? = some gc
      exact List.getElem?_eq_getElem hcLt
    have htagLt : (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val < m_aux_rest.length := by
      rw [hm_aux_rest_len]; exact (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).isLt
    have htagLtA : (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val < m_aux.length := by
      rw [hm_aux_len]; exact (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).isLt
    have hmaGet := (list_mapM_getElem hm_aux_rest).2 (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val htagLtA htagLt
    have hflatGet := flatMap_ofFn_getElem_encodeSigma ι.auxNctors m_aux_fn hm_aux_ctors a c
    change Option.map (fun x => ((m_aux[(Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val]'htagLtA).1, x))
        (restoreExprT syn.genP M.template M.recName (m_aux[(Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val]'htagLtA).2) =
      some (m_aux_rest[(Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val]'htagLt) at hmaGet
    rw [hflatGet] at hmaGet
    simp only [m_aux_fn, List.getElem_map, Option.map_eq_some_iff] at hmaGet
    obtain ⟨minRest, hminRest, hpairEq⟩ := hmaGet
    have hma2 : (m_aux_rest[(Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val]'htagLt).2 = minRest := by
      simpa using congrArg Prod.snd hpairEq.symm
    have hCtorNd := genIds_ctor_nodup syn.genP syn.genSorts hgenWF.1 j gc (List.getElem_mem hcLt)
    have hpref_PMp_eq : pref_PMp = syn.genP.map Prod.fst ++ M_ids ++ m_prim_rest.map Prod.fst := by
      dsimp only [pref_PMp, pref_PM]; rw [hM_names]
    have hfresh_pmp : (∀ x ∈ gc.fields, x.1 ∉ pref_PMp) ∧
        (∀ ih ∈ gc.ihs, ih.ihId ∉ pref_PMp ∧ ∀ x ∈ ih.args, x.1 ∉ pref_PMp) := by
      have hsub : (pref_PMp ++ (gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]))).Sublist
          (syn.genP.map Prod.fst ++ (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) ++
            ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) ++
            gc.fields.map Prod.fst ++ (gc.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId])) := by
        have hsub1 : (m_prim_rest.map Prod.fst).Sublist
            ((List.finRange (memberCountT b syn.registry)).flatMap fun j' => (syn.genSorts j').ctors.map GenCtorT.minorId) := by
          rw [← hidsFinRange]
          change (m_prim_rest.map Prod.fst).Sublist m_ids
          rw [← hm_names, List.map_append]; exact List.sublist_append_left _ _
        rw [hpref_PMp_eq, show M_ids = (List.finRange (memberCountT b syn.registry)).map (fun j' => (syn.genSorts j').motiveId) from by
          dsimp only [M_ids]; rw [hidsFinRange]]
        simp only [List.append_assoc]
        exact List.Sublist.append_left (List.Sublist.append_left (hsub1.append (List.Sublist.refl _)) _) _
      have hnd := (List.nodup_append.mp (hCtorNd.sublist hsub)).2.2
      refine ⟨fun x hx hmem => hnd x.1 hmem x.1 (List.mem_append_left _ (List.mem_map_of_mem hx)) rfl,
        fun ih hih => ⟨fun hmem => hnd ih.ihId hmem ih.ihId
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ih, hih, by simp⟩)) rfl,
          fun x hx hmem => hnd x.1 hmem x.1
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ih, hih, List.mem_append_left _ (List.mem_map_of_mem hx)⟩)) rfl⟩⟩
    obtain ⟨t_min, e_min, hcl, ht_min, hrd, hconv⟩ :=
      restore_minor_term P b syn bev hlay ctorNames hctorRows (.inr a) c gc hgc
        hlen_PMp (Nat.le_add_right _ _) hndPM_p
        ⟨m_prim_rest.map Prod.fst, by rw [hpref_PMp_eq, hM_ofFn]⟩
        hfresh_pmp.1 hfresh_pmp.2 hEq_PMp hΓ_PMp_wf hpsPMp hmsPMp minRest hminRest
    rw [hma2, Fin.decodeSigma_encodeSigma]
    dsimp only
    refine ⟨t_min, e_min, hcl, ht_min, hrd, ?_⟩
    have hpsEq : (fun q' : Fin ι.nparams => (Expr.var ⟨q'.val, by have hq' := q'.isLt; dsimp [ι, blockSig, IndSig.motivesEnd] at hq' ⊢; omega⟩ :
        Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.motivesEnd + Fin.sum ι.nctors))) = ps_PMp :=
      funext fun p => congrArg Expr.var (Fin.ext rfl)
    have hmsEq : (fun t : ι.SortIdx => (Expr.var ⟨ι.nparams + (fromSortIdx b.types.length syn.registry.length t).val,
        by have := (fromSortIdx b.types.length syn.registry.length t).isLt
           dsimp [ι, blockSig, IndSig.motivesEnd, memberCountT] at *; omega⟩ :
        Expr (P.ζ.snoc (.inductive ι)) syn.recUniverses.length (ι.motivesEnd + Fin.sum ι.nctors))) = ms_PMp := by
      funext t; cases t with
      | inl s' => exact congrArg Expr.var (Fin.ext (by simp [fromSortIdx]))
      | inr a' =>
        exact congrArg Expr.var (Fin.ext (by change bev.fe.np + (b.types.length + a'.val) = bev.fe.np + b.types.length + a'.val; omega))
    rw [hpsEq, hmsEq] at hconv
    exact hconv
  have hauxCtxEq : Ctx.ofTypes (fun tag : Fin (Fin.sum ι.auxNctors) =>
      let ⟨a, c⟩ := Fin.decodeSigma ι.auxNctors tag
      publicCaseType E₁ .here rLs ps_PMp ms_PMp dec (.inr a) c) =
      publicAuxCaseBinders E₁ .here rLs dec := by
    unfold publicAuxCaseBinders
    congr 1
  obtain ⟨Δ_ma, htr_ma, hEq_Pre⟩ :=
    teleReads_ofTypes_ctxEquiv_wk hE₁ hlen_PMp hm_aux_rest_len hndPMpa hEq_PMp hΓ_PMp_wf
      (hauxCtxEq.symm ▸ hΓ_Pre_tgt) hbase_aux
  rw [hauxCtxEq] at hEq_Pre
  have htr_m : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec pref_PM hlen_PM Γ_PM
      (m_prim_rest ++ m_aux_rest) (Δ_mp ++ Δ_ma) :=
    htr_mp.append (by simpa only [pref_PMp] using htr_ma)
  have htr_full : TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil
      (syn.genP ++ M_rest ++ (m_prim_rest ++ m_aux_rest)) (Γ_PM ++ (Δ_mp ++ Δ_ma)) :=
    htr_PM.append (by simpa only [pref_PM, List.map_append, List.nil_append, Tele.nil_append] using htr_m)
  exact ⟨Γ_PM ++ (Δ_mp ++ Δ_ma), htr_full, by simpa only [Tele.append_assoc, Γ_PMp_tgt, Γ_PM_tgt] using hEq_Pre⟩

/-- Restore the full shared recursor prefix `pre = P ++ M ++ m` (`params ++ motives ++ minors`),
yielding `Γ_pre` equivalent to `params{rLs} ++ primaryMotiveBinders ++ auxMotiveBinders ++
publicPrimaryCaseBinders ++ publicAuxCaseBinders`. -/
theorem restore_prefix_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (M_rest m_rest : List (OpenBinderH GenHead))
    (hM_rest :
      let blockLs := syn.universes.map ULevel.param
      let ids := List.ofFn (fun j : Fin (memberCountT b syn.registry) => j)
      let M_gen := ids.map fun j =>
        ((syn.genSorts j).motiveId, OpenTermH.bindRaw false
          ((syn.genSorts j).indices ++ [((syn.genSorts j).majorId,
            OpenTermH.apps (.const (syn.genSorts j).family blockLs)
              (OpenTermH.vars syn.genP ++ OpenTermH.vars (syn.genSorts j).indices))])
          (.sort syn.elim))
      M_gen.mapM (fun p => (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some M_rest)
    (hm_rest :
      let blockLs := syn.universes.map ULevel.param
      let ids := List.ofFn (fun j : Fin (memberCountT b syn.registry) => j)
      let minor := fun (j : Fin (memberCountT b syn.registry)) (gc : GenCtorT (memberCountT b syn.registry)) =>
        let cv := OpenTermH.apps (.const gc.name blockLs) (OpenTermH.vars syn.genP ++ OpenTermH.vars gc.fields)
        let target := OpenTermH.apps (.free (syn.genSorts j).motiveId) (gc.resultIndices ++ [cv])
        let hs := gc.ihs.map fun h =>
          (h.ihId, OpenTermH.bindRaw false h.args
            (OpenTermH.apps (.free (syn.genSorts h.target).motiveId)
              (h.indices ++ [OpenTermH.apps (.free (gc.fields[h.field]).1) (OpenTermH.vars h.args)])))
        (gc.minorId, OpenTermH.bindRaw false (gc.fields ++ hs) target)
      let m_gen := ids.flatMap fun j => (syn.genSorts j).ctors.map (minor j)
      m_gen.mapM (fun p => (restoreExprT syn.genP (restoreMaps b syn ctorNames).template
        (restoreMaps b syn ctorNames).recName p.2).map (p.1, ·)) = some m_rest) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let rLs := recLs P b syn bev hlay
    let rL := recL P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let ids := List.ofFn (fun j : Fin (memberCountT b syn.registry) => j)
    let M_ids := ids.map fun j => (syn.genSorts j).motiveId
    let m_ids := ids.flatMap fun j => (syn.genSorts j).ctors.map GenCtorT.minorId
    M_rest.map Prod.fst = M_ids ∧
    m_rest.map Prod.fst = m_ids ∧
    m_rest.length = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
    ∃ Γ_pre : Ctx (P.ζ.snoc (.inductive ι)) syn.recUniverses.length 0 ι.casesEnd,
      TeleReads E₁ .all ρ₁ syn.recUniverses hnd_rec List.nil rfl .nil (syn.genP ++ M_rest ++ m_rest) Γ_pre ∧
      CtxEquiv E₁ Γ_pre
        ((E₁.get .here).block.params{rLs} ++
          E₁.primaryMotiveBinders .here rLs rL ++
          E₁.auxMotiveBinders .here rLs rL ++
          publicPrimaryCaseBinders E₁ .here rLs dec ++
          publicAuxCaseBinders E₁ .here rLs dec) :=
  restore_prefix_tele_parts P b syn bev hlay ctorNames hctorRows M_rest m_rest hM_rest hm_rest

end MinorAndPrefixBuilders

end Model
