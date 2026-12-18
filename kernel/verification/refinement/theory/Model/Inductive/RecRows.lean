module

public import Model.Inductive.RecGen

/-!
# Generated recursor row correspondence

Builds on `RecGen` (`genCtor_reads_spec`, `restoreExpr_reads_conv`, `auxTemplate_instLamsT_reads`)
and `RecSpec` (`recrHeadSpecWithPerm_wf`, `publicRule_beta_iota`) to establish:
- Section 1: `pi_apps_typed_closed`, `ctorHeadSpec_wf_of_rfe`, `auxTemplate_reads_ctor`,
  `syn_ctor_avoidsPriv`, `genCtor_avoidsPriv`, and `restoreViewsT_unify`.
- Section 2: `TeleReads`, `restoreBindersT_decompose`, and the stage-to-public bridges
  (`blockOf_stage_fields_ctxEquiv`, `blockOf_stage_targetIndex_defeq`,
  `blockOf_stage_recField_inv_aux`, `blockOf_stage_recField_inv_prim`).
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Leap.SessionTheory (FormerEv EntryEv ExitEv CtorEv PubCtorEv SessionHead AuxKeyAt
  DExpr ContainerAt ReplaceBodyAt ReplaceCtorsAt ReplaceQueueAt sessionLitSupport
  famAxSigs famAxPrefix famAxHeadOf sigsPrefix_eq
  teleTake teleAt closedTele
  RowFieldExchange posFields CtxEquiv rowFieldExchange_map)
open Layered.Check (famIndTerm famAuxTerm auxParams_here_var CtxEquivNoRec)
open Leap.SessionTheory (ctxEquiv_refl typeEq_map_ctx ctxEquiv_get_eq ctxEquiv_transport_all ctxEquiv_wf_left ctxEquiv_symm)

/-! ### 1. `pi_apps_typed_closed`, `ctorHeadSpec_wf_of_rfe`, `auxTemplate_reads_ctor`, `genCtor_avoidsPriv`, and `restoreViewsT_unify` -/

/-- Applying a term of closed Π-type `(Δ.pi ret).wkClosed` to a `SubstWF` tuple `xs : Fin k → Expr`
gives `f.apps xs : ret.subst xs`. -/
theorem pi_apps_typed_closed {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ 0 k} {ret : Expr ζ ℓ k} {f : Expr ζ ℓ n} {xs : Fin k → Expr ζ ℓ n},
      (E[Γ] ⊢ ok) →
      (E[Γ] ⊢ f : (Δ.pi ret).wkClosed) →
      (E[Γ] ⊢ xs ⊣ Δ) →
      (E[Γ] ⊢ f.apps xs : ret.subst xs) := by
  intro k Δ
  induction Δ with
  | nil =>
    intro ret f xs _ hf _
    have hsub : xs = fun v => Expr.var (Fin.elim0 v) := funext fun v => v.elim0
    simpa [Ctx.pi, Tele.foldr, Expr.apps_zero, Expr.wkClosed_eq_rename, ← Expr.subst_vars, hsub] using hf
  | snoc Δ₀ A ih =>
    rename_i m
    intro ret f xs hΓ hf hxs
    let xsInit : Fin m → Expr ζ ℓ n := fun i => xs i.castSucc
    have hpre : Subst.precomp xs (Ren.wkFrom m) = xsInit :=
      funext fun v => by simp [Subst.precomp, Ren.wkFrom, xsInit, v.isLt]
    have hxsInit : E[Γ] ⊢ xsInit ⊣ Δ₀ := fun i => by
      have hi := hxs i.castSucc
      rw [Ctx.get_castSucc] at hi
      unfold Expr.wk Expr.wkFrom at hi
      rw [Expr.rename_subst, hpre] at hi
      exact hi
    have hfn : E[Γ] ⊢ f.apps xsInit : (Expr.forallE A ret).subst xsInit :=
      ih (ret := .forallE A ret) (xs := xsInit) hΓ hf hxsInit
    have hlast : E[Γ] ⊢ xs (Fin.last m) : A.subst xsInit := by
      have hl := hxs (Fin.last m)
      rw [Ctx.get_last] at hl
      unfold Expr.wk Expr.wkFrom at hl
      rw [Expr.rename_subst, hpre] at hl
      exact hl
    obtain ⟨_, hPiSort⟩ := hfn.regular
    obtain ⟨⟨_, hAty⟩, ⟨_, hRetTy⟩⟩ := Defeq.forallE_inv hPiSort
    have hinst : E[Γ] ⊢ (ret.subst (Subst.lift xsInit)).inst (xs (Fin.last m)) : .sort _ :=
      hRetTy.substitution fun v => by
        cases v using Fin.lastCases with
        | last => simpa [Subst.extend_last, Ctx.get_last, Expr.wk_subst_extend, Expr.subst_id] using hlast
        | cast w =>
          rw [Subst.extend_castSucc, Ctx.get_castSucc, Expr.wk_subst_extend, Expr.subst_id]
          exact hΓ.var w
    have happ := Defeq.appDF hAty hRetTy hfn hlast hinst
    rw [Expr.apps_last]
    have hsubEq : (ret.subst (Subst.lift xsInit)).inst (xs (Fin.last m)) = ret.subst xs := by
      rw [Expr.inst_subst_lift]
      congr 1; funext v
      cases v using Fin.lastCases with
      | last => simp [Subst.extend_last]
      | cast w => simp [Subst.extend_castSucc, xsInit]
    rwa [hsubEq] at happ

/-- Well-formedness of `ctorHeadSpec` at any universe instantiation `ls`, directly from `RowFieldExchange`. -/
theorem ctorHeadSpec_wf_of_rfe {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ι : IndSig}
    (η : Head ζ (.inductive ι)) (dec : IndBlockDecor E η)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (hrfe : RowFieldExchange E η dec (.inl s) c) :
    let H := ctorHeadSpec E η s c ls (dec.ctorPerm (.inl s) c) ((dec.srcFields (.inl s) c){ls})
    (E[H.tele] ⊢ ok) ∧ (E[H.tele] ⊢ H.body : H.ret) := by
  intro H
  have hpubWF : E[(E.get η).block.params{ls} ++ (dec.srcFields (.inl s) c){ls}] ⊢ ok := by
    have h1 := hrfe.1.instLevel ls
    rwa [Ctx.instL_append] at h1
  have htoPubWF : E[(E.get η).block.params{ls} ++ (dec.srcFields (.inl s) c){ls}] ⊢
      (dec.ctorPerm (.inl s) c).toSubst ⊣
      ((E.get η).block.params{ls} ++
        ((((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..))) := by
    have hposEq : (posFields E η (.inl s) c){ls} =
        (((E.get η).block.ctors s c).fieldTele (E.get η).block η ls .var).castEnd (Nat.add_assoc ..) := by
      dsimp only [posFields]
      have hcastInst : ∀ {a b₁ b₂ : Nat} (h : b₁ = b₂) (Δ : Ctx ζ ι.nlevels a b₁),
          (Δ.castEnd h){ls} = (Δ{ls}).castEnd h := by
        intro _ _ _ h _; subst h; rfl
      rw [hcastInst]
      congr 1
      have h1 := ((E.get η).block.ctors s c).fieldTele_instL (I := (E.get η).block) (η := η) (ls := Level.param) (ps := .var) (ls' := ls)
      have hls' : (Level.param : Param ι.nlevels → Level ι.nlevels){ls} = ls := funext fun _ => rfl
      have hps : (fun q : Fin ι.nparams => (Expr.var q : Expr ζ ι.nlevels ι.nparams)){ls} = .var := rfl
      rw [hls', hps] at h1
      exact h1
    have hsubEq : (fun v : Var (ι.nparams + ι.allCtorArity (.inl s) c) =>
        (if h : v.val < ι.nparams then (Expr.var v : Expr ζ ι.nlevels _)
         else .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by omega⟩).val,
           by have := ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by omega⟩).isLt; omega⟩){ls}) =
        (dec.ctorPerm (.inl s) c).toSubst := by
      funext v; by_cases hv : v.val < ι.nparams
      · simp [hv, Perm.toSubst, Perm.toRen]
      · simp [hv, Perm.toSubst, Perm.toRen]
    intro v
    have hv := (hrfe.2.2.1 v).instLevel ls
    have hget := Ctx.get_instL ls ((E.get η).block.params ++ posFields E η (.inl s) c) v
    rw [Ctx.instL_append, Expr.instL_subst, hget, Ctx.instL_append, hposEq] at hv
    have hv' : (dec.ctorPerm (.inl s) c).toSubst v =
        (if h : v.val < ι.nparams then (Expr.var v : Expr ζ ι.nlevels _)
         else .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by
           have hlt := v.isLt; exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) hlt⟩).val,
           by have hlt := ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by
             exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) v.isLt⟩).isLt
              exact Nat.add_lt_add_left hlt ι.nparams⟩){ls} :=
      (congrFun hsubEq v).symm
    rw [← hv'] at hv
    convert hv using 2
    exact hsubEq.symm
  exact ctorHeadSpec_wf_of_subst hE hpubWF htoPubWF

/-- Container constructor row lookup and `auxTemplate_instLamsT_reads` specialization for
`(ctorNames a)[c]`. -/
theorem auxTemplate_reads_ctor (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (hctorRows : ∀ a, ∃ row ∈ P.rows, row.name = (syn.registry[a]).key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ρ₁ := blockRoles P b syn bev
    let rLs := recLs P b syn bev hlay
    let hnd_rec := recUniverses_nodup P b syn hlay
    let e := bev.entry a
    let dec_aux := (bev.entryDecor a).map (Env.Prefix.step (entry := .inductive I) .refl)
    let us' : Fin e.J.nlevels → Level syn.recUniverses.length := fun k => (e.us k){rLs}
    let H := ctorHeadSpec E₁ (.there e.η) e.sort c us'
      (dec_aux.ctorPerm (.inl e.sort) c) ((dec_aux.srcFields (.inl e.sort) c){us'})
    ∃ (hcLen : c.val < (ctorNames a).length),
      (ρ₁.coord ((ctorNames a)[c.val]'hcLen) = some (.ctor (.there e.η) e.sort c)) ∧
      (∀ {n_ctx m_ctx : Nat}
        {Ξ : LocalContext (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx m_ctx}
        {φ : Nat → Option (Var n_ctx)}
        {vs : List GenTerm} {ts : List Term}
        (_hvsLen : vs.length = bev.fe.np)
        (_hvsTerm : List.Forall₂ (fun g t => GenTerm.toTerm? g = some t) vs ts)
        {ps_raw : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.recUniverses.length n_ctx}
        (_hΓ : E₁[Ξ.toCtx] ⊢ ok)
        (_hvsRd : ∀ q : Fin bev.fe.np,
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec Ξ φ
            (ts[q.val]'(by rw [← _hvsTerm.length_eq, _hvsLen]; exact q.isLt)) (ps_raw q))
        (_hps : E₁[Ξ.toCtx] ⊢ (fun q => (ps_raw q).subst Ξ.letSubst) ⊣
          (E₁.get .here).block.params{rLs}),
        ∃ g_res : GenTerm, ∃ t_res : Term,
          instLamsT (OpenTermH.bindRaw true syn.genP
            (auxTemplate syn.genP (syn.registry[a]).key ((ctorNames a)[c.val]'hcLen))) vs = some g_res ∧
          GenTerm.toTerm? g_res = some t_res ∧
          Reads E₁ .all ρ₁ syn.recUniverses hnd_rec Ξ φ t_res
            (H.term.wkClosed.apps fun q => ((auxParams P b syn bev a q){rLs}).subst ps_raw)) := by
  intro I E₁ ρ₁ rLs hnd_rec e dec_aux us' H
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hB := hE₁.inductiveWF .here
  have hext := blockRoles_extends P b syn bev
  obtain ⟨rC, hrCmem, hrCnm, _, _, _, _, _, _, _, _, hrCkind⟩ := hctorRows a
  obtain ⟨_, _, _, _, hrco, _, _, _, _, _, hrf, _, _, _⟩ := P.denotes.reads rC hrCmem
  obtain ⟨ιC, ηC, sC, decC, hrcEq, hdecC, _, _, _, ⟨hctLen, hctCoords⟩, _, hrfeC, _, _⟩ :=
    hrf _ _ _ _ _ _ _ _ _ hrCkind
  have hcoE := (bev.reads.2.2.2.2.2.1 a).1
  rw [← hrCnm, hrco, hrcEq] at hcoE
  cases hcoE
  have hdecEq : decC = bev.entryDecor a := by
    have h1 := bev.entryDecor_eq a
    rw [hdecC] at h1; exact Option.some.inj h1
  subst hdecEq
  have hcLen : c.val < (ctorNames a).length := by rw [hctLen]; exact c.isLt
  have hcoC0 : P.ρ.coord ((ctorNames a)[c.val]'hcLen) = some (.ctor e.η e.sort c) := by
    simpa [Fin.eta] using hctCoords c.val hcLen
  have hcoC1 : ρ₁.coord ((ctorNames a)[c.val]'hcLen) = some (.ctor (.there e.η) e.sort c) :=
    hext.coord_mono _ _ hcoC0
  have hdec1 : ρ₁.indDecor (.there e.η) = some dec_aux :=
    hext.indDecor_mono e.η (bev.entryDecor a) hdecC
  refine ⟨hcLen, hcoC1, ?_⟩
  intro n_ctx m_ctx Ξ φ vs ts hvsLen hvsTerm ps_raw hΓ hvsRd hps
  have hhd : ρ₁.head ((ctorNames a)[c.val]'hcLen)
      (List.ofFn fun k : Fin e.J.nlevels => (e.us k){rLs}) = some H.term := by
    simp only [Roles.head, Bind.bind, Option.bind, hcoC1, Roles.denote, hdec1,
      listToFinFun, List.length_ofFn, ↓reduceDIte, pure, Option.some.injEq]
    dsimp only [H, us']
    congr 1; congr 1
    · funext k; simp
    · congr 1; funext k; simp
  have hParamsEq : (E₁.get .here).block.params = bev.fe.params.map (.step .refl) := rfl
  have hΓ_params : E₁[(bev.fe.params.map (.step .refl)){rLs}] ⊢ ok := by
    have h1 := hB.params.instLevel (Q := fun _ => True) rLs fun _ => trivial
    rw [hParamsEq] at h1
    simpa using h1.appendCtxWF .nil
  have hbaseTy : ∃ T_base, E₁[(bev.fe.params.map (.step .refl)){rLs}] ⊢
      (H.term.wkClosed.apps fun q => (auxParams P b syn bev a q){rLs}) : T_base := by
    have hrfe1 : RowFieldExchange E₁ (.there e.η) dec_aux (.inl e.sort) c :=
      rowFieldExchange_map (Env.Prefix.step (entry := .inductive I) .refl) (hrfeC c)
    have ⟨hHtele, hHbody⟩ := ctorHeadSpec_wf_of_rfe hE₁ (.there e.η) dec_aux e.sort c us' hrfe1
    have hHty : E₁[(bev.fe.params.map (.step .refl)){rLs}] ⊢ H.term.wkClosed :
        (((E₁.get (.there e.η)).block.params{us'}).pi
          (((dec_aux.srcFields (.inl e.sort) c){us'}).pi H.ret)).wkClosed := by
      have h1 := H.term_hasType hHtele hHbody (Γ := (bev.fe.params.map (.step .refl)){rLs})
      dsimp only [HeadSpec.type, H, ctorHeadSpec] at h1
      rwa [tele_append_pi] at h1
    have hAuxSub : E₁[(bev.fe.params.map (.step .refl)){rLs}] ⊢
        (fun q => (auxParams P b syn bev a q){rLs}) ⊣ (E₁.get (.there e.η)).block.params{us'} := by
      apply params_substWF
      intro q
      have h1 := (auxSort_params_typed P b syn bev a q).mono (K₂ := .all) (fun _ _ _ => trivial)
      have h2 := h1.instLevel rLs
      have hpt : ((E₁.get (.there e.η)).block.paramType e.us (auxParams P b syn bev a) q){rLs} =
          (E₁.get (.there e.η)).block.paramType us' (fun q => (auxParams P b syn bev a q){rLs}) q := by
        unfold Inductive.paramType
        rw [Expr.instL_subst, Expr.instL_instL]
        rfl
      change E₁[(bev.fe.params.map (.step .refl)){rLs}] ⊢
        (auxParams P b syn bev a q){rLs} :
        ((E₁.get (.there e.η)).block.paramType e.us (auxParams P b syn bev a) q){rLs} at h2
      rwa [hpt] at h2
    exact ⟨_, pi_apps_typed_closed hΓ_params hHty hAuxSub⟩
  exact auxTemplate_instLamsT_reads P b syn bev hlay a _ _ hhd hvsLen hvsTerm hΓ hvsRd hps hbaseTy

/-! #### `AvoidsPriv` for all members (primary and auxiliary) and `genCtor_avoidsPriv` -/

/-- `GenTerm` analogue of `OpenTermH.AvoidsPriv`: no `.const (.name (priv a))`, `.proj (.name (priv a))`,
or literal-used name equal to `priv a`. -/
def genTermAvoidsPriv (priv : Nat → Name) : GenTerm → Prop
  | .bound _ | .free _ | .sort _ => True
  | .const (.name n) _ => ∀ a, n ≠ priv a
  | .const _ _ => True
  | .app f a | .lam f a | .pi f a => genTermAvoidsPriv priv f ∧ genTermAvoidsPriv priv a
  | .letE A v b => genTermAvoidsPriv priv A ∧ genTermAvoidsPriv priv v ∧ genTermAvoidsPriv priv b
  | .proj (.name n) _ s => (∀ a, n ≠ priv a) ∧ genTermAvoidsPriv priv s
  | .proj _ _ s => genTermAvoidsPriv priv s
  | .natLit k => ∀ nm ∈ natLitUsedNames k, ∀ a, nm ≠ priv a
  | .strLit s => ∀ nm ∈ strLitUsedNames s, ∀ a, nm ≠ priv a

theorem genTermAvoidsPriv_toGen_iff {priv : Nat → Name} :
    ∀ {e : OpenTerm}, genTermAvoidsPriv priv (OpenTerm.toGen e) ↔ e.AvoidsPriv priv
  | .bound _ | .free _ | .sort _ => Iff.rfl
  | .natLit _ => Iff.rfl
  | .strLit _ => Iff.rfl
  | .const (.name _) _ => Iff.rfl
  | .const (.priv _) _ => Iff.rfl
  | .app f a | .lam f a | .pi f a =>
    and_congr (genTermAvoidsPriv_toGen_iff (e := f)) (genTermAvoidsPriv_toGen_iff (e := a))
  | .letE A v b =>
    and_congr (genTermAvoidsPriv_toGen_iff (e := A))
      (and_congr (genTermAvoidsPriv_toGen_iff (e := v)) (genTermAvoidsPriv_toGen_iff (e := b)))
  | .proj (.name _) _ s => and_congr Iff.rfl (genTermAvoidsPriv_toGen_iff (e := s))
  | .proj (.priv _) _ s => genTermAvoidsPriv_toGen_iff (e := s)

theorem genTermAvoidsPriv_mapVars {priv : Nat → Name}
    {onB onF : Nat → Nat → GenTerm}
    (hB : ∀ d i, genTermAvoidsPriv priv (onB d i))
    (hF : ∀ d x, genTermAvoidsPriv priv (onF d x))
    {d : Nat} {e : GenTerm} (he : genTermAvoidsPriv priv e) :
    genTermAvoidsPriv priv (e.mapVars onB onF d) := by
  induction e generalizing d with
  | bound i => exact hB d i
  | free x => exact hF d x
  | sort _ => trivial
  | natLit _ | strLit _ | const _ _ => exact he
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => exact ⟨ih1 he.1, ih2 he.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 he.1, ih2 he.2.1, ih3 he.2.2⟩
  | proj hd _ _ ih =>
    cases hd with
    | name _ => exact ⟨he.1, ih he.2⟩
    | privFam _ | privCtor _ _ | privRec _ => exact ih he

theorem genTermAvoidsPriv_abstractAt_iff {priv : Nat → Name} {x d : Nat} :
    ∀ {e : GenTerm}, genTermAvoidsPriv priv (e.abstractAt x d) ↔ genTermAvoidsPriv priv e
  | .bound _ => Iff.rfl
  | .free y => by unfold OpenTermH.abstractAt OpenTermH.mapVars; split <;> simp [genTermAvoidsPriv]
  | .sort _ | .natLit _ | .strLit _ | .const _ _ => Iff.rfl
  | .app f a | .lam f a | .pi f a =>
    and_congr (genTermAvoidsPriv_abstractAt_iff (e := f)) (genTermAvoidsPriv_abstractAt_iff (e := a))
  | .letE A v b =>
    and_congr (genTermAvoidsPriv_abstractAt_iff (e := A))
      (and_congr (genTermAvoidsPriv_abstractAt_iff (e := v)) (genTermAvoidsPriv_abstractAt_iff (e := b)))
  | .proj (.name _) _ s => and_congr Iff.rfl (genTermAvoidsPriv_abstractAt_iff (e := s))
  | .proj (.privFam _) _ s | .proj (.privCtor _ _) _ s | .proj (.privRec _) _ s =>
    genTermAvoidsPriv_abstractAt_iff (e := s)

theorem genTermAvoidsPriv_abstractRev_iff {priv : Nat → Name} :
    ∀ {xs : List Nat} {d : Nat} {e : GenTerm},
      genTermAvoidsPriv priv (e.abstractRev xs d) ↔ genTermAvoidsPriv priv e
  | [], _, _ => Iff.rfl
  | x :: xs, d, e => by
    simp only [OpenTermH.abstractRev]
    exact genTermAvoidsPriv_abstractAt_iff.trans
      (genTermAvoidsPriv_abstractRev_iff (xs := xs) (d := d) (e := e))

theorem avoidsPriv_abstractRev_iff {priv : Nat → Name} {xs : List Nat} {d : Nat} {e : OpenTerm} :
    (e.abstractRev xs d).AvoidsPriv priv ↔ e.AvoidsPriv priv := by
  rw [← genTermAvoidsPriv_toGen_iff, ← genTermAvoidsPriv_toGen_iff,
    show OpenTerm.toGen (e.abstractRev xs d) = (OpenTerm.toGen e).abstractRev xs d from
      (OpenTermH.abstractRev_mapHead SessionHead.toGen xs d e).symm]
  exact genTermAvoidsPriv_abstractRev_iff

theorem genTermAvoidsPriv_shift {priv : Nat → Name} {n : Nat} {e : GenTerm}
    (he : genTermAvoidsPriv priv e) : genTermAvoidsPriv priv (e.shift n) := by
  unfold OpenTermH.shift
  exact genTermAvoidsPriv_mapVars (fun _ _ => by change True; trivial) (fun _ _ => by change True; trivial) he

theorem genTermAvoidsPriv_substOne {priv : Nat → Name} {e v : GenTerm} {d : Nat}
    (he : genTermAvoidsPriv priv e) (hv : genTermAvoidsPriv priv v) :
    genTermAvoidsPriv priv (e.substOne v d) := by
  unfold OpenTermH.substOne
  apply genTermAvoidsPriv_mapVars _ (fun _ _ => by change True; trivial) he
  intro d' i
  by_cases h1 : i < d'
  · simp [h1]; trivial
  · by_cases h2 : i = d'
    · simp [h2]; exact genTermAvoidsPriv_shift hv
    · simp [h1, h2]; trivial

/-- `genTermAvoidsPriv` after peeling `n` leading `Π` domains (ignores the first `n` domains). -/
def genTermAvoidsPrivAfter (priv : Nat → Name) : Nat → GenTerm → Prop
  | 0, e => genTermAvoidsPriv priv e
  | n + 1, .pi _ B => genTermAvoidsPrivAfter priv n B
  | _ + 1, _ => True

theorem genTermAvoidsPrivAfter_abstractAt {priv : Nat → Name} :
    ∀ {n x d : Nat} {e : GenTerm},
      genTermAvoidsPrivAfter priv n e → genTermAvoidsPrivAfter priv n (e.abstractAt x d) := by
  intro n; induction n with
  | zero => intro _ _ _ h; exact genTermAvoidsPriv_abstractAt_iff.mpr h
  | succ n ihn =>
    intro x d e h
    cases e with
    | pi _ B => exact ihn h
    | free _ => unfold OpenTermH.abstractAt OpenTermH.mapVars; split <;> trivial
    | bound _ | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ => trivial

theorem genTermAvoidsPrivAfter_substOne {priv : Nat → Name} :
    ∀ {n d : Nat} {e v : GenTerm},
      genTermAvoidsPrivAfter priv n e → genTermAvoidsPriv priv v →
      genTermAvoidsPrivAfter priv n (e.substOne v d) := by
  intro n; induction n with
  | zero => intro _ _ _ he hv; exact genTermAvoidsPriv_substOne he hv
  | succ n ihn =>
    intro d e v he hv
    cases e with
    | pi _ B => exact ihn he hv
    | bound i =>
      have h1 : genTermAvoidsPriv priv ((OpenTermH.bound (Hd := GenHead) i).substOne v d) :=
        genTermAvoidsPriv_substOne trivial hv
      have hdown : ∀ (k : Nat) (t : GenTerm), genTermAvoidsPriv priv t → genTermAvoidsPrivAfter priv k t := by
        intro k; induction k with
        | zero => intro _ h; exact h
        | succ k ihk => intro t ht; cases t with | pi _ B => exact ihk B ht.2 | _ => trivial
      exact hdown (n + 1) _ h1
    | free _ | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ => trivial

theorem genTermAvoidsPriv_openPis_after {priv : Nat → Name} :
    ∀ {vs : List GenTerm} {t rhs : GenTerm},
      OpenTermH.openPis t vs = some rhs →
      genTermAvoidsPrivAfter priv vs.length t →
      (∀ v ∈ vs, genTermAvoidsPriv priv v) →
      genTermAvoidsPriv priv rhs
  | [], _, _, hop, ht, _ => by cases hop; exact ht
  | v :: vs, .pi _ B, _, hop, ht, hvs =>
    genTermAvoidsPriv_openPis_after (vs := vs) hop
      (genTermAvoidsPrivAfter_substOne (n := vs.length) (e := B) ht (hvs v (List.mem_cons_self ..)))
      (fun w hw => hvs w (List.mem_cons_of_mem v hw))
  | _ :: _, .bound _, _, hop, _, _ | _ :: _, .free _, _, hop, _, _
  | _ :: _, .sort _, _, hop, _, _ | _ :: _, .const _ _, _, hop, _, _
  | _ :: _, .app _ _, _, hop, _, _ | _ :: _, .lam _ _, _, hop, _, _
  | _ :: _, .letE _ _ _, _, hop, _, _ | _ :: _, .proj _ _ _, _, hop, _, _
  | _ :: _, .natLit _, _, hop, _, _ | _ :: _, .strLit _, _, hop, _, _ => by cases hop

theorem genTermAvoidsPrivAfter_bindRaw {priv : Nat → Name} :
    ∀ {bs : List (OpenBinderH GenHead)} {body : GenTerm},
      genTermAvoidsPriv priv body →
      genTermAvoidsPrivAfter priv bs.length (OpenTermH.bindRaw false bs body)
  | [], _, h => h
  | (x, _) :: bs, body, h => by
    simp only [List.length_cons, OpenTermH.bindRaw, OpenTermH.abstractOne_eq_abstractAt]
    exact genTermAvoidsPrivAfter_abstractAt (genTermAvoidsPrivAfter_bindRaw h)

theorem genTermAvoidsPriv_bindRaw_iff {priv : Nat → Name} {isLam : Bool} :
    ∀ {bs : List (OpenBinderH GenHead)} {body : GenTerm},
      genTermAvoidsPriv priv (OpenTermH.bindRaw isLam bs body) ↔
        (∀ x ∈ bs, genTermAvoidsPriv priv x.2) ∧ genTermAvoidsPriv priv body
  | [], body => by simp [OpenTermH.bindRaw]
  | (id, A) :: bs, body => by
    simp only [OpenTermH.bindRaw, List.mem_cons, forall_eq_or_imp]
    cases isLam with
    | false =>
      change (genTermAvoidsPriv priv A ∧ genTermAvoidsPriv priv ((OpenTermH.bindRaw false bs body).abstractOne id)) ↔ _
      rw [OpenTermH.abstractOne_eq_abstractAt, genTermAvoidsPriv_abstractAt_iff, genTermAvoidsPriv_bindRaw_iff]
      tauto
    | true =>
      change (genTermAvoidsPriv priv A ∧ genTermAvoidsPriv priv ((OpenTermH.bindRaw true bs body).abstractOne id)) ↔ _
      rw [OpenTermH.abstractOne_eq_abstractAt, genTermAvoidsPriv_abstractAt_iff, genTermAvoidsPriv_bindRaw_iff]
      tauto

theorem genTermAvoidsPriv_apps_iff {priv : Nat → Name} {f : GenTerm} :
    ∀ {xs : List GenTerm},
      genTermAvoidsPriv priv (OpenTermH.apps f xs) ↔
        genTermAvoidsPriv priv f ∧ ∀ x ∈ xs, genTermAvoidsPriv priv x
  | [] => by simp [OpenTermH.apps]
  | x :: xs => by
    simp only [OpenTermH.apps, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    change genTermAvoidsPriv priv (OpenTermH.apps (.app f x) xs) ↔ _
    rw [genTermAvoidsPriv_apps_iff]
    simp only [genTermAvoidsPriv]
    tauto

theorem avoidsPriv_of_close_toOpen {priv : Nat → Name} :
    ∀ {e : OpenTerm}, (OpenTerm.close priv e).toOpen.AvoidsPriv priv → e.AvoidsPriv priv
  | .bound _, _ | .free _, _ | .sort _, _ => trivial
  | .natLit _, h | .strLit _, h => h
  | .const (.name _) _, h => h
  | .const (.priv _) _, _ => trivial
  | .app _ _, ⟨h1, h2⟩ => ⟨avoidsPriv_of_close_toOpen h1, avoidsPriv_of_close_toOpen h2⟩
  | .lam _ _, ⟨h1, h2⟩ => ⟨avoidsPriv_of_close_toOpen h1, avoidsPriv_of_close_toOpen h2⟩
  | .pi _ _, ⟨h1, h2⟩ => ⟨avoidsPriv_of_close_toOpen h1, avoidsPriv_of_close_toOpen h2⟩
  | .letE _ _ _, ⟨h1, h2, h3⟩ =>
    ⟨avoidsPriv_of_close_toOpen h1, avoidsPriv_of_close_toOpen h2, avoidsPriv_of_close_toOpen h3⟩
  | .proj (.name _) _ _, ⟨h1, h2⟩ => ⟨h1, avoidsPriv_of_close_toOpen h2⟩
  | .proj (.priv a) _ _, h => absurd rfl (h.1 a)

theorem avoidsPriv_fieldWalk (P : Pred) {priv : Nat → Name}
    (hnone : ∀ a, P.ρ.coord (priv a) = none)
    {unary binary : List Name} {Avoid Indep : OpenTerm → Prop} {t : OpenTerm}
    {args : List OpenBinderT} {ex : OpenTerm}
    (hfw : FieldWalkT P.rows Avoid Indep unary binary t args ex)
    (ht : t.AvoidsPriv priv) :
    (∀ a ∈ args, a.2.AvoidsPriv priv) ∧
    ex.AvoidsPriv priv := by
  induction hfw with
  | done => exact ⟨fun _ h => (by cases h), ht⟩
  | expose hexp _ ih =>
    exact ih (avoidsPriv_exposeStep P hnone hexp ht)
  | peel hun _ _ _ ih =>
    have hA := avoidsPriv_unannotates hun ht.1
    have ⟨ha, hex⟩ := ih (avoidsPriv_substOne ht.2 trivial)
    refine ⟨fun x hx => ?_, hex⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hA
    · exact ha x hx'

/-- Every auxiliary expanded constructor's opened fields and return term avoid `.name (bev.priv a)`. -/
theorem aux_fields_ret_avoidsPriv (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let j := Fin.natAdd b.types.length a
    let cExp := c.cast (bev.dims_aux_ctors a)
    (∀ f ∈ syn.fields j cExp, f.2.AvoidsPriv bev.priv) ∧
    (syn.ret j cExp).AvoidsPriv bev.priv := by
  intro j cExp
  have hregNe : syn.registry ≠ [] := fun h => by have := a.isLt; simp [h] at this
  have hpubNone : ∀ a', (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord (bev.priv a') = none := by
    intro a'
    apply axRoles_coord_none
    · exact coord_none_of_not_mem_rows P (bev.priv_fresh a').1
    · intro s' _ hEq; exact absurd (hEq ▸ primNamesFn_mem_blockRowNames b syn s') (bev.priv_fresh a').2
  have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
  have hExpRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
  obtain ⟨rD, bodyD, hrD, hpeel, hout⟩ := hExpRoot.2 hregNe
  have hSeeds := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRQ := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSeedsLen : syn.seeds.length = b.types.length := hSeeds.length_eq.symm
  obtain ⟨_, hoOut, σc, τc, _, _, hct⟩ :=
    (ReplaceQueueAt.full_spec hRQ).2.2.2 a.val (Nat.zero_le _) a.isLt
  have hoOut' : b.types.length + a.val < syn.outss.length := by simpa [hSeedsLen] using hoOut
  obtain ⟨_, _, ctorTree, peeled, copied, rc, _, _, _, _, hcSpec,
    _, _, _, _, _, hrcTree, hpeelC, hcopyC, hspecEq, hrdC, _, _, _⟩ :=
    aux_container_ctor_spec P b syn bev hlay a c
  have hcOut : c.val < (syn.outss[b.types.length + a.val]'hoOut').length := by
    have h1 := (ReplaceCtorsAt.delta_spec hct).1
    simp only [hSeedsLen, List.length_nil, Nat.sub_zero] at h1
    rw [h1]; exact hcSpec
  have hct' : ReplaceCtorsAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
      sessionLitSupport b.params (syn.universes.map .param)
      (syn.registry[a]).specializedCtorBodies σc (syn.outss[b.types.length + a.val]'hoOut') τc := by
    simpa [hSeedsLen] using hct
  obtain ⟨_, _, _, _, _, hrb⟩ := ReplaceCtorsAt.getElem hct' hcSpec hcOut
  -- `rc.type` avoids `bev.priv`, so `ctorTree → peeled → copied → specializedCtorBodies[c] → outss[p+a][c]` all avoid `bev.priv`!
  have hrcAv : rc.type.toOpen.AvoidsPriv bev.priv :=
    avoidsPriv_of_reads (fun a' => coord_none_of_not_mem_rows P (bev.priv_fresh a').1) hrdC
  have hpeelAv : (OpenTerm.ofDExpr peeled).AvoidsPriv bev.priv :=
    avoidsPriv_of_dexpr_peelPis hpeelC (avoidsPriv_ofDExpr_of_toClosedDExpr hrcTree hrcAv)
  have hcopyAv : (OpenTerm.ofDExpr copied).AvoidsPriv bev.priv :=
    avoidsPriv_of_dexpr_copyLevels hcopyC hpeelAv
  have hparamsAv : ∀ p ∈ (syn.registry[a]).key.abstractedParams, (OpenTerm.ofDExpr p).AvoidsPriv bev.priv := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨_, _, hargsLen, hargsRd⟩ := bev.reads.2.2.2.2.2.1 a
    have hi' : i < (bev.entry a).J.nparams := by
      have h1 := hargsLen; simp only [List.length_map] at h1; omega
    have hr := (hargsRd ⟨i, hi'⟩).1
    have h1 := avoidsPriv_of_close_toOpen (avoidsPriv_of_reads hpubNone hr)
    simpa only [List.getElem_map] using h1
  have hspecAv : (OpenTerm.ofDExpr ((syn.registry[a]).specializedCtorBodies[c.val]'hcSpec)).AvoidsPriv bev.priv := by
    rw [hspecEq]
    exact avoidsPriv_of_dexpr_instTerms (fun x hx => hparamsAv x hx) hcopyAv
  have hOutEq : (syn.outss[b.types.length + a.val]'hoOut')[c.val]'hcOut = bodyD := by
    have hstep : (syn.outss[j.val]?).bind (·[cExp.val]?) =
        some ((syn.outss[b.types.length + a.val]'hoOut')[c.val]'hcOut) := by
      change (syn.outss[b.types.length + a.val]?).bind (·[c.val]?) = _
      rw [List.getElem?_eq_getElem hoOut', Option.bind_some, List.getElem?_eq_getElem hcOut]
    rw [hstep] at hout; exact Option.some.inj hout
  have hBodyDAv : (OpenTerm.ofDExpr bodyD).AvoidsPriv bev.priv := by
    rw [← hOutEq]; exact avoidsPriv_of_replaceBody (fun a' => ⟨a', rfl⟩) hrb hspecAv
  have hPrmLen : (syn.ctorParams j cExp).length = b.params := by
    have h1 := hOpen.1; have h2 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have := congrArg List.length h1; simp at this; omega
  rw [hOpen.2.1] at hrD
  rw [← hPrmLen] at hpeel
  exact avoidsPriv_of_bindRaw (avoidsPriv_of_peelPis_bindRaw (syn.ctorParams j cExp) _ hrD hpeel hBodyDAv)

/-- Every expanded constructor's fields, unannotated fields, return term, recursive field args,
tails, and exit indices avoid `.name (bev.priv a')` — for BOTH primary and auxiliary members. -/
theorem syn_ctor_avoidsPriv (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val)) :
    (∀ f ∈ syn.fields j c, f.2.AvoidsPriv bev.priv) ∧
    (∀ u ∈ syn.unannotated j c, u.AvoidsPriv bev.priv) ∧
    (syn.ret j c).AvoidsPriv bev.priv ∧
    (∀ g,
      (∀ a ∈ syn.args j c g, a.2.AvoidsPriv bev.priv) ∧
      (syn.tails j c g).AvoidsPriv bev.priv ∧
      match syn.exits j c g with
      | .ordinary => True
      | .recursive _ idxs => ∀ x ∈ idxs, x.AvoidsPriv bev.priv) := by
  have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c
  have hFW := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j c
  have ⟨hFieldsAv, hRetAv⟩ :
      (∀ f ∈ syn.fields j c, f.2.AvoidsPriv bev.priv) ∧
      (syn.ret j c).AvoidsPriv bev.priv := by
    have hgo : ∀ (j' : Fin (memberCountT b syn.registry)) (c' : Fin (ctorsOfT syn.outss j'.val)),
        j' = j → (j'.val = j.val → c'.val = c.val) →
        ((∀ f ∈ syn.fields j' c', f.2.AvoidsPriv bev.priv) ∧ (syn.ret j' c').AvoidsPriv bev.priv) →
        (∀ f ∈ syn.fields j c, f.2.AvoidsPriv bev.priv) ∧ (syn.ret j c).AvoidsPriv bev.priv := by
      intro j' c' hj' hc' h; subst hj'; have : c' = c := Fin.ext (hc' rfl); subst this; exact h
    by_cases hj : j.val < b.types.length
    · let s : Fin b.types.length := ⟨j.val, hj⟩
      let c₀ : Fin (b.types[s]).ctors.length := c.cast (bev.dims_prim_ctors s).symm
      exact hgo (Fin.castAdd syn.registry.length s) (c₀.cast (bev.dims_prim_ctors s))
        (Fin.ext rfl) (fun _ => rfl) (primary_fields_ret_avoidsPriv P b syn bev hlay s c₀)
    · let a : Fin syn.registry.length := ⟨j.val - b.types.length, by
        have h1 := j.isLt; unfold memberCountT at h1; omega⟩
      let c₀ : Fin ((bev.entry a).J.nctors (bev.entry a).sort) :=
        ⟨c.val, by
          have h1 := bev.dims_aux_ctors a
          have h2 := c.isLt
          have hja : b.types.length + a.val = j.val := by dsimp [a]; omega
          rw [hja] at h1; exact h1.symm ▸ h2⟩
      exact hgo (Fin.natAdd b.types.length a) (c₀.cast (bev.dims_aux_ctors a))
        (Fin.ext (by simp [a]; omega)) (fun _ => rfl) (aux_fields_ret_avoidsPriv P b syn bev hlay a c₀)
  refine ⟨hFieldsAv, ?_, hRetAv, ?_⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    have hiF : i < (syn.fields j c).length := by rw [← hOpen.2.2.1]; exact hi
    exact avoidsPriv_unannotates (hOpen.2.2.2.1 ⟨i, hiF⟩ hi) (hFieldsAv _ (List.getElem_mem hiF))
  · intro g
    have hnone : ∀ a', P.ρ.coord (bev.priv a') = none :=
      fun a' => coord_none_of_not_mem_rows P (bev.priv_fresh a').1
    obtain ⟨hfw, hex, _, _⟩ := hFW g
    have ⟨ha, hta⟩ := avoidsPriv_fieldWalk P hnone hfw (hFieldsAv _ (List.getElem_mem g.isLt))
    refine ⟨ha, hta, ?_⟩
    cases hEx : syn.exits j c g with
    | ordinary => trivial
    | recursive t idxs =>
      rw [hEx] at hex
      obtain ⟨_, _, hsp, _, _⟩ := hex
      have hargsAv := (avoidsPriv_spine hta).2
      rw [hsp] at hargsAv
      intro x hx
      exact hargsAv x (List.mem_append_right _ hx)

/-- `AvoidsPriv bev.priv` on every `OpenTerm` underlying `gc.fields`, `gc.resultIndices`,
`ih.args`, and `ih.indices` from `genCtor_reads_spec`. -/
theorem genCtor_avoidsPriv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (j : Fin (memberCountT b syn.registry)) (c : Fin (ctorsOfT syn.outss j.val))
    (gc : GenCtorT (memberCountT b syn.registry))
    (hgc : (syn.genSorts j).ctors[c.val]? = some gc) :
    (∀ (g : Nat) (hg : g < gc.fields.length) (ft : OpenTerm),
      (gc.fields[g]'hg).2 = OpenTerm.toGen ft → ft.AvoidsPriv bev.priv) ∧
    (∀ (i : Nat) (hi : i < gc.resultIndices.length) (it : OpenTerm),
      gc.resultIndices[i]'hi = OpenTerm.toGen it → it.AvoidsPriv bev.priv) ∧
    (∀ (ih : GenIHT (memberCountT b syn.registry) gc.fields.length), ih ∈ gc.ihs →
      (∀ (i : Nat) (hi : i < ih.args.length) (at' : OpenTerm),
        (ih.args[i]'hi).2 = OpenTerm.toGen at' → at'.AvoidsPriv bev.priv) ∧
      (∀ (i : Nat) (hi : i < ih.indices.length) (it' : OpenTerm),
        ih.indices[i]'hi = OpenTerm.toGen it' → it'.AvoidsPriv bev.priv)) := by
  have havAll := syn_ctor_avoidsPriv P b syn bev hlay j c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hPlen, _, _, hopenedAll, _, hretAll, hgen, _, _, _⟩ := hlay
  have hopened := hopenedAll j c
  have hretLay := hretAll j c
  obtain ⟨ctorNames, _, hgenSorts, hgenWF, _, _, _, _⟩ := hgen
  have hjs := hgenSorts j
  have hgcOf := (hjs.2.2.2.2 c gc hgc).2
  obtain ⟨⟨own, written, stripped, ret, hownIds, hrootEq, hws, hstripEq, hd, hhd, hretSp⟩,
    hexLen, hshLen, _, hihSpec⟩ := hgcOf
  have hfl : gc.fields.length = (syn.fields j c).length := by
    have h1 := hexLen; simp only [List.length_ofFn] at h1; exact h1.symm
  have hgenPLen : syn.genP.length = syn.P.length := by
    rw [bev.reads.2.2.2.2.2.2.1.1, bev.np_eq, hPlen]
  have hownLen : own.length = (syn.ctorParams j c).length := by
    have h1 := congrArg List.length hownIds
    have h2 := congrArg List.length hopened.1
    simp only [List.length_map] at h1 h2; omega
  have hwrLen : written.length = (syn.fields j c).length := by
    have h1 := hws.length_eq
    have h2 := congrArg List.length hstripEq
    simp only [List.length_map] at h2
    rw [h1, h2, hfl]
  have hbindEq : (OpenTermH.bindRaw false (own ++ written) ret).abstractRev [] 0 =
      (OpenTermH.bindRaw false (syn.ctorParams j c ++ syn.fields j c) (syn.ret j c)).abstractRev [] 0 := by
    change OpenTermH.bindRaw false (own ++ written) ret =
      OpenTermH.bindRaw false (syn.ctorParams j c ++ syn.fields j c) (syn.ret j c)
    rw [OpenTermH.bindRaw_append, OpenTermH.bindRaw_append, ← hrootEq, ← hopened.2.1]
  have ⟨hdomAbsEq, hretAbsEq⟩ := OpenTermH.bindRaw_eq_abstractRev false
    (by simp [hownLen, hwrLen]) hbindEq
  have hwrIds : written.map Prod.fst = gc.fields.map Prod.fst := by
    rw [← hstripEq, List.map_map]
    apply List.ext_getElem (by simp [hws.length_eq])
    intro i h1 h2
    simp only [List.getElem_map, Function.comp_def, OpenBinderT.toGen]
    exact ((List.forall₂_iff_get.mp hws).2 i (by simpa using h1) (by simpa using h2)).1
  have hgenIdsNd : (genBinderIdsG syn.genP syn.genSorts).Nodup := hgenWF.1
  have hciLt : c.val < (syn.genSorts j).ctors.length := by rw [hjs.2.2.2.1]; exact c.isLt
  have hgcGet : (syn.genSorts j).ctors[c.val]'hciLt = gc := by
    rw [List.getElem?_eq_getElem hciLt] at hgc; cases hgc; rfl
  have hsubFlatMap : ∀ {α β : Type} (f : α → List β) {l : List α} {a : α},
      a ∈ l → (f a).Sublist (l.flatMap f) := by
    intro α β f l a hm; induction l with
    | nil => cases hm
    | cons x xs ih =>
      simp only [List.flatMap_cons]
      rcases List.mem_cons.mp hm with rfl | hr
      · exact List.sublist_append_left _ _
      · exact (ih hr).trans (List.sublist_append_right _ _)
  have hsubPF : (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst).Nodup := by
    have hsub : (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst).Sublist (genBinderIdsG syn.genP syn.genSorts) := by
      unfold genBinderIdsG
      apply List.Sublist.append (List.Sublist.refl _)
      have hmemJ : j ∈ List.finRange (memberCountT b syn.registry) := List.mem_finRange j
      have hmemC : gc ∈ (syn.genSorts j).ctors := hgcGet ▸ List.getElem_mem hciLt
      have hsub1 : (gc.fields.map Prod.fst).Sublist
          ((syn.genSorts j).ctors.flatMap fun c' => c'.fields.map Prod.fst ++
            (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c'.minorId]) := by
        refine List.Sublist.trans ?_ (hsubFlatMap _ hmemC)
        exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
      have hsub2 : ((syn.genSorts j).ctors.flatMap fun c' => c'.fields.map Prod.fst ++
            (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c'.minorId]).Sublist
          ((List.finRange (memberCountT b syn.registry)).flatMap fun j' =>
            (syn.genSorts j').indices.map Prod.fst ++ [(syn.genSorts j').majorId, (syn.genSorts j').motiveId] ++
            (syn.genSorts j').ctors.flatMap fun c' => c'.fields.map Prod.fst ++
              (c'.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c'.minorId]) := by
        refine List.Sublist.trans ?_ (hsubFlatMap _ hmemJ)
        exact List.sublist_append_right _ _
      exact hsub1.trans hsub2
    exact hgenIdsNd.sublist hsub
  have hsynPFNd : (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst).Nodup := hopened.2.2.2.2.1
  have hgcWF := (hgenWF.2.2 j).2.2 ⟨c.val, hciLt⟩
  dsimp only at hgcWF
  have hgcGet' : (syn.genSorts j).ctors[(⟨c.val, hciLt⟩ : Fin (syn.genSorts j).ctors.length)] = gc := hgcGet
  rw [hgcGet'] at hgcWF
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `gc.fields`
    intro g hg ft hftEq
    have hgStrip : g < stripped.length := by
      have h := congrArg List.length hstripEq; simp only [List.length_map] at h; omega
    have hgWr : g < written.length := by rw [hws.length_eq]; exact hgStrip
    have hgF : g < (syn.fields j c).length := by omega
    have hftEq2 : ft = (stripped[g]'hgStrip).2 := by
      have h1 : gc.fields[g]'hg = (stripped[g]'hgStrip).toGen := by simp [← hstripEq]
      have h2 : OpenTerm.toGen ft = OpenTerm.toGen (stripped[g]'hgStrip).2 := by
        rw [← hftEq, h1]; rfl
      exact OpenTermH.mapHead_inj SessionHead.toGen_inj h2
    subst hftEq2
    have hdomG := hdomAbsEq (own.length + g) (by simp; omega) (by simp; omega)
    have hLdom : ((own ++ written)[own.length + g]'(by simp; omega)).2 = (written[g]'hgWr).2 := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    have hRdom : ((syn.ctorParams j c ++ syn.fields j c)[own.length + g]'(by simp; omega)).2 =
        ((syn.fields j c)[g]'hgF).2 := by
      rw [List.getElem_append_right (by omega)]; simp [hownLen]
    have hLids : ([] ++ ((own ++ written).take (own.length + g)).map Prod.fst) =
        syn.genP.map Prod.fst ++ (gc.fields.take g).map Prod.fst := by
      rw [List.nil_append, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        List.map_append, hownIds]
      congr 1; simp [show own.length + g - own.length = g by omega, List.map_take, hwrIds]
    have hRids : ([] ++ ((syn.ctorParams j c ++ syn.fields j c).take (own.length + g)).map Prod.fst) =
        syn.P.map Prod.fst ++ ((syn.fields j c).take g).map Prod.fst := by
      rw [List.nil_append, List.take_append, List.take_of_length_le (by omega),
        List.map_append, hopened.1]
      congr 1; simp [hownLen]
    rw [hLdom, hRdom, hLids, hRids] at hdomG
    have hun1 : UnannotatesT syn.unaryGadgets syn.binaryGadgets (written[g]'hgWr).2 (stripped[g]'hgStrip).2 :=
      ((List.forall₂_iff_get.mp hws).2 g hgWr hgStrip).2
    have hun2 : UnannotatesT syn.unaryGadgets syn.binaryGadgets ((syn.fields j c)[g]'hgF).2
        ((syn.unannotated j c)[g]'(by rw [hopened.2.2.1]; exact hgF)) :=
      hopened.2.2.2.1 ⟨g, hgF⟩ (by rw [hopened.2.2.1]; exact hgF)
    have hAbsStripEq := UnannotatesT.det hun1.abstractRev (hdomG ▸ hun2.abstractRev)
    rw [← avoidsPriv_abstractRev_iff (xs := syn.genP.map Prod.fst ++ (gc.fields.take g).map Prod.fst) (d := 0),
      hAbsStripEq, avoidsPriv_abstractRev_iff]
    exact havAll.2.1 _ (List.getElem_mem _)
  · -- 2. `gc.resultIndices`
    intro i hi it hitEq
    have hLids : ([] ++ (own ++ written).map Prod.fst) = syn.genP.map Prod.fst ++ gc.fields.map Prod.fst := by
      rw [List.nil_append, List.map_append, hownIds, hwrIds]
    have hRids : ([] ++ (syn.ctorParams j c ++ syn.fields j c).map Prod.fst) =
        syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst := by
      rw [List.nil_append, List.map_append, hopened.1]
    rw [hLids, hRids] at hretAbsEq
    have hspEq := congrArg (fun e => (OpenTerm.toGen e).spine.2) hretAbsEq
    have hspMap : ∀ (xs : List Nat) (e : OpenTerm),
        (OpenTerm.toGen (e.abstractRev xs 0)).spine.2 =
          (OpenTerm.toGen e).spine.2.map (·.abstractRev xs 0) := fun xs e => by
      have h1 : OpenTerm.toGen (e.abstractRev xs 0) = (OpenTerm.toGen e).abstractRev xs 0 :=
        (OpenTermH.abstractRev_mapHead SessionHead.toGen xs 0 e).symm
      rw [h1, OpenTermH.abstractRev_spine]
    rw [hspMap, hspMap, hretSp] at hspEq
    have hspSyn : (OpenTerm.toGen (syn.ret j c)).spine.2 =
        (syn.ret j c).spine.2.map OpenTerm.toGen := by
      have hgo : ∀ (e : OpenTerm), (OpenTerm.toGen e).spine.2 = e.spine.2.map OpenTerm.toGen := by
        intro e; induction e with
        | app f a ihf _ =>
          simp only [OpenTerm.toGen, OpenTermH.mapHead, OpenTermH.spine, List.map_append, List.map_cons, List.map_nil]
          exact congrArg (· ++ [OpenTerm.toGen a]) ihf
        | _ => rfl
      exact hgo (syn.ret j c)
    rw [hspSyn] at hspEq
    obtain ⟨_, idxSyn, _, hretSynSp, _, _⟩ := hretLay
    have hsynP_len : syn.P.length = syn.genP.length := by
      have h1 := congrArg List.length hownIds; have h2 := congrArg List.length hopened.1
      simp only [List.length_map] at h1 h2; omega
    have hspIdx : (syn.ret j c).spine.2.drop syn.P.length = idxSyn := by
      rw [hretSynSp]; simp [OpenTermH.vars]
    have hdropEq := congrArg (List.drop syn.genP.length) hspEq
    have hmapLenP : (List.map (OpenTermH.abstractRev (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) 0)
        (OpenTermH.vars syn.genP)).length = syn.genP.length := by simp [OpenTermH.vars]
    rw [List.map_append, List.drop_append_of_le_length (Nat.le_of_eq hmapLenP.symm),
      List.drop_eq_nil_of_le (Nat.le_of_eq hmapLenP), List.nil_append,
      ← List.map_drop, ← List.map_drop, ← hsynP_len, hspIdx] at hdropEq
    have hlenEq : gc.resultIndices.length = idxSyn.length := by
      have := congrArg List.length hdropEq; simpa using this
    have hElemEq : (gc.resultIndices[i]'hi).abstractRev (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) 0 =
        (OpenTerm.toGen (idxSyn[i]'(by omega))).abstractRev (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst) 0 := by
      have h1 := congrArg (fun l => l[i]?) hdropEq
      rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem?_eq_getElem (by simp; omega)] at h1
      simp only [List.getElem_map, Option.some.injEq] at h1
      exact h1
    rw [hitEq] at hElemEq
    have h1 : (OpenTerm.toGen it).abstractRev (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) 0 =
        OpenTerm.toGen (it.abstractRev (syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) 0) :=
      OpenTermH.abstractRev_mapHead SessionHead.toGen _ 0 it
    have h2 : (OpenTerm.toGen (idxSyn[i]'(by omega))).abstractRev (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst) 0 =
        OpenTerm.toGen ((idxSyn[i]'(by omega)).abstractRev (syn.P.map Prod.fst ++ (syn.fields j c).map Prod.fst) 0) :=
      OpenTermH.abstractRev_mapHead SessionHead.toGen _ 0 _
    rw [h1, h2] at hElemEq
    have hEqOpen := OpenTermH.mapHead_inj SessionHead.toGen_inj hElemEq
    rw [← avoidsPriv_abstractRev_iff (xs := syn.genP.map Prod.fst ++ gc.fields.map Prod.fst) (d := 0),
      hEqOpen, avoidsPriv_abstractRev_iff]
    have hRetArgsAv := (avoidsPriv_spine havAll.2.2.1).2
    rw [hretSynSp] at hRetArgsAv
    exact hRetArgsAv _ (List.mem_append_right _ (List.getElem_mem (by omega)))
  · -- 3. `gc.ihs`
    intro ih hihMem
    obtain ⟨t, idxs, shape, hexG, _, hshG, hdT, hhdT, hopenShape⟩ := hihSpec ih hihMem
    have hgF : ih.field.val < (syn.fields j c).length := by have := ih.field.isLt; omega
    have hExEq : syn.exits j c ⟨ih.field.val, hgF⟩ = .recursive t idxs := by
      rw [List.getElem?_eq_getElem (by simp [hgF]), List.getElem_ofFn] at hexG
      exact Option.some.inj hexG
    have hShEq : (match syn.exits j c ⟨ih.field.val, hgF⟩ with
        | .recursive t' idxs' =>
          ((famHead b syn (match t' with | .inl s => s.val | .inr a => b.types.length + a.val)).map
            (.const · (syn.universes.map ULevel.param))).map fun hd =>
            recShapeT (syn.P.map OpenBinderT.toGen)
              (((syn.fields j c).take ih.field.val).map OpenBinderT.toGen)
              ((syn.args j c ⟨ih.field.val, hgF⟩).map OpenBinderT.toGen) hd (idxs'.map OpenTerm.toGen)
        | .ordinary => none) = some shape := by
      rw [List.getElem?_eq_getElem (by simp [hgF]), List.getElem_ofFn] at hshG
      exact Option.some.inj hshG
    rw [hExEq] at hShEq
    simp only [Option.map_eq_some_iff] at hShEq
    obtain ⟨hdShape, hhdShape, rfl⟩ := hShEq
    have hHdAv : genTermAvoidsPriv bev.priv hdShape := by
      obtain ⟨fh, hfh, rfl⟩ := hhdShape
      simp only [famHead, Option.map_eq_some_iff] at hfh
      obtain ⟨sh, hsh, rfl⟩ := hfh
      cases sh with
      | priv _ => trivial
      | name nm =>
        cases t with
        | inl s =>
          simp only [memberHeadT, s.isLt, ↓reduceDIte, Option.some.injEq] at hsh
          have hnm : (b.types[s]).sig.name = nm := SessionHead.name.inj hsh
          subst hnm
          intro a' hEq
          have hmem := primNamesFn_mem_blockRowNames b syn s
          simp only [primNamesFn] at hmem
          exact (bev.priv_fresh a').2 (hEq ▸ hmem)
        | inr a =>
          simp only [memberHeadT, show ¬ (b.types.length + a.val < b.types.length) by omega,
            ↓reduceDIte, Nat.add_sub_cancel_left, a.isLt, ↓reduceIte] at hsh
          cases hsh
    have hsynP_len : syn.P.length = syn.genP.length := by
      have h1 := congrArg List.length hownIds; have h2 := congrArg List.length hopened.1
      simp only [List.length_map] at h1 h2; omega
    have hShapeAfter : genTermAvoidsPrivAfter bev.priv
        (OpenTermH.vars syn.genP ++ OpenTermH.vars (gc.fields.take ih.field.val)).length
        (recShapeT (syn.P.map OpenBinderT.toGen)
          (((syn.fields j c).take ih.field.val).map OpenBinderT.toGen)
          ((syn.args j c ⟨ih.field.val, hgF⟩).map OpenBinderT.toGen) hdShape (idxs.map OpenTerm.toGen)) := by
      have hlenEq : (OpenTermH.vars syn.genP ++ OpenTermH.vars (gc.fields.take ih.field.val)).length =
          (syn.P.map OpenBinderT.toGen ++ ((syn.fields j c).take ih.field.val).map OpenBinderT.toGen).length := by
        simp [OpenTermH.vars, hsynP_len, hfl]
      rw [hlenEq]
      unfold recShapeT
      rw [OpenTermH.bindRaw_append]
      apply genTermAvoidsPrivAfter_bindRaw
      rw [genTermAvoidsPriv_bindRaw_iff]
      have hExAv := havAll.2.2.2 ⟨ih.field.val, hgF⟩
      rw [hExEq] at hExAv
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact genTermAvoidsPriv_toGen_iff.mpr (hExAv.1 y hy)
      · rw [genTermAvoidsPriv_apps_iff]
        refine ⟨hHdAv, fun x hx => ?_⟩
        rcases List.mem_append.mp hx with h | h
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; trivial
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
          exact genTermAvoidsPriv_toGen_iff.mpr (hExAv.2.2 y hy)
    have hRhsAv : genTermAvoidsPriv bev.priv
        (OpenTermH.bindRaw false ih.args (OpenTermH.apps hdT (OpenTermH.vars syn.genP ++ ih.indices))) :=
      genTermAvoidsPriv_openPis_after hopenShape hShapeAfter (fun v hv => by
        rcases List.mem_append.mp hv with h | h <;>
          (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; trivial))
    rw [genTermAvoidsPriv_bindRaw_iff] at hRhsAv
    have hRhsApps := (genTermAvoidsPriv_apps_iff.mp hRhsAv.2).2
    refine ⟨fun i hi at' hat' => ?_, fun i hi it' hit' => ?_⟩
    · have h1 := hRhsAv.1 (ih.args[i]'hi) (List.getElem_mem hi)
      rw [hat'] at h1
      exact genTermAvoidsPriv_toGen_iff.mp h1
    · have h1 := hRhsApps (ih.indices[i]'hi) (List.mem_append_right _ (List.getElem_mem hi))
      rw [hit'] at h1
      exact genTermAvoidsPriv_toGen_iff.mp h1

/-! #### Unifying `RestoreViewsT` for flat (`syn.registry = []`) and nested blocks -/

/-- Helper: `genTermNoPriv` is preserved by `bindRaw` and `apps`. -/
theorem genTermNoPriv_bindRaw_iff {isLam : Bool} :
    ∀ {bs : List (OpenBinderH GenHead)} {body : GenTerm},
      genTermNoPriv (OpenTermH.bindRaw isLam bs body) ↔
        (∀ x ∈ bs, genTermNoPriv x.2) ∧ genTermNoPriv body
  | [], _ => by simp [OpenTermH.bindRaw]
  | (_, A) :: bs, body => by
    simp only [OpenTermH.bindRaw, List.mem_cons, forall_eq_or_imp]
    have habs : ∀ {x d : Nat} {e : GenTerm}, genTermNoPriv (e.abstractAt x d) ↔ genTermNoPriv e := by
      intro x d e; induction e generalizing d with
      | bound _ => exact Iff.rfl
      | free _ => unfold OpenTermH.abstractAt OpenTermH.mapVars; split <;> simp [genTermNoPriv]
      | sort _ | natLit _ | strLit _ | const _ _ => exact Iff.rfl
      | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
        simp only [OpenTermH.abstractAt, OpenTermH.mapVars, genTermNoPriv]; exact and_congr ih1 ih2
      | letE _ _ _ ih1 ih2 ih3 =>
        simp only [OpenTermH.abstractAt, OpenTermH.mapVars, genTermNoPriv]
        exact and_congr ih1 (and_congr ih2 ih3)
      | proj hd _ _ ih =>
        cases hd with
        | name _ => simp only [OpenTermH.abstractAt, OpenTermH.mapVars, genTermNoPriv]; exact ih
        | privFam _ | privCtor _ _ | privRec _ => rfl
    cases isLam with
    | false =>
      change (genTermNoPriv A ∧ genTermNoPriv ((OpenTermH.bindRaw false bs body).abstractOne _)) ↔ _
      rw [OpenTermH.abstractOne_eq_abstractAt, habs, genTermNoPriv_bindRaw_iff]
      tauto
    | true =>
      change (genTermNoPriv A ∧ genTermNoPriv ((OpenTermH.bindRaw true bs body).abstractOne _)) ↔ _
      rw [OpenTermH.abstractOne_eq_abstractAt, habs, genTermNoPriv_bindRaw_iff]
      tauto

theorem genTermNoPriv_apps_iff {f : GenTerm} :
    ∀ {xs : List GenTerm},
      genTermNoPriv (OpenTermH.apps f xs) ↔
        genTermNoPriv f ∧ ∀ x ∈ xs, genTermNoPriv x
  | [] => by simp [OpenTermH.apps]
  | x :: xs => by
    simp only [OpenTermH.apps, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    change genTermNoPriv (OpenTermH.apps (.app f x) xs) ↔ _
    rw [genTermNoPriv_apps_iff]; simp only [genTermNoPriv]; tauto

theorem genTermNoPriv_of_toTerm?_eq_some {g : GenTerm} {t : Term}
    (h : GenTerm.toTerm? g = some t) : genTermNoPriv g := by
  induction g generalizing t with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => trivial
  | const hd _ =>
    cases hd with
    | name _ => trivial
    | privFam _ | privCtor _ _ | privRec _ => simp [GenTerm.toTerm?] at h
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, _⟩ := h
    exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, h1, _, h2, _, h3, _⟩ := h
    exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj hd _ _ ih =>
    cases hd with
    | name _ =>
      simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨_, h1, _⟩ := h; exact ih h1
    | privFam _ | privCtor _ _ | privRec _ => simp [GenTerm.toTerm?] at h

/-- Every binder domain in `syn.genP` and `(syn.genSorts j).indices` has `genTermNoPriv`
(follows from `GenSortOfT` + `FormerReadsT` + `openTerm_noPriv_of_reads_none`). -/
theorem genSort_noPriv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    (∀ x ∈ syn.genP, genTermNoPriv x.2) ∧
    (∀ j : Fin (memberCountT b syn.registry), ∀ x ∈ (syn.genSorts j).indices, genTermNoPriv x.2) := by
  have hbNe : b.types ≠ [] := hlay.1
  have hndRec := recUniverses_nodup P b syn hlay
  let rLs := recLs P b syn bev hlay
  have hrLs := recLs_denotes P b syn bev hlay
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hgen, _, _, _⟩ := hlay
  obtain ⟨_, _, hgenSorts, _, _, _, _, _⟩ := hgen
  have hprevNone : ∀ a, P.ρ.coord (bev.priv a) = none :=
    fun a => coord_none_of_not_mem_rows P (bev.priv_fresh a).1
  have hfr := bev.reads.2.2.2.2.2.2
  have hP0 : 0 < memberCountT b syn.registry := by
    cases hb : b.types with
    | nil => exact absurd hb hbNe
    | cons _ _ => simp [memberCountT, hb]
  obtain ⟨P', _, _, _, hP'eq, _, _⟩ := (hgenSorts ⟨0, hP0⟩).2.2.1
  have hP'eq := hP'eq rfl
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hiP' : i < P'.length := by
      have h1 := congrArg List.length hP'eq; simp only [List.length_map] at h1; omega
    have hEq : (syn.genP[i]'hi).2 = OpenTerm.toGen (P'[i]'hiP').2 := by
      have h1 : syn.genP[i]'hi = (P'[i]'hiP').toGen := by simp [← hP'eq]
      rw [h1]; rfl
    rw [hEq]
    obtain ⟨D, _, hrd, _⟩ := hfr.1.2 ⟨i, by rw [← hfr.1.1]; exact hi⟩ hndRec rLs hrLs
    have hrd' : Reads P.E .all P.ρ syn.recUniverses hndRec
        (LocalContext.ofCtx ((teleTake (closedTele bev.fe.params) i (by rw [← hfr.1.1]; exact Nat.le_of_lt hi)){rLs}))
        (localMapT ((syn.genP.take i).map Prod.fst) (0 + i))
        (OpenTerm.close bev.priv (P'[i]'hiP').2) D := by
      simpa only [hEq, GenTerm.close_toGen] using hrd.1
    exact genTermNoPriv_of_toTerm?_eq_some (openTerm_noPriv_of_reads_none hprevNone hrd')
  · intro j x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨_, idx', _, _, _, hidxEq, _⟩ := (hgenSorts j).2.2.1
    have hiI' : i < idx'.length := by
      have h1 := congrArg List.length hidxEq; simp only [List.length_map] at h1; omega
    have hEq : ((syn.genSorts j).indices[i]'hi).2 = OpenTerm.toGen (idx'[i]'hiI').2 := by
      have h1 : (syn.genSorts j).indices[i]'hi = (idx'[i]'hiI').toGen := by simp [← hidxEq]
      rw [h1]; rfl
    rw [hEq]
    obtain ⟨hIlen, hIrd⟩ := hfr.2 j
    obtain ⟨D, _, hrd, _⟩ := hIrd ⟨i, by rw [← hIlen]; exact hi⟩ hndRec rLs hrLs
    have hrd' : Reads P.E .all P.ρ syn.recUniverses hndRec
        (LocalContext.ofCtx ((bev.fe.params ++ teleTake (bev.fe.indices j) i (by rw [← hIlen]; exact Nat.le_of_lt hi)){rLs}))
        (localMapT (syn.genP.map Prod.fst ++ ((syn.genSorts j).indices.take i).map Prod.fst) (bev.fe.np + i))
        (OpenTerm.close bev.priv (idx'[i]'hiI').2) D := by
      simpa only [hEq, GenTerm.close_toGen] using hrd.1
    exact genTermNoPriv_of_toTerm?_eq_some (openTerm_noPriv_of_reads_none hprevNone hrd')

/-- The nested branch of `RestoreViewsT`: every member of `pkg` is the `restoreBindersT`
restoration of the matching member of `G`. -/
private theorem restoreViewsT_false_unify {P : List (OpenBinderH GenHead)}
    {template : GenHead → Option GenTerm} {recName ownerName ctorLabel : GenHead → Option GenHead}
    {G pkg : List GeneratedMemberG}
    (hrest : RestoreViewsT false P template recName ownerName ctorLabel G = some pkg) :
    ∃ hpkgLen : pkg.length = G.length,
    ∀ (j : Nat) (hjG : j < G.length),
      let gm := G[j]'hjG
      let pm := pkg[j]'(by rw [hpkgLen]; exact hjG)
      pm.name = (recName gm.name).getD gm.name ∧
      pm.owner = (ownerName gm.owner).getD gm.owner ∧
      pm.universes = gm.universes ∧
      pm.nparams = gm.nparams ∧
      pm.nindices = gm.nindices ∧
      pm.nmotives = gm.nmotives ∧
      pm.nminors = gm.nminors ∧
      pm.k = gm.k ∧
      restoreBindersT P template recName gm.type = some pm.type ∧
      ∃ hrl : pm.rules.length = gm.rules.length,
      ∀ (c : Nat) (hc : c < gm.rules.length),
        let gr := gm.rules[c]'hc
        let pr := pm.rules[c]'(by rw [hrl]; exact hc)
        pr.1 = (ctorLabel gr.1).getD gr.1 ∧
        pr.2.1 = gr.2.1 ∧
        restoreBindersT P template recName gr.2.2 = some pr.2.2 := by
  simp only [RestoreViewsT, Bool.false_eq_true, ↓reduceIte] at hrest
  have hpkgLen : pkg.length = G.length := (list_mapM_getElem hrest).1.symm
  refine ⟨hpkgLen, fun j hjG => ?_⟩
  have hjP : j < pkg.length := by rw [hpkgLen]; exact hjG
  have hmEq := (list_mapM_getElem hrest).2 j hjG hjP
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hmEq
  obtain ⟨ty, hty, rules, hrules, hpmEq⟩ := hmEq
  have hrulesLen : rules.length = (G[j]'hjG).rules.length := (list_mapM_getElem hrules).1.symm
  have hpmRules : (pkg[j]'hjP).rules = rules := by rw [← hpmEq]
  refine ⟨by rw [← hpmEq], by rw [← hpmEq], by rw [← hpmEq], by rw [← hpmEq],
    by rw [← hpmEq], by rw [← hpmEq], by rw [← hpmEq], by rw [← hpmEq],
    by rw [← hpmEq]; exact hty, ⟨by rw [hpmRules]; exact hrulesLen, fun c hc => ?_⟩⟩
  have hrEq := (list_mapM_getElem hrules).2 c hc (by rw [hrulesLen]; exact hc)
  simp only [Option.map_eq_some_iff] at hrEq
  obtain ⟨rhs, hrhs, hprEq⟩ := hrEq
  have hprEq' : ((ctorLabel ((G[j]'hjG).rules[c]'hc).1).getD ((G[j]'hjG).rules[c]'hc).1,
      ((G[j]'hjG).rules[c]'hc).2.1, rhs) =
        (pkg[j]'hjP).rules[c]'(by rw [hpmRules, hrulesLen]; exact hc) := by
    simpa only [hpmRules] using hprEq
  refine ⟨by rw [← hprEq'], by rw [← hprEq'], by rw [← hprEq']; exact hrhs⟩

/-- `restoreBindersT` is the identity on `bindRaw isLam (P ++ rest) body` when `rest` and `body`
have `genTermNoPriv` and all binders and the body are `ClosedAt 0`. -/
private theorem restoreBindersT_bindRaw_append_noPriv {P : List (OpenBinderH GenHead)}
    {template : GenHead → Option GenTerm} {recName : GenHead → Option GenHead}
    (hname : ∀ n, template (.name n) = none ∧ recName (.name n) = none)
    (isLam : Bool) {rest : List (OpenBinderH GenHead)} {body : GenTerm} (hne : rest ≠ [])
    (hrestNp : ∀ x ∈ rest, genTermNoPriv x.2) (hbodyNp : genTermNoPriv body)
    (hPcl : ∀ x ∈ P, x.2.ClosedAt 0) (hRcl : ∀ x ∈ rest, x.2.ClosedAt 0)
    (hBcl : body.ClosedAt 0) :
    restoreBindersT P template recName (OpenTermH.bindRaw isLam (P ++ rest) body) =
      some (OpenTermH.bindRaw isLam (P ++ rest) body) := by
  have hsubCl : (OpenTermH.bindRaw isLam rest body).ClosedAt 0 :=
    openTerm_closedAt_bindRaw hRcl hBcl
  have hopen : openBindersT (OpenTermH.bindRaw isLam (P ++ rest) body) (OpenTermH.vars P) =
      some (OpenTermH.bindRaw isLam rest body) := by
    rw [OpenTermH.bindRaw_append]
    exact openBindersT_bindRaw isLam P hPcl hsubCl
  simp only [restoreBindersT, hopen, Option.bind_some,
    restoreExprT_eq_of_noPriv P template recName hname
      (genTermNoPriv_bindRaw_iff.mpr ⟨hrestNp, hbodyNp⟩),
    Option.map_some, Option.some.injEq]
  have hlamMatch : (match OpenTermH.bindRaw isLam (P ++ rest) body with
      | .lam _ _ => true | _ => false) = isLam := by
    cases hsp : P ++ rest with
    | nil => cases hne (by simp at hsp; exact hsp.2)
    | cons b0 bs => cases isLam <;> rfl
  conv_lhs => arg 1; exact hlamMatch
  exact (OpenTermH.bindRaw_append isLam P rest body).symm

/-- `restoreBindersT_bindRaw_append_noPriv` for a binder list `P ++ A ++ B ++ C`. -/
private theorem restoreBindersT_bindRaw_append3_noPriv {P : List (OpenBinderH GenHead)}
    {template : GenHead → Option GenTerm} {recName : GenHead → Option GenHead}
    (hname : ∀ n, template (.name n) = none ∧ recName (.name n) = none)
    (isLam : Bool) {A B C : List (OpenBinderH GenHead)} {body : GenTerm} (hne : A ++ B ++ C ≠ [])
    (hrestNp : ∀ x ∈ A ++ B ++ C, genTermNoPriv x.2) (hbodyNp : genTermNoPriv body)
    (hPcl : ∀ x ∈ P, x.2.ClosedAt 0) (hRcl : ∀ x ∈ A ++ B ++ C, x.2.ClosedAt 0)
    (hBcl : body.ClosedAt 0) :
    restoreBindersT P template recName (OpenTermH.bindRaw isLam (P ++ A ++ B ++ C) body) =
      some (OpenTermH.bindRaw isLam (P ++ A ++ B ++ C) body) := by
  rw [List.append_assoc P, List.append_assoc P]
  exact restoreBindersT_bindRaw_append_noPriv hname isLam hne hrestNp hbodyNp hPcl hRcl hBcl

/-- `restoreBindersT_bindRaw_append_noPriv` for a binder list `P ++ A ++ B ++ C ++ D`. -/
private theorem restoreBindersT_bindRaw_append4_noPriv {P : List (OpenBinderH GenHead)}
    {template : GenHead → Option GenTerm} {recName : GenHead → Option GenHead}
    (hname : ∀ n, template (.name n) = none ∧ recName (.name n) = none)
    (isLam : Bool) {A B C D : List (OpenBinderH GenHead)} {body : GenTerm}
    (hne : A ++ B ++ C ++ D ≠ [])
    (hrestNp : ∀ x ∈ A ++ B ++ C ++ D, genTermNoPriv x.2) (hbodyNp : genTermNoPriv body)
    (hPcl : ∀ x ∈ P, x.2.ClosedAt 0) (hRcl : ∀ x ∈ A ++ B ++ C ++ D, x.2.ClosedAt 0)
    (hBcl : body.ClosedAt 0) :
    restoreBindersT P template recName (OpenTermH.bindRaw isLam (P ++ A ++ B ++ C ++ D) body) =
      some (OpenTermH.bindRaw isLam (P ++ A ++ B ++ C ++ D) body) := by
  rw [List.append_assoc P, List.append_assoc P, List.append_assoc P]
  exact restoreBindersT_bindRaw_append_noPriv hname isLam hne hrestNp hbodyNp hPcl hRcl hBcl

/-- The motive binders of `GenerateViewsT` have `genTermNoPriv` and are `ClosedAt 0`. -/
private theorem generateViewsT_motives_noPriv {k : Nat} {P : List (OpenBinderH GenHead)}
    {sorts : Fin k → GenSortT k} {bl : List ULevel} {elim : ULevel}
    (hidx : ∀ j, ∀ x ∈ (sorts j).indices, genTermNoPriv x.2 ∧ x.2.ClosedAt 0)
    (hfam : ∀ j, ∃ n, (sorts j).family = .name n) :
    ∀ x ∈ (List.ofFn fun j : Fin k => j).map (fun j =>
        ((sorts j).motiveId, OpenTermH.bindRaw false ((sorts j).indices ++
          [((sorts j).majorId, OpenTermH.apps (.const (sorts j).family bl)
            (OpenTermH.vars P ++ OpenTermH.vars (sorts j).indices))]) (.sort elim))),
      genTermNoPriv x.2 ∧ x.2.ClosedAt 0 := by
  intro x hx
  simp only [List.mem_map, List.mem_ofFn] at hx
  obtain ⟨j, _, rfl⟩ := hx
  constructor
  · rw [genTermNoPriv_bindRaw_iff]
    refine ⟨fun y hy => ?_, trivial⟩
    rcases List.mem_append.mp hy with h | h
    · exact (hidx j y h).1
    · simp only [List.mem_singleton] at h; subst h
      rw [genTermNoPriv_apps_iff]
      obtain ⟨n, hn⟩ := hfam j
      refine ⟨by rw [hn]; trivial, fun z hz => ?_⟩
      rcases List.mem_append.mp hz with h1 | h1 <;>
        (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial)
  · apply openTerm_closedAt_bindRaw
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact (hidx j y h).2
      · simp only [List.mem_singleton] at h; subst h
        apply openTerm_closedAt_apps (by trivial)
        intro z hz
        rcases List.mem_append.mp hz with h1 | h1 <;>
          (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial)
    · trivial

/-- The minor binders of `GenerateViewsT` have `genTermNoPriv` and are `ClosedAt 0`. -/
private theorem generateViewsT_minors_noPriv {k : Nat} {P : List (OpenBinderH GenHead)}
    {sorts : Fin k → GenSortT k} {bl : List ULevel}
    (hctor : ∀ j, ∀ gc ∈ (sorts j).ctors,
      (∃ n, gc.name = .name n) ∧
      (∀ x ∈ gc.fields, genTermNoPriv x.2 ∧ x.2.ClosedAt 0) ∧
      (∀ x ∈ gc.resultIndices, genTermNoPriv x ∧ x.ClosedAt 0) ∧
      (∀ h ∈ gc.ihs, (∀ x ∈ h.args, genTermNoPriv x.2 ∧ x.2.ClosedAt 0) ∧
        ∀ x ∈ h.indices, genTermNoPriv x ∧ x.ClosedAt 0)) :
    ∀ x ∈ (List.ofFn fun j : Fin k => j).flatMap (fun j' =>
        (sorts j').ctors.map fun c =>
          (c.minorId, OpenTermH.bindRaw false (c.fields ++ c.ihs.map fun h =>
            (h.ihId, OpenTermH.bindRaw false h.args
              (OpenTermH.apps (.free (sorts h.target).motiveId)
                (h.indices ++ [OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)]))))
            (OpenTermH.apps (.free (sorts j').motiveId)
              (c.resultIndices ++ [OpenTermH.apps (.const c.name bl)
                (OpenTermH.vars P ++ OpenTermH.vars c.fields)])))),
      genTermNoPriv x.2 ∧ x.2.ClosedAt 0 := by
  intro x hx
  simp only [List.mem_flatMap, List.mem_ofFn, List.mem_map] at hx
  obtain ⟨j, _, gc, hgcMem, rfl⟩ := hx
  obtain ⟨⟨cn, hcn⟩, hfd, hri, hih⟩ := hctor j gc hgcMem
  constructor
  · rw [genTermNoPriv_bindRaw_iff]
    refine ⟨fun y hy => ?_, ?_⟩
    · rcases List.mem_append.mp hy with h | h
      · exact (hfd y h).1
      · obtain ⟨ih, hihMem, rfl⟩ := List.mem_map.mp h
        rw [genTermNoPriv_bindRaw_iff]
        refine ⟨fun z hz => ((hih ih hihMem).1 z hz).1, ?_⟩
        rw [genTermNoPriv_apps_iff]
        refine ⟨trivial, fun z hz => ?_⟩
        rcases List.mem_append.mp hz with h1 | h1
        · exact ((hih ih hihMem).2 z h1).1
        · simp only [List.mem_singleton] at h1; subst h1
          rw [genTermNoPriv_apps_iff]
          exact ⟨trivial, fun w hw => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; trivial⟩
    · rw [genTermNoPriv_apps_iff]
      refine ⟨trivial, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with h1 | h1
      · exact (hri y h1).1
      · simp only [List.mem_singleton] at h1; subst h1
        rw [genTermNoPriv_apps_iff]
        refine ⟨by rw [hcn]; trivial, fun z hz => ?_⟩
        rcases List.mem_append.mp hz with h2 | h2 <;>
          (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; trivial)
  · apply openTerm_closedAt_bindRaw
    · intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact (hfd y h).2
      · obtain ⟨ih, hihMem, rfl⟩ := List.mem_map.mp h
        apply openTerm_closedAt_bindRaw (fun z hz => ((hih ih hihMem).1 z hz).2)
        apply openTerm_closedAt_apps (by trivial)
        intro z hz
        rcases List.mem_append.mp hz with h1 | h1
        · exact ((hih ih hihMem).2 z h1).2
        · simp only [List.mem_singleton] at h1; subst h1
          apply openTerm_closedAt_apps (by trivial)
          intro w hw; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; trivial
    · apply openTerm_closedAt_apps (by trivial)
      intro y hy
      rcases List.mem_append.mp hy with h1 | h1
      · exact (hri y h1).2
      · simp only [List.mem_singleton] at h1; subst h1
        apply openTerm_closedAt_apps (by trivial)
        intro z hz
        rcases List.mem_append.mp hz with h2 | h2 <;>
          (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; trivial)

/-- Member `j` of `GenerateViewsT` has `.name` name and owner, and `restoreBindersT` is the identity
on its type, when every generated head is a `.name` and every binder avoids private heads. -/
private theorem generateViewsT_restore_type {k : Nat} {P : List (OpenBinderH GenHead)}
    {sorts : Fin k → GenSortT k} {bl rl : List ULevel} {rn : List Name} {elim : ULevel}
    {kf : Bool} {template : GenHead → Option GenTerm} {recName : GenHead → Option GenHead}
    (hname : ∀ n, template (.name n) = none ∧ recName (.name n) = none)
    (hPcl : ∀ x ∈ P, x.2.ClosedAt 0)
    (hidx : ∀ j, ∀ x ∈ (sorts j).indices, genTermNoPriv x.2 ∧ x.2.ClosedAt 0)
    (hfam : ∀ j, ∃ n, (sorts j).family = .name n)
    (hrec : ∀ j, ∃ n, (sorts j).recName = .name n)
    (hctor : ∀ j, ∀ gc ∈ (sorts j).ctors,
      (∃ n, gc.name = .name n) ∧
      (∀ x ∈ gc.fields, genTermNoPriv x.2 ∧ x.2.ClosedAt 0) ∧
      (∀ x ∈ gc.resultIndices, genTermNoPriv x ∧ x.ClosedAt 0) ∧
      (∀ h ∈ gc.ihs, (∀ x ∈ h.args, genTermNoPriv x.2 ∧ x.2.ClosedAt 0) ∧
        ∀ x ∈ h.indices, genTermNoPriv x ∧ x.ClosedAt 0))
    (j : Fin k) :
    let gm := (GenerateViewsT P sorts bl rl rn elim kf)[j.val]'(by simp [GenerateViewsT])
    (∃ n, gm.name = .name n) ∧ (∃ n, gm.owner = .name n) ∧
      restoreBindersT P template recName gm.type = some gm.type := by
  simp only [GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
  refine ⟨hrec j, hfam j, ?_⟩
  refine restoreBindersT_bindRaw_append4_noPriv hname false (by simp) ?_ ?_ hPcl ?_ ?_
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact (generateViewsT_motives_noPriv (P := P) (bl := bl) (elim := elim) hidx hfam x h2).1
        · exact (generateViewsT_minors_noPriv (P := P) (bl := bl) hctor x h2).1
      · exact (hidx j x h1).1
    · simp only [List.mem_singleton] at h; subst h
      rw [genTermNoPriv_apps_iff]
      obtain ⟨fn, hfn⟩ := hfam j
      refine ⟨by rw [hfn]; trivial, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with h1 | h1 <;>
        (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial)
  · rw [genTermNoPriv_apps_iff]
    refine ⟨trivial, fun y hy => ?_⟩
    rcases List.mem_append.mp hy with h1 | h1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial
    · simp only [List.mem_singleton] at h1; subst h1; trivial
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · rcases List.mem_append.mp h1 with h2 | h2
        · exact (generateViewsT_motives_noPriv (P := P) (bl := bl) (elim := elim) hidx hfam x h2).2
        · exact (generateViewsT_minors_noPriv (P := P) (bl := bl) hctor x h2).2
      · exact (hidx j x h1).2
    · simp only [List.mem_singleton] at h; subst h
      apply openTerm_closedAt_apps (by trivial)
      intro y hy
      rcases List.mem_append.mp hy with h1 | h1 <;>
        (obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial)
  · apply openTerm_closedAt_apps (by trivial)
    intro y hy
    rcases List.mem_append.mp hy with h1 | h1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial
    · simp only [List.mem_singleton] at h1; subst h1; trivial

/-- The right-hand side body of a `GenerateViewsT` rule has `genTermNoPriv` and is `ClosedAt 0`,
for any binder prefix `pre` whose binders avoid private heads. -/
private theorem generateViewsT_rule_body_noPriv {k : Nat} {sorts : Fin k → GenSortT k}
    {rl : List ULevel} {pre : List (OpenBinderH GenHead)}
    (hrec : ∀ j, ∃ n, (sorts j).recName = .name n)
    (gc : GenCtorT k)
    (hih : ∀ h ∈ gc.ihs, (∀ x ∈ h.args, genTermNoPriv x.2 ∧ x.2.ClosedAt 0) ∧
        ∀ x ∈ h.indices, genTermNoPriv x ∧ x.ClosedAt 0) :
    let body := OpenTermH.apps (.free gc.minorId) (OpenTermH.vars gc.fields ++ gc.ihs.map fun h =>
      OpenTermH.bindRaw true h.args
        (OpenTermH.apps (.const (sorts h.target).recName rl)
          (OpenTermH.vars pre ++ h.indices ++
            [OpenTermH.apps (.free (gc.fields[h.field]).1) (OpenTermH.vars h.args)])))
    genTermNoPriv body ∧ body.ClosedAt 0 := by
  intro body
  constructor
  · rw [genTermNoPriv_apps_iff]
    refine ⟨trivial, fun y hy => ?_⟩
    rcases List.mem_append.mp hy with h1 | h1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial
    · obtain ⟨ih, hihMem, rfl⟩ := List.mem_map.mp h1
      rw [genTermNoPriv_bindRaw_iff]
      refine ⟨fun z hz => ((hih ih hihMem).1 z hz).1, ?_⟩
      rw [genTermNoPriv_apps_iff]
      obtain ⟨tn, htn⟩ := hrec ih.target
      refine ⟨by rw [htn]; trivial, fun z hz => ?_⟩
      rcases List.mem_append.mp hz with h2 | h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3; trivial
        · exact ((hih ih hihMem).2 z h3).1
      · simp only [List.mem_singleton] at h2; subst h2
        rw [genTermNoPriv_apps_iff]
        exact ⟨trivial, fun w hw => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; trivial⟩
  · apply openTerm_closedAt_apps (by trivial)
    intro y hy
    rcases List.mem_append.mp hy with h1 | h1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; trivial
    · obtain ⟨ih, hihMem, rfl⟩ := List.mem_map.mp h1
      apply openTerm_closedAt_bindRaw (fun z hz => ((hih ih hihMem).1 z hz).2)
      apply openTerm_closedAt_apps (by trivial)
      intro z hz
      rcases List.mem_append.mp hz with h2 | h2
      · rcases List.mem_append.mp h2 with h3 | h3
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3; trivial
        · exact ((hih ih hihMem).2 z h3).2
      · simp only [List.mem_singleton] at h2; subst h2
        apply openTerm_closedAt_apps (by trivial)
        intro w hw; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; trivial

/-- Rule `c` of member `j` of `GenerateViewsT` has a `.name` label, and `restoreBindersT` is the
identity on its right-hand side, when every generated head is a `.name` and every binder avoids
private heads. -/
private theorem generateViewsT_restore_rule {k : Nat} {P : List (OpenBinderH GenHead)}
    {sorts : Fin k → GenSortT k} {bl rl : List ULevel} {rn : List Name} {elim : ULevel}
    {kf : Bool} {template : GenHead → Option GenTerm} {recName : GenHead → Option GenHead}
    (hname : ∀ n, template (.name n) = none ∧ recName (.name n) = none)
    (hPcl : ∀ x ∈ P, x.2.ClosedAt 0)
    (hidx : ∀ j, ∀ x ∈ (sorts j).indices, genTermNoPriv x.2 ∧ x.2.ClosedAt 0)
    (hfam : ∀ j, ∃ n, (sorts j).family = .name n)
    (hrec : ∀ j, ∃ n, (sorts j).recName = .name n)
    (hctor : ∀ j, ∀ gc ∈ (sorts j).ctors,
      (∃ n, gc.name = .name n) ∧
      (∀ x ∈ gc.fields, genTermNoPriv x.2 ∧ x.2.ClosedAt 0) ∧
      (∀ x ∈ gc.resultIndices, genTermNoPriv x ∧ x.ClosedAt 0) ∧
      (∀ h ∈ gc.ihs, (∀ x ∈ h.args, genTermNoPriv x.2 ∧ x.2.ClosedAt 0) ∧
        ∀ x ∈ h.indices, genTermNoPriv x ∧ x.ClosedAt 0))
    (j : Fin k) (c : Nat)
    (hc : c < ((GenerateViewsT P sorts bl rl rn elim kf)[j.val]'(by simp [GenerateViewsT])).rules.length) :
    let gr := ((GenerateViewsT P sorts bl rl rn elim kf)[j.val]'(by simp [GenerateViewsT])).rules[c]'hc
    (∃ n, gr.1 = .name n) ∧ restoreBindersT P template recName gr.2.2 = some gr.2.2 := by
  have hc' : c < (sorts j).ctors.length := by
    simpa only [GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta, List.length_map]
      using hc
  obtain ⟨⟨cn, hcn⟩, hfd, _, hih⟩ := hctor j _ (List.getElem_mem hc')
  have hM := generateViewsT_motives_noPriv (P := P) (bl := bl) (elim := elim) hidx hfam
  have hm := generateViewsT_minors_noPriv (P := P) (bl := bl) hctor
  simp only [GenerateViewsT, List.getElem_map, List.getElem_ofFn, Fin.eta]
  refine ⟨⟨cn, hcn⟩, ?_⟩
  refine restoreBindersT_bindRaw_append3_noPriv hname true ?_ ?_
    (generateViewsT_rule_body_noPriv hrec _ hih).1 hPcl ?_
    (generateViewsT_rule_body_noPriv hrec _ hih).2
  · intro h
    have h1 := congrArg List.length h
    simp only [List.length_append, List.length_map, List.length_ofFn, List.length_nil] at h1
    have := j.isLt
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · exact (hM x h1).1
      · exact (hm x h1).1
    · exact (hfd x h).1
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · exact (hM x h1).2
      · exact (hm x h1).2
    · exact (hfd x h).2

/-- With an empty registry, no private name of `bev` has a coordinate in the expanded axiom roles. -/
private theorem expAxRoles_coord_priv_of_registry_nil (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (hregNil : syn.registry = []) (a : Nat) :
    (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh
      bev.names_fresh).coord (bev.priv a) = none := by
  apply axRoles_coord_none
  · exact coord_none_of_not_mem_rows P (bev.priv_fresh a).1
  · intro i _ hEq
    have hregLen : syn.registry.length = 0 := by rw [hregNil]; rfl
    have hi : i.val < b.types.length := by have := i.isLt; omega
    have h1 : expNamesFn b syn bev.priv i = (b.types[i.val]'hi).sig.name := by
      simp only [expNamesFn, Fin.append, Fin.addCases, hi, ↓reduceDIte, primNamesFn]; rfl
    rw [h1] at hEq
    have hmem := primNamesFn_mem_blockRowNames b syn ⟨i.val, hi⟩
    simp only [primNamesFn] at hmem
    exact (bev.priv_fresh a).2 (hEq ▸ hmem)

/-- With an empty registry, every generated sort has `.name` family and recursor heads. -/
private theorem genSorts_heads_of_registry_nil (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hregNil : syn.registry = [])
    (j : Fin (memberCountT b syn.registry)) :
    (∃ n, (syn.genSorts j).family = .name n) ∧ (∃ n, (syn.genSorts j).recName = .name n) := by
  obtain ⟨_, _, hgenSorts, _, _, _, _, _⟩ :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hjLt : j.val < b.types.length := by
    have := j.isLt; simp [memberCountT, hregNil] at this; exact this
  have h1 := (hgenSorts j).1
  have h2 := (hgenSorts j).2.1
  simp only [famHead, memberHeadT, hjLt, ↓reduceDIte, Option.map_some, SessionHead.toGen,
    Option.some.injEq] at h1
  simp only [recHead, hjLt, ↓reduceDIte, Option.some.injEq] at h2
  exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- With an empty registry, every generated constructor has a `.name` head, and its fields, result
indices and inductive hypotheses have `genTermNoPriv` and are `ClosedAt 0`. -/
private theorem genSorts_ctor_noPriv_of_registry_nil (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (hregNil : syn.registry = []) :
    ∀ j, ∀ gc ∈ (syn.genSorts j).ctors,
      (∃ n, gc.name = .name n) ∧
      (∀ x ∈ gc.fields, genTermNoPriv x.2 ∧ x.2.ClosedAt 0) ∧
      (∀ x ∈ gc.resultIndices, genTermNoPriv x ∧ x.ClosedAt 0) ∧
      (∀ h ∈ gc.ihs, (∀ x ∈ h.args, genTermNoPriv x.2 ∧ x.2.ClosedAt 0) ∧
        ∀ x ∈ h.indices, genTermNoPriv x ∧ x.ClosedAt 0) := by
  intro j gc hgcMem
  obtain ⟨_, _, hgenSorts, hgenWF, _, _, _, _⟩ :=
    hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hexpNone := expAxRoles_coord_priv_of_registry_nil P b syn bev hregNil
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hgcMem
  have hgcWF := (hgenWF.2.2 j).2.2 ⟨c, hc⟩
  dsimp only at hgcWF
  have hcOut : c < ctorsOfT syn.outss j.val := by rw [← (hgenSorts j).2.2.2.1]; exact hc
  have hgcSome : (syn.genSorts j).ctors[c]? = some ((syn.genSorts j).ctors[c]'hc) :=
    List.getElem?_eq_getElem hc
  have hspec := genCtor_reads_spec P b syn bev hlay j ⟨c, hcOut⟩ _ hgcSome
  have hjLt : j.val < b.types.length := by
    have := j.isLt; simp [memberCountT, hregNil] at this; exact this
  have hcn := ((hgenSorts j).2.2.2.2 ⟨c, hcOut⟩ _ hgcSome).1
  simp only [ctorHead, hjLt, ↓reduceDIte] at hcn
  have hcB : c < (b.types[j.val]'hjLt).ctors.length := by
    have h1 := bev.dims_prim_ctors ⟨j.val, hjLt⟩; dsimp at h1; omega
  have hcn' : ∃ n, ((syn.genSorts j).ctors[c]'hc).name = .name n := by
    rw [List.getElem?_eq_getElem hcB] at hcn
    simp only [Option.map_some, Option.some.injEq] at hcn
    exact ⟨_, hcn⟩
  refine ⟨hcn', ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨?_, binderScopeG_closedAt hgcWF.1 x hx⟩
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨hfl, hfSpec⟩ := hspec.1
    obtain ⟨ft, hftEq, _, _, hftRd⟩ := hfSpec ⟨g, by omega⟩
    rw [hftEq]; exact genTermNoPriv_of_toTerm?_eq_some (openTerm_noPriv_of_reads_none hexpNone hftRd)
  · intro x hx
    refine ⟨?_, scopedG_closedAt (hgcWF.2.2.1 x hx)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨hri, hriSpec⟩ := hspec.2.1
    obtain ⟨it, hitEq, _, _, hitRd⟩ := hriSpec ⟨i, by omega⟩
    rw [hitEq]; exact genTermNoPriv_of_toTerm?_eq_some (openTerm_noPriv_of_reads_none hexpNone hitRd)
  · intro h hh
    have hihWF := hgcWF.2.2.2.2 h hh
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hh
    obtain ⟨hihLen, hihSpec⟩ := hspec.2.2
    have hkLt : k < (bev.ctor j ⟨c, hcOut⟩).recFields.length := by omega
    have hkSpec := hihSpec ⟨k, hkLt⟩
    have hEx := hkSpec.2
    cases hExCase : (bev.ctor j ⟨c, hcOut⟩).exit ((bev.ctor j ⟨c, hcOut⟩).recFields[(⟨k, hkLt⟩ : Fin _)]) with
    | ordinary _ _ => rw [hExCase] at hEx; exact False.elim hEx
    | recursive arity Δ t' κ _ _ =>
      rw [hExCase] at hEx
      obtain ⟨_, hargsLen, hidxLen, hargsSpec, hidxSpec⟩ := hEx
      refine ⟨fun x hx => ⟨?_, binderScopeG_closedAt hihWF.2.1 x hx⟩,
        fun x hx => ⟨?_, scopedG_closedAt (hihWF.2.2.2 x hx)⟩⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨at', hatEq, _, _, hatRd⟩ := hargsSpec ⟨i, by rw [← hargsLen]; exact hi⟩
        rw [hatEq]; exact genTermNoPriv_of_toTerm?_eq_some (openTerm_noPriv_of_reads_none hexpNone hatRd)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨it', hitEq, _, _, hitRd⟩ := hidxSpec ⟨i, by rw [← hidxLen]; exact hi⟩
        rw [hitEq]; exact genTermNoPriv_of_toTerm?_eq_some (openTerm_noPriv_of_reads_none hexpNone hitRd)

/-- A `.name` head is fixed by `getD` of a map that is `none` on every `.name`. -/
private theorem eq_getD_self_of_name {f : GenHead → Option GenHead} (hf : ∀ n, f (.name n) = none)
    {h : GenHead} {n : Name} (e : h = .name n) : h = (f h).getD h := by
  subst e; rw [hf]; rfl

/-- Unify `RestoreViewsT syn.registry.isEmpty ... = some pkg`: regardless of whether `syn.registry`
is empty or not, every member `j` in `pkg` is the `restoreBindersT` restoration of the `j`-th
member of `GenerateViewsT`. -/
theorem restoreViewsT_unify (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ctorNames : Fin syn.registry.length → List Name)
    (pkg : List GeneratedMemberG)
    (hrest : RestoreViewsT syn.registry.isEmpty syn.genP
      (restoreMaps b syn ctorNames).template (restoreMaps b syn ctorNames).recName
      (restoreMaps b syn ctorNames).ownerName (restoreMaps b syn ctorNames).ctorLabel
      (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag) = some pkg) :
    let M := restoreMaps b syn ctorNames
    let G := GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
      (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag
    ∃ hpkgLen : pkg.length = memberCountT b syn.registry,
    ∀ j : Fin (memberCountT b syn.registry),
      let gm := G[j.val]'(by simp [G, GenerateViewsT])
      let pm := pkg[j.val]'(by rw [hpkgLen]; exact j.isLt)
      pm.name = (M.recName gm.name).getD gm.name ∧
      pm.owner = (M.ownerName gm.owner).getD gm.owner ∧
      pm.universes = gm.universes ∧
      pm.nparams = gm.nparams ∧
      pm.nindices = gm.nindices ∧
      pm.nmotives = gm.nmotives ∧
      pm.nminors = gm.nminors ∧
      pm.k = gm.k ∧
      restoreBindersT syn.genP M.template M.recName gm.type = some pm.type ∧
      ∃ hrl : pm.rules.length = gm.rules.length,
      ∀ (c : Nat) (hc : c < gm.rules.length),
        let gr := gm.rules[c]'hc
        let pr := pm.rules[c]'(by rw [hrl]; exact hc)
        pr.1 = (M.ctorLabel gr.1).getD gr.1 ∧
        pr.2.1 = gr.2.1 ∧
        restoreBindersT syn.genP M.template M.recName gr.2.2 = some pr.2.2 := by
  intro M G
  have hGlen : G.length = memberCountT b syn.registry := by simp [G, GenerateViewsT]
  cases hE : syn.registry.isEmpty
  · -- Nested case: `restoreViewsT_false_unify`
    rw [hE] at hrest
    obtain ⟨hpkgLen, hall⟩ := restoreViewsT_false_unify hrest
    exact ⟨hpkgLen.trans hGlen, fun j => hall j.val (by rw [hGlen]; exact j.isLt)⟩
  · -- Flat case: `pkg = G`, and restoration is the identity on every member
    rw [hE] at hrest
    simp only [RestoreViewsT, ↓reduceIte, Option.some.injEq] at hrest
    subst hrest
    have hregNil : syn.registry = [] := List.isEmpty_iff.mp hE
    obtain ⟨_, _, _, hgenWF, _, _, _, _⟩ :=
      hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hIdxNp := (genSort_noPriv P b syn bev hlay).2
    have hname : ∀ n, M.template (.name n) = none ∧ M.recName (.name n) = none :=
      fun _ => ⟨rfl, rfl⟩
    have hPcl : ∀ x ∈ syn.genP, x.2.ClosedAt 0 := binderScopeG_closedAt hgenWF.2.1
    have hidx : ∀ j, ∀ x ∈ (syn.genSorts j).indices, genTermNoPriv x.2 ∧ x.2.ClosedAt 0 :=
      fun j x hx => ⟨hIdxNp j x hx, binderScopeG_closedAt (hgenWF.2.2 j).2.1 x hx⟩
    have hfam := fun j => (genSorts_heads_of_registry_nil P b syn hlay hregNil j).1
    have hrec := fun j => (genSorts_heads_of_registry_nil P b syn hlay hregNil j).2
    have hctor := genSorts_ctor_noPriv_of_registry_nil P b syn bev hlay hregNil
    refine ⟨hGlen, fun j => ?_⟩
    obtain ⟨⟨rn, hrn⟩, ⟨fn, hfn⟩, hty⟩ :=
      generateViewsT_restore_type (bl := syn.universes.map ULevel.param)
        (rl := syn.recUniverses.map ULevel.param) (rn := syn.recUniverses) (elim := syn.elim)
        (kf := syn.kFlag) hname hPcl hidx hfam hrec hctor j
    refine ⟨eq_getD_self_of_name (f := M.recName) (fun _ => rfl) hrn,
      eq_getD_self_of_name (f := M.ownerName) (fun _ => rfl) hfn,
      rfl, rfl, rfl, rfl, rfl, rfl, hty, ⟨rfl, fun c hc => ?_⟩⟩
    obtain ⟨⟨cn, hcn⟩, hr⟩ := generateViewsT_restore_rule hname hPcl hidx hfam hrec hctor j c hc
    exact ⟨eq_getD_self_of_name (f := M.ctorLabel) (fun _ => rfl) hcn, rfl, hr⟩

/-! ### 2. `TeleReads`, `restoreBindersT_decompose`, and unified stage-to-public bridges -/

/-- Telescope-reading relation on `GenTerm` binders: zero-cast inductive packaging of
`reads_bindRaw_cons` so telescoping binders compose via `append`/`snoc` and close via `bindRaw`. -/
inductive TeleReads {ζ : Sigs} (E : Env ζ) (R : HeadRuleSet ζ)
    {pre : punitEnv.as ⟶ E.as} (ρ : Roles E pre) (ps : List Name) (hnd : ps.Nodup) :
    ∀ {n : Nat} (pref : List Nat), pref.length = n → Ctx ζ ps.length 0 n →
      List (OpenBinderH GenHead) → ∀ {m : Nat}, Ctx ζ ps.length n m → Prop
  | nil {n : Nat} pref hlen Γ : TeleReads E R ρ ps hnd pref hlen Γ ([]) .nil
  | cons {n : Nat} pref hlen Γ x A bs {m : Nat} A' {Δ : Ctx ζ ps.length (n + 1) m}
      (hx : x ∉ pref) (hclA : A.ClosedAt 0)
      {tA : Term} (htA : GenTerm.toTerm? A = some tA)
      (hrA : Reads E R ρ ps hnd (LocalContext.ofCtx Γ) (localMapT pref n) tA A')
      (hrest : TeleReads E R ρ ps hnd (pref ++ [x]) (by simp [hlen]) (Γ.snoc A') bs Δ) :
      TeleReads E R ρ ps hnd pref hlen Γ ((x, A) :: bs) (Tele.snoc .nil A' ++ Δ)

theorem TeleReads.length_eq {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m : Nat} {pref : List Nat} {hlen : pref.length = n} {Γ : Ctx ζ ps.length 0 n}
    {bs : List (OpenBinderH GenHead)} {Δ : Ctx ζ ps.length n m}
    (h : TeleReads E R ρ ps hnd pref hlen Γ bs Δ) : m = n + bs.length := by
  induction h with
  | nil _ _ _ => simp
  | cons _ _ _ _ _ _ _ _ _ _ ih => simp; omega

theorem TeleReads.closedAt {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m : Nat} {pref : List Nat} {hlen : pref.length = n} {Γ : Ctx ζ ps.length 0 n}
    {bs : List (OpenBinderH GenHead)} {Δ : Ctx ζ ps.length n m}
    (h : TeleReads E R ρ ps hnd pref hlen Γ bs Δ) : ∀ b ∈ bs, b.2.ClosedAt 0 := by
  induction h with
  | nil _ _ _ => intro _ hb; cases hb
  | cons _ _ _ _ _ _ _ _ hclA _ _ _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hclA
    · exact ih b hb'

theorem TeleReads.append {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m k : Nat} {pref : List Nat} {hlen : pref.length = n} {Γ : Ctx ζ ps.length 0 n}
    {bs₁ bs₂ : List (OpenBinderH GenHead)}
    {Δ₁ : Ctx ζ ps.length n m} {Δ₂ : Ctx ζ ps.length m k}
    (h₁ : TeleReads E R ρ ps hnd pref hlen Γ bs₁ Δ₁)
    (h₂ : TeleReads E R ρ ps hnd (pref ++ bs₁.map Prod.fst)
      (by simp [hlen, h₁.length_eq]) (Γ ++ Δ₁) bs₂ Δ₂) :
    TeleReads E R ρ ps hnd pref hlen Γ (bs₁ ++ bs₂) (Δ₁ ++ Δ₂) := by
  induction h₁ with
  | nil pref hlen Γ =>
    simpa only [List.map_nil, List.append_nil, List.nil_append, Tele.append_nil, Tele.nil_append] using h₂
  | @cons n₀ pref hlen Γ x A bs m₀ A' Δ₁' hx hclA tA htA hrA hrest ih =>
    have hΓeq : Γ ++ (Tele.snoc .nil A' ++ Δ₁') = Γ.snoc A' ++ Δ₁' := by
      rw [← Tele.append_assoc]; rfl
    have hprefEq : pref ++ ((x, A) :: bs).map Prod.fst = (pref ++ [x]) ++ bs.map Prod.fst := by
      simp [List.append_assoc]
    have h₂' : TeleReads E R ρ ps hnd ((pref ++ [x]) ++ bs.map Prod.fst)
        (by simp [hlen, hrest.length_eq]; omega) (Γ.snoc A' ++ Δ₁') bs₂ Δ₂ := by
      convert h₂ using 1
      · exact hprefEq.symm
      · exact hΓeq.symm
    have hcomb := ih h₂'
    rw [List.cons_append, Tele.append_assoc]
    exact .cons pref hlen Γ x A (bs ++ bs₂) A' hx hclA htA hrA hcomb

theorem TeleReads.snoc {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m : Nat} {pref : List Nat} {hlen : pref.length = n} {Γ : Ctx ζ ps.length 0 n}
    {bs : List (OpenBinderH GenHead)} {Δ : Ctx ζ ps.length n m}
    (h₁ : TeleReads E R ρ ps hnd pref hlen Γ bs Δ)
    {x : Nat} {A : GenTerm} {tA : Term} {A' : Expr ζ ps.length m}
    (hx : x ∉ pref ++ bs.map Prod.fst) (hclA : A.ClosedAt 0)
    (htA : GenTerm.toTerm? A = some tA)
    (hrA : Reads E R ρ ps hnd (LocalContext.ofCtx (Γ ++ Δ))
      (localMapT (pref ++ bs.map Prod.fst) m) tA A') :
    TeleReads E R ρ ps hnd pref hlen Γ (bs ++ [(x, A)]) (Δ.snoc A') := by
  have hlen1 : (pref ++ bs.map Prod.fst).length = m := by simp [hlen, h₁.length_eq]
  have hsingle : TeleReads E R ρ ps hnd (pref ++ bs.map Prod.fst)
      hlen1 (Γ ++ Δ) ([(x, A)]) (Tele.snoc .nil A') := by
    have h := TeleReads.cons (pref ++ bs.map Prod.fst) hlen1 (Γ ++ Δ)
      x A ([]) A' hx hclA htA hrA (TeleReads.nil (n := m + 1) _ (by simp [hlen, h₁.length_eq]; omega) _)
    simpa only [Tele.append_nil] using h
  simpa only [Tele.append_snoc, Tele.append_nil] using h₁.append hsingle

private theorem ctx_pi_snoc_nil {ζ : Sigs} {ℓ n m : Nat}
    (A : Expr ζ ℓ n) (Δ : Ctx ζ ℓ (n + 1) m) (B : Expr ζ ℓ m) :
    (Tele.snoc .nil A ++ Δ).pi B = .forallE A (Δ.pi B) := by
  induction Δ with
  | nil => rfl
  | snoc Δ' C ih => exact ih (.forallE C B)

private theorem ctx_lam_snoc_nil {ζ : Sigs} {ℓ n m : Nat}
    (A : Expr ζ ℓ n) (Δ : Ctx ζ ℓ (n + 1) m) (B : Expr ζ ℓ m) :
    (Tele.snoc .nil A ++ Δ).lam B = .lam A (Δ.lam B) := by
  induction Δ with
  | nil => rfl
  | snoc Δ' C ih => exact ih (.lam C B)

theorem TeleReads.bindRaw {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {isLam : Bool} {n m : Nat} {pref : List Nat} {hlen : pref.length = n}
    {Γ : Ctx ζ ps.length 0 n} {bs : List (OpenBinderH GenHead)} {Δ : Ctx ζ ps.length n m}
    {body : GenTerm} {tBody : Term} {B' : Expr ζ ps.length m}
    (h : TeleReads E R ρ ps hnd pref hlen Γ bs Δ)
    (hclBody : body.ClosedAt 0)
    (htBody : GenTerm.toTerm? body = some tBody)
    (hrBody : Reads E R ρ ps hnd (LocalContext.ofCtx (Γ ++ Δ))
      (localMapT (pref ++ bs.map Prod.fst) m) tBody B') :
    ∃ tFull : Term, GenTerm.toTerm? (OpenTermH.bindRaw isLam bs body) = some tFull ∧
      Reads E R ρ ps hnd (LocalContext.ofCtx Γ) (localMapT pref n) tFull
        (if isLam then Δ.lam B' else Δ.pi B') := by
  induction h with
  | nil pref hlen Γ =>
    simp only [List.map_nil, List.append_nil, Tele.append_nil] at hrBody
    cases isLam <;> exact ⟨tBody, htBody, hrBody⟩
  | @cons n₀ pref hlen Γ x A bs m₀ A' Δ' hx hclA tA htA hrA hrest ih =>
    have hΓeq : Γ ++ (Tele.snoc .nil A' ++ Δ') = Γ.snoc A' ++ Δ' := by
      rw [← Tele.append_assoc]; rfl
    have hprefEq : pref ++ ((x, A) :: bs).map Prod.fst = (pref ++ [x]) ++ bs.map Prod.fst := by
      simp [List.append_assoc]
    have hrBody' : Reads E R ρ ps hnd (LocalContext.ofCtx (Γ.snoc A' ++ Δ'))
        (localMapT ((pref ++ [x]) ++ bs.map Prod.fst) m₀) tBody B' := by
      rwa [← hΓeq, ← hprefEq]
    obtain ⟨tRest, htRest, hrRest⟩ := ih hrBody'
    have hclRest : (OpenTermH.bindRaw isLam bs body).ClosedAt 0 :=
      openTerm_closedAt_bindRaw hrest.closedAt hclBody
    subst hlen
    obtain ⟨tFull, htFull, hrFull⟩ :=
      reads_bindRaw_cons (isLam := isLam) hx htA htRest hclRest hrA hrRest
    refine ⟨tFull, htFull, ?_⟩
    cases isLam
    · simpa only [Bool.false_eq_true, ↓reduceIte, ctx_pi_snoc_nil] using hrFull
    · simpa only [↓reduceIte, ctx_lam_snoc_nil] using hrFull

theorem genTerm_toTerm?_apps :
    ∀ {f : GenTerm} {xs : List GenTerm} {tf : Term} {txs : List Term},
      GenTerm.toTerm? f = some tf →
      xs.mapM GenTerm.toTerm? = some txs →
      GenTerm.toTerm? (OpenTermH.apps f xs) = some (txs.foldl Term.app tf)
  | _, [], tf, txs, hf, hxs => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at hxs
    subst hxs; exact hf
  | f, x :: xs, tf, txs, hf, hxs => by
    simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hxs
    obtain ⟨tx, htx, txs', htxs', rfl⟩ := hxs
    have hfx : GenTerm.toTerm? (.app f x) = some (.app tf tx) := by
      simp [GenTerm.toTerm?, hf, htx]
    change GenTerm.toTerm? (OpenTermH.apps (.app f x) xs) = some (txs'.foldl Term.app (.app tf tx))
    exact genTerm_toTerm?_apps hfx htxs'

theorem foldl_app_ofFn {ζ : Sigs} {ℓ n : Nat} :
    ∀ {k : Nat} (hd : Expr ζ ℓ n) (args : Fin k → Expr ζ ℓ n),
      (List.ofFn args).foldl Expr.app hd = hd.apps args
  | 0, hd, _ => rfl
  | k + 1, hd, args => by
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_app_ofFn hd (fun i => args i.castSucc)]
    exact (Expr.apps_last hd args).symm

theorem list_mapM_append_iff {α β : Type} {f : α → Option β} :
    ∀ {l₁ l₂ : List α} {ys : List β},
      (l₁ ++ l₂).mapM f = some ys ↔
        ∃ ys₁ ys₂, l₁.mapM f = some ys₁ ∧ l₂.mapM f = some ys₂ ∧ ys = ys₁ ++ ys₂
  | [], l₂, ys => by
    simp only [List.nil_append, List.mapM_nil, pure, Option.some.injEq]
    constructor
    · intro h; exact ⟨[], ys, rfl, h, rfl⟩
    · rintro ⟨_, ys₂, rfl, h, rfl⟩; exact h
  | x :: l₁, l₂, ys => by
    simp only [List.cons_append, List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq]
    constructor
    · rintro ⟨y, hy, rest, hrest, rfl⟩
      obtain ⟨ys₁, ys₂, h1, h2, rfl⟩ := list_mapM_append_iff.mp hrest
      exact ⟨y :: ys₁, ys₂, ⟨y, hy, ys₁, h1, rfl⟩, h2, rfl⟩
    · rintro ⟨ys₁, ys₂, ⟨y, hy, ys₁', h1, rfl⟩, h2, rfl⟩
      exact ⟨y, hy, ys₁' ++ ys₂, list_mapM_append_iff.mpr ⟨ys₁', ys₂, h1, h2, rfl⟩, rfl⟩

/-- Decompose `restoreBindersT P template recName (OpenTermH.bindRaw isLam (P ++ rest) body) = some e'`
into restored binders `rest'` and restored body `body'`. -/
theorem restoreBindersT_decompose (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (htpl : ∀ hd t, template hd = some t → t.ClosedAt 0 ∧ ∀ y, t.freeIn y = true → y ∈ P.map Prod.fst)
    {isLam : Bool} {rest : List (OpenBinderH GenHead)} {body e' : GenTerm}
    (hne : rest ≠ [])
    (hPcl : ∀ x ∈ P, x.2.ClosedAt 0)
    (hRcl : ∀ x ∈ rest, x.2.ClosedAt 0) (hBcl : body.ClosedAt 0)
    (hres : restoreBindersT P template recName (OpenTermH.bindRaw isLam (P ++ rest) body) = some e') :
    ∃ (rest' : List (OpenBinderH GenHead)) (body' : GenTerm),
      rest.mapM (fun p => (restoreExprT P template recName p.2).map (p.1, ·)) = some rest' ∧
      restoreExprT P template recName body = some body' ∧
      e' = OpenTermH.bindRaw isLam (P ++ rest') body' := by
  have hsubCl : (OpenTermH.bindRaw isLam rest body).ClosedAt 0 := openTerm_closedAt_bindRaw hRcl hBcl
  have hopen : openBindersT (OpenTermH.bindRaw isLam (P ++ rest) body) (OpenTermH.vars P) =
      some (OpenTermH.bindRaw isLam rest body) := by
    rw [OpenTermH.bindRaw_append]; exact openBindersT_bindRaw isLam P hPcl hsubCl
  have hlamMatch : (match OpenTermH.bindRaw isLam (P ++ rest) body with
      | .lam _ _ => true | _ => false) = isLam := by
    cases hsp : P ++ rest with
    | nil => cases hne (by simp at hsp; exact hsp.2)
    | cons _ _ => cases isLam <;> rfl
  simp only [restoreBindersT, hopen, Option.bind_some, Option.map_eq_some_iff] at hres
  obtain ⟨rBody, hrBody, rfl⟩ := hres
  rw [restoreExprT_bindRaw P template recName htpl isLam rest body] at hrBody
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrBody
  obtain ⟨rest', hrest', body', hbody', rfl⟩ := hrBody
  refine ⟨rest', body', hrest', hbody', ?_⟩
  conv_lhs => arg 1; exact hlamMatch
  exact (OpenTermH.bindRaw_append isLam P rest' body').symm

private theorem tele_le_end_rr {α : Nat → Type} : ∀ {a b : Nat}, Tele α a b → a ≤ b
  | _, _, .nil => Nat.le_refl _
  | _, _, .snoc Δ _ => Nat.le_succ_of_le (tele_le_end_rr Δ)

private theorem tele_castEnd_append {α : Nat → Type} {a b c c' : Nat} (h : c = c')
    (Δ₁ : Tele α a b) (Δ₂ : Tele α b c) :
    (Δ₁ ++ Δ₂).castEnd h = Δ₁ ++ Δ₂.castEnd h := by
  subst h; rfl

private theorem ctx_entry_castEnd_rr {ζ : Sigs} {ℓ a b b' : Nat} (h : b = b')
    (Δ : Ctx ζ ℓ a b) {p : Nat} (ha : a ≤ p) (hb : p < b') :
    Ctx.entry (Δ.castEnd h) ha hb = Ctx.entry Δ ha (h ▸ hb) := by
  subst h; rfl

private theorem teleTake_entry_rr {ζ : Sigs} {ℓ a n : Nat}
    (Φ : Ctx ζ ℓ a (a + n)) (m : Nat) (hm : m ≤ n) {p : Nat} (ha : a ≤ p) (hb : p < a + m) :
    Ctx.entry (teleTake Φ m hm) ha hb = Ctx.entry Φ ha (Nat.lt_of_lt_of_le hb (Nat.add_le_add_left hm a)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [teleTake_succ Φ ⟨m, hm⟩]
    by_cases hp : p = a + m
    · subst hp; simp only [Ctx.entry, ↓reduceDIte]; exact teleTake_entry Φ ⟨m, hm⟩
    · simp only [Ctx.entry, hp, ↓reduceDIte]
      exact ih (Nat.le_of_succ_le hm) (by omega)

private theorem substWF_liftN_rr {ζ : Sigs} {E : Env ζ} {ℓ a b k : Nat}
    {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b} {Δ : Ctx ζ ℓ a (a + k)} {σ : Subst ζ ℓ a b}
    (hσ : E[Γ] ⊢ σ ⊣ Γ₀) (hΓ' : E[Γ ++ Ctx.substN σ k Δ] ⊢ ok) :
    E[Γ ++ Ctx.substN σ k Δ] ⊢ σ.liftN k ⊣ (Γ₀ ++ Δ) := by
  induction Δ using Tele.addInduction with
  | nil => exact hσ
  | snoc m' Δ'' B ih' =>
    cases hΓ' with
    | snoc hΓ'' hB =>
      have hprev : E[Γ ++ Ctx.substN σ m' Δ''] ⊢ σ.liftN m' ⊣ (Γ₀ ++ Δ'') := ih' hΓ''
      have hwfNext : E[(Γ ++ Ctx.substN σ m' Δ'').snoc (B.subst (σ.liftN m'))] ⊢ ok :=
        Tele.Forall.snoc hΓ'' hB
      intro v; cases v using Fin.lastCases with
      | last =>
        change E[(Γ ++ Ctx.substN σ m' Δ'').snoc (B.subst (σ.liftN m'))] ⊢
          (σ.liftN m').lift (Fin.last (a + m')) :
          (((Γ₀ ++ Δ'').snoc B).get (Fin.last (a + m'))).subst (σ.liftN m').lift
        rw [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift]
        have hv := hwfNext.var (Fin.last (b + m'))
        simpa [Ctx.get_last, Ctx.substN, Tele.append_snoc] using hv
      | cast w =>
        have hw := hprev w
        change E[(Γ ++ Ctx.substN σ m' Δ'').snoc (B.subst (σ.liftN m'))] ⊢
          (σ.liftN m').lift w.castSucc :
          (((Γ₀ ++ Δ'').snoc B).get w.castSucc).subst (σ.liftN m').lift
        rw [Subst.lift_castSucc, Ctx.get_castSucc, Expr.wk_subst_lift]
        exact hw.wk (B.subst (σ.liftN m'))

private theorem teleWF_subst_rr {ζ : Sigs} {E : Env ζ} {ℓ a b k : Nat}
    {Γ₀ : Ctx ζ ℓ 0 a} {Γ : Ctx ζ ℓ 0 b} {Δ : Ctx ζ ℓ a (a + k)} {σ : Subst ζ ℓ a b}
    (hΔ : TeleWF E (fun _ => True) Γ₀ Δ) (hΓ : E[Γ] ⊢ ok) (hσ : E[Γ] ⊢ σ ⊣ Γ₀) :
    TeleWF E (fun _ => True) Γ (Ctx.substN σ k Δ) := by
  induction Δ using Tele.addInduction with
  | nil => exact .nil
  | snoc m Δ' A ih =>
    cases hΔ with
    | snoc hΔ' hA =>
      have hSub' := ih hΔ'
      have hΓ' : E[Γ ++ Ctx.substN σ m Δ'] ⊢ ok := hSub'.appendCtxWF hΓ
      have hLift := substWF_liftN_rr hσ hΓ'
      obtain ⟨u, _, hAu⟩ := hA
      exact .snoc hSub' ⟨u, trivial, hAu.substitution hLift⟩

private theorem ctxWF_to_teleWF_rr {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (h : E[Γ] ⊢[K] ok) : TeleWFR E K (fun _ => True) .nil Γ := by
  induction Γ with
  | nil => exact .nil
  | snoc Γ' A ih =>
    cases h with
    | snoc h' hA =>
      obtain ⟨u, hAu⟩ := hA
      exact .snoc (ih h') ⟨u, trivial, by rwa [Tele.nil_append]⟩

private theorem ren_liftN_natAdd_rr {m n : Nat} (ρ : Ren m n) :
    ∀ (k : Nat) (r : Fin k), Ren.liftN ρ k (Fin.natAdd m r) = Fin.natAdd n r
  | 0, r => Fin.elim0 r
  | k + 1, r => by
    cases r using Fin.lastCases with
    | last =>
      have h1 : Fin.natAdd m (Fin.last k) = Fin.last (m + k) := Fin.ext rfl
      have h2 : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := Fin.ext rfl
      rw [h1, h2]
      exact Ren.lift_last _
    | cast r' =>
      change (Ren.liftN ρ k).lift (Fin.natAdd m r').castSucc = (Fin.natAdd n r').castSucc
      rw [Ren.lift_castSucc, ren_liftN_natAdd_rr ρ k r']

private theorem teleWFR_to_all {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ a b : Nat}
    {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (h : TeleWFR E K P Γ Δ) : TeleWF E P Γ Δ := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hp, hty⟩ := ht
    exact .snoc ih ⟨u, hp, hty.mono (K₂ := .all) (fun _ _ _ => trivial)⟩

private theorem sortType_congr_sort {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι)
    (η : Head ζ (.inductive ι)) {ℓ n : Nat} {s₁ s₂ : ι.SortIdx} (hs : s₁ = s₂)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (is₁ : Fin (ι.allNindices s₁) → Expr ζ ℓ n) (is₂ : Fin (ι.allNindices s₂) → Expr ζ ℓ n)
    (his : ∀ i, is₁ i = is₂ (i.cast (congrArg ι.allNindices hs))) :
    I.sortType η s₁ ls ps is₁ = I.sortType η s₂ ls ps is₂ := by
  subst hs; congr 1; funext i; exact his i

private theorem sortType_rename_rr {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι)
    (η : Head ζ (.inductive ι)) {ℓ n₁ n₂ : Nat} (ρ : Ren n₁ n₂) (ts : ι.SortIdx)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n₁)
    (is : Fin (ι.allNindices ts) → Expr ζ ℓ n₁) :
    (I.sortType η ts ls ps is).rename ρ =
      I.sortType η ts ls (fun q => (ps q).rename ρ) (fun i => (is i).rename ρ) := by
  cases ts with
  | inl s' => rfl
  | inr a' =>
    rw [Inductive.sortType_inr, Inductive.sortType_inr, Expr.rename.ind]
    congr 1; funext q
    exact Expr.subst_rename _ _ _

/-- Iterated Π-injectivity along a pair of telescopes `Δ₁, Δ₂ : Ctx ζ ℓ a (a + k)`. -/
theorem ctx_pi_typeEq_inv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ a : Nat} :
    ∀ {k : Nat} {Γ : Ctx ζ ℓ 0 a} {Δ₁ Δ₂ : Ctx ζ ℓ a (a + k)} {R₁ R₂ : Expr ζ ℓ (a + k)},
      (E[Γ] ⊢ ok) →
      (E[Γ] ⊢ Δ₁.pi R₁ ≡ Δ₂.pi R₂ typ) →
      CtxEquiv E (Γ ++ Δ₁) (Γ ++ Δ₂) ∧ (E[Γ ++ Δ₁] ⊢ ok) ∧ (E[Γ ++ Δ₁] ⊢ R₁ ≡ R₂ typ)
  | 0, Γ, Δ₁, Δ₂, R₁, R₂, hΓ, hEq => by
    cases Δ₁ with
    | nil =>
      cases Δ₂ with
      | nil => exact ⟨ctxEquiv_refl hΓ, hΓ, hEq⟩
      | snoc Δ₂' _ => exact absurd (tele_le_end_rr Δ₂') (Nat.not_succ_le_self _)
    | snoc Δ₁' _ => exact absurd (tele_le_end_rr Δ₁') (Nat.not_succ_le_self _)
  | k + 1, Γ, Δ₁, Δ₂, R₁, R₂, hΓ, hEq => by
    cases Δ₁ with
    | snoc Δ₁' A₁ =>
      cases Δ₂ with
      | snoc Δ₂' A₂ =>
        change E[Γ] ⊢ Ctx.pi (.forallE A₁ R₁) Δ₁' ≡ Ctx.pi (.forallE A₂ R₂) Δ₂' typ at hEq
        have ⟨hCtx', hwf', hPi⟩ := ctx_pi_typeEq_inv hE hΓ hEq
        have ⟨hA, hR⟩ := TypeEq.forallE_inj hE hwf' hPi
        exact ⟨.snoc hCtx' hA, hwf'.snoc hA.left, hR⟩

/-- Iterated Π-injectivity from the empty context (`a = 0`, arbitrary `n`). -/
theorem ctx_pi_typeEq_inv_nil {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ : Nat} :
    ∀ {n : Nat} {Δ₁ Δ₂ : Ctx ζ ℓ 0 n} {R₁ R₂ : Expr ζ ℓ n},
      (E[.nil] ⊢ Δ₁.pi R₁ ≡ Δ₂.pi R₂ typ) →
      CtxEquiv E Δ₁ Δ₂ ∧ (E[Δ₁] ⊢ ok) ∧ (E[Δ₁] ⊢ R₁ ≡ R₂ typ)
  | 0, .nil, .nil, _, _, hEq => ⟨.nil, .nil, hEq⟩
  | n + 1, .snoc Δ₁' A₁, .snoc Δ₂' A₂, R₁, R₂, hEq => by
    change E[.nil] ⊢ Ctx.pi (.forallE A₁ R₁) Δ₁' ≡ Ctx.pi (.forallE A₂ R₂) Δ₂' typ at hEq
    have ⟨hCtx', hwf', hPi⟩ := ctx_pi_typeEq_inv_nil hE hEq
    have ⟨hA, hR⟩ := TypeEq.forallE_inj hE hwf' hPi
    exact ⟨.snoc hCtx' hA, hwf'.snoc hA.left, hR⟩

/-- `TypeEq` between two `.ind` applications with the same head and sort implies level equality,
parameter `Defeq`, and index `Defeq`. -/
theorem ind_typeEq_inv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hEq : E[Γ] ⊢ .ind η s ls₁ ps₁ is₁ ≡ .ind η s ls₂ ps₂ is₂ typ) :
    ls₁ = ls₂ ∧
      (∀ p, ∃ t : Expr ζ ℓ n, E[Γ] ⊢ ps₁ p ≡ ps₂ p : t) ∧
      (∀ i, ∃ t : Expr ζ ℓ n, E[Γ] ⊢ is₁ i ≡ is₂ i : t) := by
  obtain ⟨u, hDef⟩ := TypeEq.sort_uniq hE hΓ hEq
  obtain ⟨_, _, _, _, hSortEq⟩ := hDef.left.ind_inv
  have huEq : u = (E.get η).block.level{ls₁} := TypeEq.sort_inj hE hΓ hSortEq
  rw [huEq] at hDef
  exact Defeq.ind_inj hE hΓ hDef

/-- `TypeEq` between two `sortType` applications of the same sort `sSort` implies index `Defeq`. -/
theorem sortType_typeEq_indices_inv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {ι : IndSig} {η : Head ζ (.inductive ι)} {sSort : ι.SortIdx}
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ}
    {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.allNindices sSort) → Expr ζ ℓ n}
    (hΓ : E[Γ] ⊢ ok)
    (hEq : E[Γ] ⊢ (E.get η).block.sortType η sSort ls₁ ps₁ is₁ ≡
      (E.get η).block.sortType η sSort ls₂ ps₂ is₂ typ) :
    ∀ i : Fin (ι.allNindices sSort), ∃ t : Expr ζ ℓ n, E[Γ] ⊢ is₁ i ≡ is₂ i : t := by
  cases sSort with
  | inl s =>
    exact (ind_typeEq_inv hE hΓ hEq).2.2
  | inr a =>
    simp only [Inductive.sortType] at hEq
    have ⟨_, _, his⟩ := ind_typeEq_inv hE hΓ hEq
    intro i
    have h1 := his (i.cast ((E.get η).block.auxSorts a).nindices_eq.symm)
    have hcc : Fin.cast ((E.get η).block.auxSorts a).nindices_eq
        (Fin.cast ((E.get η).block.auxSorts a).nindices_eq.symm i) = i := Fin.ext rfl
    rwa [hcc] at h1

/-- Unified `RowFieldExchange` for every sort (primary and auxiliary) and constructor of `blockOf`. -/
theorem blockOf_all_rowFieldExchange (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (sSort : (blockSig P b syn bev).SortIdx) (c : Fin ((blockSig P b syn bev).allNctors sSort)) :
    RowFieldExchange (P.E.snoc (.inductive (blockOf P b syn bev))) .here
      (blockDecor P b syn bev) sSort c := by
  cases sSort with
  | inl s => exact blockOf_primary_rowFieldExchange P b syn bev hlay s c
  | inr a => exact blockOf_aux_rowFieldExchange P b syn bev hlay a c

/-- Unified `publicIhCoreIdx` identity for `blockDecor` (primary and auxiliary). -/
theorem publicIhCoreIdx_blockDecor (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (sSort : (blockSig P b syn bev).SortIdx) (c : Fin ((blockSig P b syn bev).allNctors sSort))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs sSort c)) :
    publicIhCoreIdx (blockDecor P b syn bev) sSort c k = k := by
  cases sSort with
  | inl s => exact publicIhCoreIdx_blockDecor_prim P b syn bev s c k
  | inr a => exact publicIhCoreIdx_blockDecor_aux P b syn bev a c k

/-- Convert `sSort : (blockSig P b syn bev).SortIdx` to `Fin (b.types.length + syn.registry.length)`. -/
def fromSortIdx (p r : Nat) : Fin p ⊕ Fin r → Fin (p + r)
  | .inl s => Fin.castAdd r s
  | .inr a => Fin.natAdd p a

theorem toSortIdx_fromSortIdx (p r : Nat) (s : Fin p ⊕ Fin r) :
    toSortIdx p r (fromSortIdx p r s) = s := by
  cases s with
  | inl s => exact toSortIdx_castAdd p r s
  | inr a => exact toSortIdx_natAdd p r a

theorem fromSortIdx_toSortIdx (p r : Nat) (j : Fin (p + r)) :
    fromSortIdx p r (toSortIdx p r j) = j := by
  unfold toSortIdx
  split <;> ext <;> simp [fromSortIdx]
  omega

/-- Constructor index conversion from `blockSig.allNctors sSort` to `ctorsOfT syn.outss`. -/
def toExpCtorIdx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort)) :
    Fin (ctorsOfT syn.outss (fromSortIdx b.types.length syn.registry.length sSort).val) :=
  match sSort, c with
  | .inl s, c => c.cast (bev.dims_prim_ctors s)
  | .inr a, c => c.cast (bev.dims_aux_ctors a)

/-- Unified arity equality `ev.nf = ι.allCtorArity sSort c`. -/
theorem blockSig_allCtorArity_eq_nf (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort)) :
    (blockSig P b syn bev).allCtorArity sSort c =
      (bev.ctor (fromSortIdx b.types.length syn.registry.length sSort)
        (toExpCtorIdx P b syn bev sSort c)).nf := by
  cases sSort with
  | inl s =>
    dsimp [blockSig, IndSig.allCtorArity, fromSortIdx, toExpCtorIdx]
    exact (bev.ctor (Fin.castAdd syn.registry.length s)
      (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields
  | inr a =>
    exact (bev.dims_aux_nf a c).symm

/-- Unified `CtxEquiv` between `extMapCtx ev.Φ` and `dec.srcFields sSort c` over `I.params.map stepSig`. -/
theorem blockOf_stage_fields_ctxEquiv (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let ev := bev.ctor (fromSortIdx b.types.length syn.registry.length sSort)
      (toExpCtorIdx P b syn bev sSort c)
    CtxEquiv E₁
      (I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ)
      (I.params.map stepSig ++
        ((blockDecor P b syn bev).srcFields sSort c).castEnd
          (congrArg (bev.fe.np + ·) (blockSig_allCtorArity_eq_nf P b syn bev sSort c))) := by
  intro I E₁ stepSig ev
  have hweaken : ∀ {n : Nat} {G₁ G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
      CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
    intro n G₁ G₂ h; induction h with
    | nil => exact .nil
    | snoc _ ht ih => exact .snoc ih (ht.mono (K₂ := .all) (fun _ _ _ => trivial))
  cases sSort with
  | inl s => exact hweaken (prim_ctxEquivNoRec P b syn bev hlay s c)
  | inr a => exact hweaken (aux_ctxEquivNoRec P b syn bev hlay a c)

/-- Congruence for `Expr.ind` in its level, parameter and index arguments. -/
private theorem ind_congr_rr {ζ : Sigs} {ℓ n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
    {ls₁ ls₂ : Fin ι.nlevels → Level ℓ} {ps₁ ps₂ : Fin ι.nparams → Expr ζ ℓ n}
    {is₁ is₂ : Fin (ι.nindices s) → Expr ζ ℓ n} (hl : ls₁ = ls₂) (hp : ps₁ = ps₂) (hi : is₁ = is₂) :
    Expr.ind η s ls₁ ps₁ is₁ = Expr.ind η s ls₂ ps₂ is₂ := by
  subst hl hp hi; rfl

/-- Index part of `blockOf_stage_auxRet_eq`. -/
private theorem blockOf_stage_auxRet_index (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin (blockSig P b syn bev).nnested)
    (c : Fin ((blockSig P b syn bev).allNctors (.inr a))) :
    let E₁ := P.E.snoc (.inductive (blockOf P b syn bev))
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let ev := bev.ctor (fromSortIdx b.types.length syn.registry.length (.inr a))
      (toExpCtorIdx P b syn bev (.inr a) c)
    let arity := ι.allCtorArity (.inr a) c
    let hnf : arity = ev.nf := blockSig_allCtorArity_eq_nf P b syn bev (.inr a) c
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields (.inr a) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive ι) := .step .refl
    let e := bev.entry a
    let d₀ := bev.entryDecor a
    ∀ i : Fin (e.J.nindices e.sort),
      Expr.rename (Fin.cast (congrArg (bev.fe.np + ·) hnf))
          (Expr.subst (fun v => axMap stepSig (primTerm P b syn bev) (Subst.liftN e.d (e.J.allCtorArity (.inl e.sort) c) v))
            (Expr.instL e.us (Expr.map stepSig (Expr.subst
              (Fin.append
                (fun q : Fin e.J.nparams => (.var ⟨q.val, by omega⟩ :
                  Expr P.ζ e.J.nlevels (e.J.nparams + e.J.allCtorArity (.inl e.sort) c)))
                fun f => .var ⟨e.J.nparams + ((d₀.ctorPerm (.inl e.sort) c).toLean (Fin.castAdd (e.J.ctors e.sort c).nrecFields f)).val,
                  by
                    have hlt : ((d₀.ctorPerm (.inl e.sort) c).toLean (Fin.castAdd (e.J.ctors e.sort c).nrecFields f)).val <
                        e.J.allCtorArity (.inl e.sort) c :=
                      ((d₀.ctorPerm (.inl e.sort) c).toLean _).isLt
                    omega⟩)
              (Expr.instL Level.param (((P.E.get e.η).block.ctors e.sort c).targetIndices i)))))) =
        Expr.rename (Fin.cast (congrArg (bev.fe.np + ·) hnf))
          (Expr.subst
            (Fin.append ((E₁.get .here).block.auxParams .here a Level.param psPub)
              fun f => fdsPub (f.cast (((E₁.get .here).block.auxSorts a).ctorArity_eq c).1))
            (Expr.instL ((E₁.get .here).block.auxLevels a Level.param)
              (((E₁.get ((E₁.get .here).block.auxSorts a).head).block.ctors ((E₁.get .here).block.auxSorts a).sort
                  (c.cast ((E₁.get .here).block.auxSorts a).nctors_eq.symm)).targetIndices
                ((i.cast ((E₁.get .here).block.auxSorts a).nindices_eq).cast
                  ((E₁.get .here).block.auxSorts a).nindices_eq.symm)))) := by
  intro E₁ dec ι ev arity hnf psPub fdsPub stepSig e d₀ i
  have hAuxLevels : (E₁.get .here).block.auxLevels a Level.param = e.us :=
    funext fun q => Level.ext fun ν => by simp [Inductive.auxLevels]; rfl
  have hAuxParams : ∀ (n₀ : Nat) (ps₀ : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length n₀)
      (q : Fin e.J.nparams),
      (E₁.get .here).block.auxParams .here a Level.param ps₀ q =
        (auxParams P b syn bev a q).subst ps₀ := by
    intro n₀ ps₀ q
    have hInstS : Expr.instSelf .here
        (Expr.mapHead (stepSig.toHeadRen.liftSelf (.inductive ι)) (auxParams P b syn bev a q)) =
        auxParams P b syn bev a q := by
      have h := Expr.instSelf_prefix_liftSelf (sig₀ := .inductive ι)
        (Sigs.Prefix.refl (ζ := P.ζ.snoc (.inductive ι))) (auxParams P b syn bev a q)
      have hid : Expr.map Sigs.Prefix.refl (auxParams P b syn bev a q) = auxParams P b syn bev a q :=
        (Expr.functor _ _).map_id_apply (P.ζ.snoc (.inductive ι)) _
      exact h.trans hid
    change Expr.subst ps₀ ((Expr.instSelf .here
      (Expr.mapHead (stepSig.toHeadRen.liftSelf (.inductive ι)) (auxParams P b syn bev a q))){Level.param}) = _
    rw [hInstS, Expr.instL_param]
  have hAuxTarget : ∀ i : Fin (e.J.nindices e.sort),
      (((E₁.get ((E₁.get .here).block.auxSorts a).head).block.ctors ((E₁.get .here).block.auxSorts a).sort
        (c.cast ((E₁.get .here).block.auxSorts a).nctors_eq.symm)).targetIndices i) =
      (((P.E.get e.η).block.ctors e.sort c).targetIndices i).map stepSig := by
    intro i
    change (((P.E.get e.η).map stepSig).block.ctors e.sort c).targetIndices i = _
    rw [Entry.block_map]; rfl
  have hAuxTargetInst :
      ((((E₁.get ((E₁.get .here).block.auxSorts a).head).block.ctors ((E₁.get .here).block.auxSorts a).sort
          (c.cast ((E₁.get .here).block.auxSorts a).nctors_eq.symm)).targetIndices
          ((i.cast ((E₁.get .here).block.auxSorts a).nindices_eq).cast ((E₁.get .here).block.auxSorts a).nindices_eq.symm)){(E₁.get .here).block.auxLevels a Level.param}) =
      ((((P.E.get e.η).block.ctors e.sort c).targetIndices i).map stepSig){e.us} := by
    have hci : ((i.cast ((E₁.get .here).block.auxSorts a).nindices_eq).cast ((E₁.get .here).block.auxSorts a).nindices_eq.symm) = i := Fin.ext rfl
    change Expr.instL ((E₁.get .here).block.auxLevels a Level.param) _ = Expr.instL e.us _
    rw [hci, hAuxTarget i, hAuxLevels]; rfl
  refine Eq.trans (b := Expr.rename (Fin.cast (congrArg (bev.fe.np + ·) hnf))
      (Expr.subst (Fin.append (α := Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity))
        (fun (q : Fin e.J.nparams) => (auxParams P b syn bev a q).subst psPub)
        (fun (f : Fin (e.J.ctors e.sort c).nfields) => fdsPub f))
        (((((P.E.get e.η).block.ctors e.sort c).targetIndices i).map stepSig){e.us}))) ?_ ?_
  · have hInstEq : ∀ {ζ₀ : Sigs} {ℓ₁ ℓ₂ n₀ : Nat} (ls : Fin ℓ₁ → Level ℓ₂) (x : Expr ζ₀ ℓ₁ n₀),
        Expr.instL ls x = x{ls} := fun _ _ => rfl
    simp only [hInstEq]
    rw [Expr.instL_param, Expr.map_subst, Expr.instL_subst, Expr.subst_subst,
      Expr.subst_rename, Expr.subst_rename]
    congr 1
    funext v
    simp only [Subst.comp, Subst.rename, InstLevel.inst, Subst.map]
    cases v using Fin.addCases with
    | left q =>
      rw [Fin.append_left, Fin.append_left]
      simp only [Expr.map.var, Expr.instL.var, Expr.subst_var]
      have hqCast : (⟨q.val, by have := q.isLt; omega⟩ : Fin (e.J.nparams + e.J.allCtorArity (.inl e.sort) c)) =
          Fin.castAdd (e.J.allCtorArity (.inl e.sort) c) q := Fin.ext rfl
      rw [hqCast, Subst.liftN_castAdd, Expr.wkN_eq_rename, ← axMap_rename]
      have hsub : (auxParams P b syn bev a q).subst psPub =
          (auxParams P b syn bev a q).rename (Fin.castLE (by have hnp : ι.nparams = bev.fe.np := rfl; omega)) := by
        rw [← Expr.subst_vars]; rfl
      rw [hsub, Expr.rename_rename, Expr.rename_rename]
      have hax : axMap stepSig (primTerm P b syn bev) (e.d q) = auxParams P b syn bev a q := rfl
      rw [hax]; rfl
    | right f =>
      rw [Fin.append_right, Fin.append_right]
      simp only [Expr.map.var, Expr.instL.var, Expr.subst_var]
      have hfCast : (⟨e.J.nparams + ((d₀.ctorPerm (.inl e.sort) c).toLean (Fin.castAdd (e.J.ctors e.sort c).nrecFields f)).val,
          by have hlt : ((d₀.ctorPerm (.inl e.sort) c).toLean (Fin.castAdd (e.J.ctors e.sort c).nrecFields f)).val < e.J.allCtorArity (.inl e.sort) c := ((d₀.ctorPerm (.inl e.sort) c).toLean _).isLt; omega⟩ :
          Fin (e.J.nparams + e.J.allCtorArity (.inl e.sort) c)) =
          Fin.natAdd e.J.nparams ((d₀.ctorPerm (.inl e.sort) c).toLean (Fin.castAdd (e.J.ctors e.sort c).nrecFields f)) :=
        Fin.ext rfl
      rw [hfCast, Subst.liftN_var]
      rfl
  · apply congrArg (Expr.rename _)
    have hsubEq : (Fin.append (α := Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity))
          (fun (q : Fin e.J.nparams) => (auxParams P b syn bev a q).subst psPub)
          (fun (f : Fin (e.J.ctors e.sort c).nfields) => fdsPub f) :
          Subst (P.ζ.snoc (.inductive ι)) syn.universes.length
            (((E₁.get .here).block.auxSorts a).containerSig.nparams +
              (((E₁.get .here).block.auxSorts a).containerSig.ctors
                ((E₁.get .here).block.auxSorts a).sort
                (c.cast ((E₁.get .here).block.auxSorts a).nctors_eq.symm)).nfields)
            (ι.nparams + arity)) =
        Fin.append ((E₁.get .here).block.auxParams .here a Level.param psPub)
          (fun f => fdsPub (f.cast (((E₁.get .here).block.auxSorts a).ctorArity_eq c).1)) := by
      funext v; cases v using Fin.addCases with
      | left q =>
        exact (Fin.append_left _ _ q).trans ((hAuxParams _ psPub q).symm.trans (Fin.append_left _ _ q).symm)
      | right f =>
        exact (Fin.append_right _ _ f).trans (Fin.append_right _ _ f).symm
    exact congrArg₂ Expr.subst hsubEq hAuxTargetInst.symm

/-- In the auxiliary case, the entry constructor's mapped return type is the block's `sortType` at the
renamed public target indices. -/
private theorem blockOf_stage_auxRet_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin (blockSig P b syn bev).nnested)
    (c : Fin ((blockSig P b syn bev).allNctors (.inr a))) :
    let E₁ := P.E.snoc (.inductive (blockOf P b syn bev))
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let ev := bev.ctor (fromSortIdx b.types.length syn.registry.length (.inr a))
      (toExpCtorIdx P b syn bev (.inr a) c)
    let arity := ι.allCtorArity (.inr a) c
    let hnf : arity = ev.nf := blockSig_allCtorArity_eq_nf P b syn bev (.inr a) c
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields (.inr a) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let e := bev.entry a
    let d₀ := bev.entryDecor a
    let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
    primMap P b syn bev
          ((((ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
            ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).ret.map prePub){e.us}.subst
            (Subst.liftN e.d (e.J.allCtorArity (.inl e.sort) c))).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf))) =
        (E₁.get .here).block.sortType .here (.inr a) Level.param
          (fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [blockSig] at hq; omega⟩)
          (fun i => (E₁.allTargetIndex .here Level.param psPub (.inr a) c fdsPub i).rename
            (Fin.cast (congrArg (bev.fe.np + ·) hnf))) := by
  intro E₁ dec ι ev arity hnf psPub fdsPub e d₀ prePub
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive ι) := .step .refl
  have hstepRen := (axMap_rename stepSig (primTerm P b syn bev) (Fin.cast (congrArg (bev.fe.np + ·) hnf))
    (((ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
      ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).ret.map prePub){e.us}.subst
      (Subst.liftN e.d (e.J.allCtorArity (.inl e.sort) c)))).symm
  have hstepSub := (axMap_subst stepSig (primTerm P b syn bev)
    (Subst.liftN e.d (e.J.allCtorArity (.inl e.sort) c))
    (((ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
      ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).ret.map prePub){e.us})).symm
  have hstepInst := (axMap_instL stepSig (primTerm P b syn bev) (primAxInst P b syn bev).term_instL e.us
    ((ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
      ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).ret.map prePub)).symm
  have hstepPre := axMap_of_prefix stepSig (primTerm P b syn bev)
    (ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
      ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).ret
  have hstepAll : primMap P b syn bev
        ((((ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
          ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).ret.map prePub){e.us}.subst
          (Subst.liftN e.d (e.J.allCtorArity (.inl e.sort) c))).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf))) =
      ((((ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
        ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).ret.map stepSig){e.us}).subst
        (fun v => axMap stepSig (primTerm P b syn bev) (Subst.liftN e.d (e.J.allCtorArity (.inl e.sort) c) v))).rename
        (Fin.cast (congrArg (bev.fe.np + ·) hnf)) :=
    hstepRen.trans (congrArg (Expr.rename _)
      (hstepSub.trans (congrArg (Expr.subst _)
        (hstepInst.trans (congrArg (InstLevel.inst _) hstepPre)))))
  rw [hstepAll]
  have hAuxLevels : (E₁.get .here).block.auxLevels a Level.param = e.us :=
    funext fun q => Level.ext fun ν => by simp [Inductive.auxLevels]; rfl
  have hAuxParams : ∀ (n₀ : Nat) (ps₀ : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length n₀)
      (q : Fin e.J.nparams),
      (E₁.get .here).block.auxParams .here a Level.param ps₀ q =
        (auxParams P b syn bev a q).subst ps₀ := by
    intro n₀ ps₀ q
    have hInstS : Expr.instSelf .here
        (Expr.mapHead (stepSig.toHeadRen.liftSelf (.inductive ι)) (auxParams P b syn bev a q)) =
        auxParams P b syn bev a q := by
      have h := Expr.instSelf_prefix_liftSelf (sig₀ := .inductive ι)
        (Sigs.Prefix.refl (ζ := P.ζ.snoc (.inductive ι))) (auxParams P b syn bev a q)
      have hid : Expr.map Sigs.Prefix.refl (auxParams P b syn bev a q) = auxParams P b syn bev a q :=
        (Expr.functor _ _).map_id_apply (P.ζ.snoc (.inductive ι)) _
      exact h.trans hid
    change Expr.subst ps₀ ((Expr.instSelf .here
      (Expr.mapHead (stepSig.toHeadRen.liftSelf (.inductive ι)) (auxParams P b syn bev a q))){Level.param}) = _
    rw [hInstS, Expr.instL_param]
  simp only [ctorHeadSpec, Inductive.sortType, Expr.map.ind, Expr.map.var, InstLevel.inst, Expr.instL.ind,
    Expr.instL.var, Expr.subst_ind, Expr.subst_var, Expr.rename.ind, Env.allTargetIndex, Ctor.targetIndex]
  refine ind_congr_rr _ _ ?_ ?_ ?_
  · funext q; rw [hAuxLevels]; rfl
  · funext q
    rw [hAuxParams]
    have hqCast : (⟨q.val, by have := q.isLt; omega⟩ : Fin (e.J.nparams + e.J.allCtorArity (.inl e.sort) c)) =
        Fin.castAdd (e.J.allCtorArity (.inl e.sort) c) q := Fin.ext rfl
    rw [hqCast, Subst.liftN_castAdd, Expr.wkN_eq_rename, ← axMap_rename]
    have hsub : (auxParams P b syn bev a q).subst
          (fun (p : Fin bev.fe.np) => (.var ⟨p.val, by have := p.isLt; omega⟩ : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (bev.fe.np + ev.nf))) =
        (auxParams P b syn bev a q).rename (Fin.castLE (by omega)) := by
      rw [← Expr.subst_vars]; rfl
    rw [hsub, Expr.rename_rename]
    have hax : axMap stepSig (primTerm P b syn bev) (e.d q) = auxParams P b syn bev a q := rfl
    rw [hax]; rfl
  · funext i; exact blockOf_stage_auxRet_index P b syn bev a c i

/-- Unified target-index equivalence: in `pubCtx = (E₁.get .here).block.params ++ dec.srcFields sSort c`,
`extMap (ev.is i)` is definitionally equal to `E₁.allTargetIndex .here Level.param ps sSort c fds i`. -/
theorem blockOf_stage_targetIndex_defeq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (sSort : (blockSig P b syn bev).SortIdx)
    (c : Fin ((blockSig P b syn bev).allNctors sSort)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let ev := bev.ctor (fromSortIdx b.types.length syn.registry.length sSort)
      (toExpCtorIdx P b syn bev sSort c)
    let arity := ι.allCtorArity sSort c
    let hnf : arity = ev.nf := blockSig_allCtorArity_eq_nf P b syn bev sSort c
    let pubCtx : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 (ι.nparams + arity) :=
      (E₁.get .here).block.params ++ dec.srcFields sSort c
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields sSort c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm sSort c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    ∀ i : Fin (ι.allNindices sSort),
      ∃ T : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity),
        E₁[pubCtx] ⊢
          (extMap P b syn bev (ev.is (i.cast (by
            have h := blockSig_allNindices_toSortIdx P b syn bev (fromSortIdx b.types.length syn.registry.length sSort)
            rw [toSortIdx_fromSortIdx] at h; exact h)))).rename
              (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm)) ≡
          E₁.allTargetIndex .here Level.param psPub sSort c fdsPub i : T := by
  intro I E₁ dec ι ev arity hnf pubCtx psPub fdsPub
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay sSort c
  have hPubWF : E₁[pubCtx] ⊢ ok := hrfe.1
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive ι) := .step .refl
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  let j := fromSortIdx b.types.length syn.registry.length sSort
  have hjSort : toSortIdx b.types.length syn.registry.length j = sSort :=
    toSortIdx_fromSortIdx b.types.length syn.registry.length sSort
  have hnidx : ι.allNindices sSort = bev.fe.nidx j := by
    have h := blockSig_allNindices_toSortIdx P b syn bev j
    rw [hjSort] at h; exact h
  have hStageCtx : CtxEquiv E₁ (I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ)
      (pubCtx.castEnd (congrArg (bev.fe.np + ·) hnf)) := by
    simpa only [pubCtx, hParamsEq, tele_castEnd_append] using
      blockOf_stage_fields_ctxEquiv P b syn bev hlay sSort c
  -- Step 1: `extMap evRet` reduces to `sortType .here sSort Level.param psEv (extMap ev.is)`:
  let stageCtx := I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
  let evRet : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + ev.nf) :=
    (Leap.SessionTheory.famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) j).apps
      (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)
  have hEvRetSort : E₁[stageCtx] ⊢
      extMap P b syn bev evRet ≡
      (E₁.get .here).block.sortType .here sSort Level.param
        (fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [blockSig] at hq; omega⟩)
        (fun i => extMap P b syn bev (ev.is (i.cast hnidx))) : .sort I.level := by
    have hΓfull_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ] ⊢ ok := by
      have h1 := bev.fe.exp_to_tele_ctxWF (ev.ctxWF_prefix ev.nf le_rfl)
      rwa [teleTake_full] at h1
    have ⟨_, hBody⟩ := pi_body_sort (Γ := .nil) (bev.fe.exp_to_tele ev.ty_conv.right)
    rw [Tele.nil_append] at hBody
    have ⟨hArgs_tele, _⟩ := famAx_apps_inv P.wf bev.fe hΓfull_wf j
      (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is hBody
    have hSubExt : SubstWFR E₁ .noRec ((bev.fe.params ++ bev.fe.indices j).map stepSig) stageCtx
        (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr _ _ (bev.fe.np + ev.nf)))
          (fun i : Fin (bev.fe.nidx j) => extMap P b syn bev (ev.is i))) := by
      intro v
      have hv := axInst_sound (extAxInst P b syn bev hlay) (hArgs_tele v)
      have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive I) .refl).sigs = stepSig :=
        sigsPrefix_eq _ _
      simp only [extAxInst, hpre] at hv
      have hctxEq : axMapCtx stepSig (extTerm P b syn bev) (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ ev.Φ) = stageCtx := by
        rw [axMapCtx_append]
        congr 1
        simp only [FormerEv.paramsUp, I, blockOf]
        exact axMapCtx_of_prefix stepSig (extTerm P b syn bev) bev.fe.params
      rw [hctxEq] at hv
      have hvalEq : axMap stepSig (extTerm P b syn bev)
            (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is v) =
          Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr _ _ (bev.fe.np + ev.nf)))
            (fun i : Fin (bev.fe.nidx j) => extMap P b syn bev (ev.is i)) v := by
        cases v using Fin.addCases with
        | left q => rw [Fin.append_left, Fin.append_left]; rfl
        | right i => rw [Fin.append_right, Fin.append_right]; rfl
      have htyEq : axMap stepSig (extTerm P b syn bev)
            ((((bev.fe.params ++ bev.fe.indices j).map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get v).subst
              (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)) =
          (((bev.fe.params ++ bev.fe.indices j).map stepSig).get v).subst
            (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr _ _ (bev.fe.np + ev.nf)))
              (fun i : Fin (bev.fe.nidx j) => extMap P b syn bev (ev.is i))) := by
        rw [← axMap_subst]
        congr 1
        · funext w
          cases w using Fin.addCases with
          | left q => rw [Fin.append_left, Fin.append_left]; rfl
          | right i => rw [Fin.append_right, Fin.append_right]; rfl
        · rw [Ctx.get_map, axMap_of_prefix]
          exact (Ctx.get_map stepSig v _).symm
      rw [hvalEq, htyEq] at hv
      exact hv
    have hbeta := extTerm_apps_defeqNoRec P b syn bev hlay j
      (fun q => .var ⟨q.val, by omega⟩)
      (fun i => extMap P b syn bev (ev.is (i.cast (blockSig_allNindices_toSortIdx P b syn bev j))))
      (by
        convert hSubExt using 1
        funext w; cases w using Fin.addCases with
        | left _ => rw [Fin.append_left, Fin.append_left]
        | right i => rw [Fin.append_right, Fin.append_right]; congr 2)
    have hL : extMap P b syn bev evRet =
        ((extTerm P b syn bev j Level.param).wkClosed (n := bev.fe.np + ev.nf)).apps
          (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr _ _ (bev.fe.np + ev.nf)))
            (fun i => extMap P b syn bev (ev.is i))) := by
      simp only [evRet, extMap, Leap.SessionTheory.famAxConst, axMap_apps, axMap_const_fam]
      congr 1
      funext w
      cases w using Fin.addCases with
      | left q => rw [Fin.append_left, Fin.append_left]; rfl
      | right i => rw [Fin.append_right, Fin.append_right]
    have hbeta' := hbeta.mono (K₂ := .all) (fun _ _ _ => trivial)
    have hR : (E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length j) Level.param
          (fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [blockSig] at hq; omega⟩)
          (fun i => extMap P b syn bev (ev.is (i.cast (blockSig_allNindices_toSortIdx P b syn bev j)))) =
        (E₁.get .here).block.sortType .here sSort Level.param
          (fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [blockSig] at hq; omega⟩)
          (fun i => extMap P b syn bev (ev.is (i.cast hnidx))) :=
      sortType_congr_sort _ .here hjSort _ _ _ _ fun i => by congr 2
    have hL' : ((extTerm P b syn bev j Level.param).wkClosed (n := bev.fe.np + ev.nf)).apps
          (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr _ _ (bev.fe.np + ev.nf)))
            (fun i => extMap P b syn bev (ev.is ((i.cast (blockSig_allNindices_toSortIdx P b syn bev j).symm).cast
              (blockSig_allNindices_toSortIdx P b syn bev j))))) =
        extMap P b syn bev evRet := by
      rw [hL]; congr 1
    rw [hL', hR] at hbeta'
    exact hbeta'
  -- Step 2: `extMap evRet ≡ sortType ... allTargetIndex` in `stageCtx` (splitting primary vs auxiliary):
  have hStageRetEq : E₁[stageCtx] ⊢
      (E₁.get .here).block.sortType .here sSort Level.param
        (fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [blockSig] at hq; omega⟩)
        (fun i => extMap P b syn bev (ev.is (i.cast hnidx))) ≡
      (E₁.get .here).block.sortType .here sSort Level.param
        (fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [blockSig] at hq; omega⟩)
        (fun i => (E₁.allTargetIndex .here Level.param psPub sSort c fdsPub i).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hnf))) typ := by
    cases sSort with
    | inl s =>
      -- Use `blockOf_pubCtor_typeEq` + `prim_restore_ctxEquiv.2`!
      have hretPub := (prim_restore_ctxEquiv P b syn bev hlay s c).2
      have hret1 := (primMap_typeEq P b syn bev hretPub).mono (K₂ := .all) (fun _ _ _ => trivial)
      have hctx1 : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev ev.Φ) = stageCtx := by
        rw [primMapCtx, axMapCtx_append, ← primMapCtx, ← primMapCtx, primMapCtx_restoreMapCtx_eq_extMapCtx]
        congr 1
        simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
        exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
      have hL1 : primMap P b syn bev (restoreMap P b syn bev evRet) = extMap P b syn bev evRet :=
        primMap_restoreMap_eq_extMap P b syn bev evRet
      change E₁[primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev ev.Φ)] ⊢
        primMap P b syn bev (restoreMap P b syn bev evRet) ≡ _ typ at hret1
      rw [hctx1, hL1] at hret1
      -- On the RHS, `(bev.pubCtor s c).ty` is `(cparams ++ W).pi (famAxConst s ps pubEv.isW)`
      -- and `blockOf_pubCtor_typeEq` relates `ctorHeadSpec.type` to `primMap (bev.pubCtor s c).ty`!
      have hPubTyEq := blockOf_pubCtor_typeEq P b syn bev hlay s c
      dsimp only at hPubTyEq
      have hCtorSpecTy : (ctorHeadSpec E₁ .here s c Level.param (dec.ctorPerm (.inl s) c)
            (dec.srcFields (.inl s) c)).type =
          pubCtx.pi ((E₁.get .here).block.sortType .here (.inl s) Level.param psPub
            (fun i => E₁.allTargetIndex .here Level.param psPub (.inl s) c fdsPub i)) := by
        simp only [ctorHeadSpec, HeadSpec.type, pubCtx, Ctx.instL_param, Inductive.sortType,
          Env.allTargetIndex, Ctor.targetIndex, psPub, fdsPub]
        congr 1
      -- Also `primMap (bev.pubCtor s c).ty` is `(primMapCtx cparams ++ primMapCtx W).pi (primMap pubRet)`!
      let pubEv := bev.pubCtor s c
      have hPubEvTy : primMap P b syn bev pubEv.ty =
          (primMapCtx P b syn bev pubEv.cparams ++ primMapCtx P b syn bev pubEv.W).pi
            (primMap P b syn bev ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length b.types.length s).apps
              (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))) := by
        rw [pubEv.ty_shape, primMap, axMap_pi, axMapCtx_append]; rfl
      rw [hCtorSpecTy, hPubEvTy] at hPubTyEq
      have hArityPub : arity = pubEv.nf := by
        have h1 := bev.nf_eq s c; exact hnf.trans h1.symm
      have hPubTyEq' : E₁[.nil] ⊢
          Ctx.pi
            (((E₁.get .here).block.sortType .here (.inl s) Level.param psPub
              (fun i => E₁.allTargetIndex .here Level.param psPub (.inl s) c fdsPub i)).rename
                (Fin.cast (congrArg (bev.fe.np + ·) hArityPub)))
            (pubCtx.castEnd (congrArg (bev.fe.np + ·) hArityPub)) ≡
          (primMapCtx P b syn bev pubEv.cparams ++ primMapCtx P b syn bev pubEv.W).pi
            (primMap P b syn bev ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length b.types.length s).apps
              (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))) typ := by
        have hcastPi : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
            (Δ : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 m₁)
            (R : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length m₁),
            Ctx.pi (R.rename (Fin.cast hm)) (Δ.castEnd hm) = Δ.pi R := by
          intro m₁ m₂ hm Δ R; subst hm
          have hid : (Fin.cast (rfl : m₁ = m₁)) = Ren.id := rfl
          rw [hid, Expr.rename_id]; rfl
        rwa [hcastPi]
      have ⟨hCtxPub, _, hRetPubInv⟩ := ctx_pi_typeEq_inv_nil hE₁ hPubTyEq'
      -- Now transport `hRetPubInv.symm` along `hCtxPub` and `hStageCtx` to `stageCtx`!
      have hRetInPub : E₁[pubCtx.castEnd (congrArg (bev.fe.np + ·) hArityPub)] ⊢
          primMap P b syn bev ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length b.types.length s).apps
            (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW)) ≡
          ((E₁.get .here).block.sortType .here (.inl s) Level.param psPub
            (fun i => E₁.allTargetIndex .here Level.param psPub (.inl s) c fdsPub i)).rename
              (Fin.cast (congrArg (bev.fe.np + ·) hArityPub)) typ :=
        hRetPubInv.symm
      -- Rename from `bev.fe.np + pubEv.nf` to `bev.fe.np + ev.nf` via `bev.nf_eq s c`:
      have hnfPub : pubEv.nf = ev.nf := bev.nf_eq s c
      have hRetRen : E₁[pubCtx.castEnd (congrArg (bev.fe.np + ·) hnf)] ⊢
          (primMap P b syn bev ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length b.types.length s).apps
            (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
              (Fin.cast (congrArg (bev.fe.np + ·) hnfPub)) ≡
          ((E₁.get .here).block.sortType .here (.inl s) Level.param psPub
            (fun i => E₁.allTargetIndex .here Level.param psPub (.inl s) c fdsPub i)).rename
              (Fin.cast (congrArg (bev.fe.np + ·) hnf)) typ := by
        have h1 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Γ : Ctx _ syn.universes.length 0 m₁)
            (A B : Expr _ syn.universes.length m₁),
            (E₁[Γ] ⊢ A ≡ B typ) →
            (E₁[Γ.castEnd hm] ⊢ A.rename (Fin.cast hm) ≡ B.rename (Fin.cast hm) typ) := by
          intro m₁ m₂ hm Γ A B h; subst hm
          change E₁[Γ] ⊢ A.rename Ren.id ≡ B.rename Ren.id typ
          rwa [Expr.rename_id, Expr.rename_id]
        have h2 := h1 (congrArg (bev.fe.np + ·) hnfPub) _ _ _ hRetInPub
        rw [Tele.castEnd_castEnd, Expr.rename_rename] at h2
        have hcc : Ren.comp (Fin.cast (congrArg (bev.fe.np + ·) hnfPub))
            (Fin.cast (congrArg (bev.fe.np + ·) hArityPub)) =
            Fin.cast (congrArg (bev.fe.np + ·) hnf) := funext fun _ => Fin.ext rfl
        rwa [hcc] at h2
      have hRetStage := typeEq_map_ctx (ctxEquiv_transport_all hStageCtx).2.1 hRetRen
      have hRenAx : (primMap P b syn bev ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length b.types.length s).apps
            (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW))).rename
              (Fin.cast (congrArg (bev.fe.np + ·) hnfPub)) =
          primMap P b syn bev (((Leap.SessionTheory.famAxConst P.ζ syn.universes.length b.types.length s).apps
            (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW)).rename
              (Fin.cast (congrArg (bev.fe.np + ·) hnfPub))) := by
        simp [primMap, axMap_rename]
      rw [hRenAx] at hRetStage
      have hSortRen : ((E₁.get .here).block.sortType .here (.inl s) Level.param psPub
            (fun i => E₁.allTargetIndex .here Level.param psPub (.inl s) c fdsPub i)).rename
              (Fin.cast (congrArg (bev.fe.np + ·) hnf)) =
          (E₁.get .here).block.sortType .here (.inl s) Level.param
            (fun q => .var ⟨q.val, by have := q.isLt; have hnp_bs : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
            (fun i => (E₁.allTargetIndex .here Level.param psPub (.inl s) c fdsPub i).rename
              (Fin.cast (congrArg (bev.fe.np + ·) hnf))) := by
        rw [sortType_rename_rr]; rfl
      rw [hSortRen] at hRetStage
      exact (TypeEq.ofDefEq hEvRetSort.symm).trans hret1 |>.trans hRetStage
    | inr a =>
      have hretAux := (aux_restore_ctxEquiv P b syn bev hlay a c).2
      have hret1 := (primMap_typeEq P b syn bev hretAux).mono (K₂ := .all) (fun _ _ _ => trivial)
      have hctx1 : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev ev.Φ) = stageCtx := by
        rw [primMapCtx, axMapCtx_append, ← primMapCtx, ← primMapCtx, primMapCtx_restoreMapCtx_eq_extMapCtx]
        congr 1
        simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
        exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
      have hL1 : primMap P b syn bev (restoreMap P b syn bev evRet) = extMap P b syn bev evRet :=
        primMap_restoreMap_eq_extMap P b syn bev evRet
      change E₁[primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev ev.Φ)] ⊢
        primMap P b syn bev (restoreMap P b syn bev evRet) ≡ _ typ at hret1
      rw [hctx1, hL1] at hret1
      -- Show `primMap specRet` equals `sortType .here (.inr a) Level.param psEv (allTargetIndex.rename)`!
      let e := bev.entry a
      let d₀ := bev.entryDecor a
      let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
      have hR1 : primMap P b syn bev
            ((((ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
              ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).ret.map prePub){e.us}.subst
              (Subst.liftN e.d (e.J.allCtorArity (.inl e.sort) c))).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf))) =
          (E₁.get .here).block.sortType .here (.inr a) Level.param
            (fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [blockSig] at hq; omega⟩)
            (fun i => (E₁.allTargetIndex .here Level.param psPub (.inr a) c fdsPub i).rename
              (Fin.cast (congrArg (bev.fe.np + ·) hnf))) :=
        blockOf_stage_auxRet_eq P b syn bev a c
      have hret1' : E₁[stageCtx] ⊢ extMap P b syn bev evRet ≡
          primMap P b syn bev
            ((((ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
              ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).ret.map prePub){e.us}.subst
              (Subst.liftN e.d (e.J.allCtorArity (.inl e.sort) c))).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf))) typ :=
        hret1
      rw [hR1] at hret1'
      exact (TypeEq.ofDefEq hEvRetSort.symm).trans hret1'
  -- Step 3: Transport from `stageCtx` to `pubCtx` and apply `sortType_typeEq_indices_inv`!
  have hPubRetEq : E₁[pubCtx] ⊢
      (E₁.get .here).block.sortType .here sSort Level.param psPub
        (fun i => (extMap P b syn bev (ev.is (i.cast hnidx))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm))) ≡
      (E₁.get .here).block.sortType .here sSort Level.param psPub
        (fun i => E₁.allTargetIndex .here Level.param psPub sSort c fdsPub i) typ := by
    have h1 := typeEq_map_ctx (ctxEquiv_transport_all hStageCtx).1 hStageRetEq
    have h2 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
        (Γ : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 m₁)
        (A B : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length m₂),
        (E₁[Γ.castEnd hm] ⊢ A ≡ B typ) →
        (E₁[Γ] ⊢ A.rename (Fin.cast hm.symm) ≡ B.rename (Fin.cast hm.symm) typ) := by
      intro m₁ m₂ hm Γ A B h; subst hm
      change E₁[Γ] ⊢ A.rename Ren.id ≡ B.rename Ren.id typ
      rwa [Expr.rename_id, Expr.rename_id]
    have h3 := h2 (congrArg (bev.fe.np + ·) hnf) pubCtx _ _ h1
    have hSortRen : ∀ (is : Fin (ι.allNindices sSort) → Expr _ syn.universes.length (bev.fe.np + ev.nf)),
        ((E₁.get .here).block.sortType .here sSort Level.param
          (fun q => .var ⟨q.val, by have hq := q.isLt; dsimp [blockSig] at hq; omega⟩) is).rename
            (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm)) =
        (E₁.get .here).block.sortType .here sSort Level.param psPub
          (fun i => (is i).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm))) := by
      intro is; rw [sortType_rename_rr]; rfl
    rw [hSortRen, hSortRen] at h3
    have hcc : ∀ i,
        ((E₁.allTargetIndex .here Level.param psPub sSort c fdsPub i).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hnf))).rename
            (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm)) =
        E₁.allTargetIndex .here Level.param psPub sSort c fdsPub i := fun i => by
      rw [Expr.rename_rename]
      have hid : Ren.comp (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm)) (Fin.cast (congrArg (bev.fe.np + ·) hnf)) = Ren.id :=
        funext fun _ => Fin.ext rfl
      rw [hid, Expr.rename_id]
    have h3' : E₁[pubCtx] ⊢
        (E₁.get .here).block.sortType .here sSort Level.param psPub
          (fun i => (extMap P b syn bev (ev.is (i.cast hnidx))).rename
            (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm))) ≡
        (E₁.get .here).block.sortType .here sSort Level.param psPub
          (fun i => E₁.allTargetIndex .here Level.param psPub sSort c fdsPub i) typ := by
      convert h3 using 2
      funext i; exact (hcc i).symm
    exact h3'
  exact sortType_typeEq_indices_inv hE₁ hPubWF hPubRetEq

private theorem ctx_substN_vars_rr {ζ : Sigs} {ℓ a b k : Nat} (ρ : Ren a b) (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN (fun v => (.var (ρ v) : Expr ζ ℓ b)) k Δ = Ctx.renameN ρ Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc m Δ' A ih =>
    change (Ctx.substN (fun v => .var (ρ v)) m Δ').snoc
        (A.subst (Subst.liftN (fun v => (.var (ρ v) : Expr ζ ℓ b)) m)) =
      (Ctx.renameN ρ Δ').snoc (A.rename (ρ.liftN m))
    rw [ih, Subst.liftN_vars, Expr.subst_vars]

private theorem ctx_substN_renameN_rr {ζ : Sigs} {ℓ a b c k : Nat} (ρ : Ren a b) (σ : Subst ζ ℓ b c)
    (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN σ k (Ctx.renameN ρ Δ) = Ctx.substN (Subst.precomp σ ρ) k Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc m Δ' A ih =>
    change (Ctx.substN σ m (Ctx.renameN ρ Δ')).snoc ((A.rename (ρ.liftN m)).subst (σ.liftN m)) =
      (Ctx.substN (Subst.precomp σ ρ) m Δ').snoc (A.subst ((Subst.precomp σ ρ).liftN m))
    rw [ih, Expr.rename_subst]
    congr 2
    funext v; cases v using Fin.addCases with
    | left q =>
      change σ.liftN m (ρ.liftN m (q.castAdd m)) = _
      rw [ren_liftN_castAdd_apply, Subst.liftN_castAdd, Subst.liftN_castAdd]; rfl
    | right r =>
      change σ.liftN m (ρ.liftN m (Fin.natAdd a r)) = _
      rw [ren_liftN_natAdd_rr, Subst.liftN_var, Subst.liftN_var]

private theorem extMapCtx_paramsUp_teleTake_rr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {n : Nat}
    (Φ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length bev.fe.np (bev.fe.np + n))
    (m : Nat) (hm : m ≤ n) :
    extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake Φ m hm) =
      (blockOf P b syn bev).params.map (.step .refl : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev))) ++
        teleTake (extMapCtx P b syn bev Φ) m hm := by
  rw [extMapCtx, axMapCtx_append, ← extMapCtx, axMapCtx_teleTake]
  congr 1; simp only [FormerEv.paramsUp, blockOf]
  exact axMapCtx_of_prefix (.step .refl) (extTerm P b syn bev) bev.fe.params

/-- The auxiliary constructor's written-prefix renaming, composed with the public field tuple,
is the prefix inclusion `wkG`. -/
private theorem auxToPosRen_precomp_rr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (a : Fin syn.registry.length)
    (c : Fin ((blockSig P b syn bev).allNctors (.inr a)))
    (g : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf) :
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let arity := ι.allCtorArity (.inr a) c
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields (.inr a) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let recFdsPub : Fin (ι.allCtorNrecFields (.inr a) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun r => .var ⟨ι.nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let wkG : Ren (bev.fe.np + g.val) (ι.nparams + arity) :=
      fun v => ⟨v.val, by
        have := v.isLt; have := g.isLt
        have h1 : ι.nparams = bev.fe.np := rfl
        have h2 : arity = (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf :=
          (bev.dims_aux_nf a c).symm
        omega⟩
    Subst.precomp (Fin.append (Fin.append psPub fdsPub) recFdsPub)
      (auxToPosRen (a := bev.fe.np)
        (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (hkn := (Nat.add_assoc _ _ _).symm) ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c)) =
      fun v => .var (wkG v) := by
  intro dec ι arity psPub fdsPub recFdsPub wkG
  let e := bev.entry a
  let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
  have hnp_eq : ι.nparams = bev.fe.np := rfl
  have hnp_bs : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hnf_aux : ι.allCtorNfields (.inr a) c = e.J.allCtorNfields (.inl e.sort) c := rfl
  have hnr_aux : ι.allCtorNrecFields (.inr a) c = e.J.allCtorNrecFields (.inl e.sort) c := rfl
  have har_aux : e.J.allCtorArity (.inl e.sort) c = e.J.allCtorNfields (.inl e.sort) c + e.J.allCtorNrecFields (.inl e.sort) c := rfl
  have hdn_aux : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf = e.J.allCtorArity (.inl e.sort) c := bev.dims_aux_nf a c
  funext v
  simp only [Subst.precomp, auxToPosRen, Perm.invRen, wkG]
  by_cases hv : v.val < bev.fe.np
  · simp only [hv, ↓reduceDIte, Fin.val_castLE]
    have h1 : Fin.cast (Nat.add_assoc _ _ _).symm ⟨v.val, by omega⟩ =
        Fin.castAdd (ι.allCtorNrecFields (.inr a) c) (Fin.castAdd (ι.allCtorNfields (.inr a) c) ⟨v.val, hv⟩) :=
      Fin.ext rfl
    rw [h1, Fin.append_left, Fin.append_left]
  · simp only [hv, ↓reduceDIte, Fin.val_castLE]
    let pubIdx : Fin (e.J.allCtorArity (.inl e.sort) c) := ⟨v.val - bev.fe.np, by
      have hvl := v.isLt; have hgl := g.isLt; omega⟩
    let posIdx := perm.toMeta pubIdx
    have hlr := perm.left_inv pubIdx
    by_cases hpos : posIdx.val < ι.allCtorNfields (.inr a) c
    · have h1 : Fin.cast (Nat.add_assoc _ _ _).symm ⟨bev.fe.np + posIdx.val, by
          have hp := posIdx.isLt; omega⟩ =
          Fin.castAdd (ι.allCtorNrecFields (.inr a) c)
            (Fin.natAdd ι.nparams ⟨posIdx.val, hpos⟩) := Fin.ext (by simp [hnp_eq])
      rw [h1, Fin.append_left, Fin.append_right]
      dsimp only [fdsPub, dec, blockDecor]
      exact congrArg Expr.var (Fin.ext (by
        have hEq : (perm.toLean ⟨posIdx.val, by have := hpos; omega⟩).val = pubIdx.val :=
          congrArg Fin.val hlr
        change ι.nparams + (perm.toLean ⟨posIdx.val, by have := hpos; omega⟩).val = v.val
        dsimp only [pubIdx] at hEq; omega))
    · have har_e : (bev.entry a).J.allCtorArity (.inl e.sort) c = e.J.allCtorArity (.inl e.sort) c := rfl
      have hrec : posIdx.val - ι.allCtorNfields (.inr a) c < ι.allCtorNrecFields (.inr a) c := by
        have := posIdx.isLt; omega
      have h1 : Fin.cast (Nat.add_assoc _ _ _).symm ⟨bev.fe.np + posIdx.val, by
          have hp := posIdx.isLt; omega⟩ =
          Fin.natAdd (ι.nparams + ι.allCtorNfields (.inr a) c)
            ⟨posIdx.val - ι.allCtorNfields (.inr a) c, hrec⟩ := Fin.ext (by simp [hnp_eq]; omega)
      rw [h1, Fin.append_right]
      dsimp only [recFdsPub, dec, blockDecor]
      exact congrArg Expr.var (Fin.ext (by
        have hEq : (perm.toLean ⟨ι.allCtorNfields (.inr a) c + (posIdx.val - ι.allCtorNfields (.inr a) c),
            by omega⟩).val = pubIdx.val := by
          have hEq0 : (⟨ι.allCtorNfields (.inr a) c + (posIdx.val - ι.allCtorNfields (.inr a) c),
            by omega⟩ : Fin (e.J.allCtorArity (.inl e.sort) c)) = posIdx :=
            Fin.ext (by simp; omega)
          rw [hEq0]; exact congrArg Fin.val hlr
        change ι.nparams + (perm.toLean ⟨ι.allCtorNfields (.inr a) c + (posIdx.val - ι.allCtorNfields (.inr a) c), by omega⟩).val = v.val
        dsimp only [pubIdx] at hEq; omega))

/-- Auxiliary recursive-field bridge: `extMapCtx (ev.recTele k)` and `extMap (ev.recIndices k i)`
match `AuxCtor.instantiatedIhTele` and `AuxCtor.instantiatedIhIndices` in public field order. -/
theorem blockOf_stage_recField_inv_aux (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length)
    (c : Fin ((blockSig P b syn bev).allNctors (.inr a)))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inr a) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let j := Fin.natAdd b.types.length a
    let ev := bev.ctor j (c.cast (bev.dims_aux_ctors a))
    let arity := ι.allCtorArity (.inr a) c
    let hnf : arity = ev.nf := (bev.dims_aux_nf a c).symm
    let g := ev.recFields[k]
    let recArity := ev.recArity k
    let pubCtx : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 (ι.nparams + arity) :=
      (E₁.get .here).block.params ++ dec.srcFields (.inr a) c
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields (.inr a) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inr a) c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let recFdsPub : Fin (ι.allCtorNrecFields (.inr a) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun r => .var ⟨ι.nparams + ((dec.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inr a) c).toLean ⟨ι.allCtorNfields (.inr a) c + r.val, by have hr := r.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hr ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let wkG : Ren (bev.fe.np + g.val) (ι.nparams + arity) :=
      fun v => ⟨v.val, by have := v.isLt; have := g.isLt; dsimp [ι, blockSig] at *; omega⟩
    let stageRecTele : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) (ι.nparams + arity + recArity) :=
      Ctx.renameN wkG (extMapCtx P b syn bev (ev.recTele k))
    let blockRecTele : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) (ι.nparams + arity + recArity) :=
      (((E₁.get .here).block.auxSorts a).ctors c).instantiatedIhTele .here Level.param
        (Fin.append (Fin.append psPub fdsPub) recFdsPub) k
    CtxEquiv E₁ (pubCtx ++ stageRecTele) (pubCtx ++ blockRecTele) ∧
    (∀ i : Fin (ι.allNindices (toSortIdx b.types.length syn.registry.length (ev.recTargetFin k))),
      ∃ T : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity + recArity),
        E₁[pubCtx ++ stageRecTele] ⊢
          (extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).rename
            (Ren.liftN wkG recArity) ≡
          (((E₁.get .here).block.auxSorts a).ctors c).instantiatedIhIndices .here Level.param
            (Fin.append (Fin.append psPub fdsPub) recFdsPub) k i : T) := by
  intro I E₁ dec ι j ev arity hnf g recArity pubCtx psPub fdsPub recFdsPub wkG stageRecTele blockRecTele
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay (.inr a) c
  have hPubWF : E₁[pubCtx] ⊢ ok := hrfe.1
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive ι) := .step .refl
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  let e := bev.entry a
  let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
  have hnp_eq : ι.nparams = bev.fe.np := rfl
  have hnp_bs : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hnf_aux : ι.allCtorNfields (.inr a) c = e.J.allCtorNfields (.inl e.sort) c := rfl
  have hnr_aux : ι.allCtorNrecFields (.inr a) c = e.J.allCtorNrecFields (.inl e.sort) c := rfl
  have har_aux : e.J.allCtorArity (.inl e.sort) c = e.J.allCtorNfields (.inl e.sort) c + e.J.allCtorNrecFields (.inl e.sort) c := rfl
  have hdn_aux : ev.nf = e.J.allCtorArity (.inl e.sort) c := bev.dims_aux_nf a c
  have hσCancel : Subst.precomp (Fin.append (Fin.append psPub fdsPub) recFdsPub)
      (auxToPosRen (a := bev.fe.np)
        (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (hkn := (Nat.add_assoc _ _ _).symm) perm) =
      fun v => .var (wkG v) :=
    auxToPosRen_precomp_rr P b syn bev a c g
  have hBlk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
  have hTeleEq : blockRecTele = stageRecTele := by
    dsimp only [blockRecTele, AuxCtor.instantiatedIhTele]
    rw [hBlk]
    dsimp only [Inductive.map, AuxSort.map, AuxCtor.map, I, blockOf]
    rw [NestedModel.ctx_instSelf_liftSelf_step, Ctx.instL_param]
    rw [ctx_substN_renameN_rr, hσCancel]
    exact ctx_substN_vars_rr wkG _
  have ⟨hΔexp, hconvExp⟩ := recExit_spec ev g (ev.recFields_get_isRec k)
  have hStageCtx : CtxEquiv E₁ (I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ)
      (pubCtx.castEnd (congrArg (bev.fe.np + ·) hnf)) := by
    dsimp only [pubCtx]; rw [hParamsEq, tele_castEnd_append]
    exact blockOf_stage_fields_ctxEquiv P b syn bev hlay (.inr a) c
  have hWkBase : E₁[pubCtx] ⊢ (fun v => .var (wkG v)) ⊣
      (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) := by
    intro u
    have hv := hPubWF.var (wkG u)
    have hEqU : E₁[pubCtx] ⊢ pubCtx.get (wkG u) ≡
        ((I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le).get u).rename wkG typ := by
      have h1 := ctxEquiv_get_eq (ctxEquiv_symm hStageCtx) ⟨u.val, by have := u.isLt; have := g.isLt; omega⟩
      have hcastGet : Ctx.get ⟨u.val, by have := u.isLt; have := g.isLt; omega⟩ (pubCtx.castEnd (congrArg (bev.fe.np + ·) hnf)) =
          (pubCtx.get (wkG u)).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf)) := by
        have hgen : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
            (Γ : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 m₁) (x : Var m₁),
            Ctx.get (x.cast hm) (Γ.castEnd hm) = (Ctx.get x Γ).rename (Fin.cast hm) := by
          intro m₁ m₂ hm Γ x; subst hm
          change Ctx.get x Γ = (Ctx.get x Γ).rename Ren.id
          exact (Expr.rename_id _).symm
        exact hgen (congrArg (bev.fe.np + ·) hnf) pubCtx (wkG u)
      have htakeGet : Ctx.get ⟨u.val, by have := u.isLt; have := g.isLt; omega⟩ (I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ) =
          (Ctx.get u (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le)).rename
            (Fin.castLE (by have := g.isLt; omega)) := by
        rw [Ctx.get_eq_entry_rename (I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ) _ u.val (by have := u.isLt; have := g.isLt; omega) rfl,
          Ctx.get_eq_entry_rename (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) _ u.val u.isLt rfl,
          Expr.rename_rename]
        congr 1
        by_cases hu : u.val < bev.fe.np
        · rw [Ctx.entry_append_left _ _ (Nat.zero_le _) hu, Ctx.entry_append_left _ _ (Nat.zero_le _) hu]
        · have huLt := u.isLt; have hgLt := g.isLt
          rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) (by omega),
            Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) (by omega)]
          exact (teleTake_entry_rr (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le (p := u.val) (by omega) (by omega)).symm
      rw [hcastGet, htakeGet] at h1
      have h2 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
          (Γ : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 m₁)
          (A B : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length m₂),
          (E₁[Γ.castEnd hm] ⊢ A ≡ B typ) →
          (E₁[Γ] ⊢ A.rename (Fin.cast hm.symm) ≡ B.rename (Fin.cast hm.symm) typ) := by
        intro m₁ m₂ hm Γ A B h; subst hm
        change E₁[Γ] ⊢ A.rename Ren.id ≡ B.rename Ren.id typ
        rwa [Expr.rename_id, Expr.rename_id]
      have h3 := h2 (congrArg (bev.fe.np + ·) hnf) pubCtx _ _ h1
      have hL : ((pubCtx.get (wkG u)).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf))).rename
          (Fin.cast (congrArg (bev.fe.np + ·) hnf).symm) = pubCtx.get (wkG u) := by
        rw [Expr.rename_rename]
        have hid : Ren.comp (Fin.cast (congrArg (bev.fe.np + ·) hnf).symm)
            (Fin.cast (congrArg (bev.fe.np + ·) hnf)) = Ren.id := funext fun _ => Fin.ext rfl
        rw [hid, Expr.rename_id]
      rw [hL, Expr.rename_rename] at h3
      exact h3
    rw [← Expr.subst_vars] at hEqU
    exact TypeEq.conv hEqU hv
  have hStageTeleWF : TeleWF E₁ (fun _ => True) pubCtx stageRecTele := by
    have h1 := teleWFR_to_all (extMap_teleWF P b syn bev hlay hΔexp)
    have hctx : extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g.val g.isLt.le) =
        I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le :=
      extMapCtx_paramsUp_teleTake_rr P b syn bev ev.Φ g.val g.isLt.le
    rw [hctx] at h1
    have hsub := teleWF_subst_rr h1 hPubWF hWkBase
    rw [ctx_substN_vars_rr] at hsub
    exact hsub
  have hBlockWF : E₁[pubCtx ++ stageRecTele] ⊢ ok := hStageTeleWF.appendCtxWF hPubWF
  rw [hTeleEq]
  refine ⟨ctxEquiv_refl hBlockWF, fun i => ?_⟩
  have hIdxEq : (((E₁.get .here).block.auxSorts a).ctors c).instantiatedIhIndices .here Level.param
        (Fin.append (Fin.append psPub fdsPub) recFdsPub) k i =
      (extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).rename
        (Ren.liftN wkG recArity) := by
    dsimp only [AuxCtor.instantiatedIhIndices]
    rw [hBlk]
    dsimp only [Inductive.map, AuxSort.map, AuxCtor.map, I, blockOf]
    rw [Expr.instSelf_liftSelf_step, Expr.instL_param, Expr.rename_subst]
    refine (congrArg (fun σ => Expr.subst σ _) ?_).trans (Expr.subst_vars _ _)
    funext v
    cases v using Fin.addCases with
    | left q =>
      change Subst.liftN _ recArity (Ren.liftN _ recArity (Fin.castAdd recArity q)) =
        .var (Ren.liftN wkG recArity (Fin.castAdd recArity q))
      rw [ren_liftN_castAdd_apply, Subst.liftN_castAdd, ren_liftN_castAdd_apply]
      exact (congrArg (Expr.wkN · recArity) (congrFun hσCancel q)).trans (Expr.wkN_eq_rename _ _)
    | right r =>
      change Subst.liftN _ recArity (Ren.liftN _ recArity (Fin.natAdd _ r)) =
        .var (Ren.liftN wkG recArity (Fin.natAdd _ r))
      rw [ren_liftN_natAdd_rr, Subst.liftN_var, ren_liftN_natAdd_rr]
  rw [hIdxEq]
  have hΓexp_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le] ⊢ ok :=
    bev.fe.exp_to_tele_ctxWF (ev.ctxWF_prefix g.val g.isLt.le)
  have hΓΔ_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k] ⊢ ok :=
    (bev.fe.exp_to_tele_teleWF hΔexp).appendCtxWF hΓexp_wf
  have ⟨_, hBody⟩ := pi_body_sort (bev.fe.exp_to_tele hconvExp.right)
  have ⟨hArgs_tele, _⟩ := famAx_apps_inv P.wf bev.fe hΓΔ_wf (ev.recTargetFin k)
    (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (ev.recIndices k) hBody
  have hIdxExp := hArgs_tele (Fin.natAdd bev.fe.np (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))
  rw [Fin.append_right] at hIdxExp
  have hIdxExt : E₁[(I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) ++
        extMapCtx P b syn bev (ev.recTele k)] ⊢
      extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev _))) :
      extMap P b syn bev ((((bev.fe.params ++ bev.fe.indices (ev.recTargetFin k)).map
        (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get
          (Fin.natAdd bev.fe.np (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
        (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ev.recIndices k))) := by
    have hv := (axInst_sound (extAxInst P b syn bev hlay) hIdxExp).mono (K₂ := .all) (fun _ _ _ => trivial)
    have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive I) .refl).sigs = stepSig :=
      sigsPrefix_eq _ _
    have hctxEq : axMapCtx stepSig (extTerm P b syn bev) (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
          teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k) =
        (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) ++
          extMapCtx P b syn bev (ev.recTele k) := by
      rw [axMapCtx_append]
      exact congrArg (· ++ extMapCtx P b syn bev (ev.recTele k))
        (extMapCtx_paramsUp_teleTake_rr P b syn bev ev.Φ g.val g.isLt.le)
    simp only [extAxInst, hpre] at hv
    rw [hctxEq] at hv
    exact hv
  have hWkSub : E₁[pubCtx ++ stageRecTele] ⊢ (fun v => .var (Ren.liftN wkG recArity v)) ⊣
      ((I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) ++
        extMapCtx P b syn bev (ev.recTele k)) := by
    have hlift := substWF_liftN_rr hWkBase (by rw [ctx_substN_vars_rr]; exact hBlockWF)
    rw [ctx_substN_vars_rr] at hlift
    rwa [Subst.liftN_vars] at hlift
  have hTyped := hIdxExt.substitution hWkSub
  rw [Expr.subst_vars] at hTyped
  exact ⟨_, hTyped⟩

private theorem ctx_pi_rename_rr {ζ : Sigs} {ℓ a b : Nat} (ρ : Ren a b) {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    ∀ R : Expr ζ ℓ (a + k), (Δ.pi R).rename ρ = (Ctx.renameN ρ Δ).pi (R.rename (Ren.liftN ρ k)) := by
  induction Δ using Tele.addInduction with
  | nil => intro R; rfl
  | snoc m Δ' A ih => intro R; exact (ih (.forallE A R)).trans rfl

private theorem ctx_renameN_renameN_rr {ζ : Sigs} {ℓ a b c k : Nat} (ρ₁ : Ren a b) (ρ₂ : Ren b c)
    (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.renameN ρ₂ (Ctx.renameN ρ₁ Δ) = Ctx.renameN (Ren.comp ρ₂ ρ₁) Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc m Δ' A ih =>
    change (Ctx.renameN ρ₂ (Ctx.renameN ρ₁ Δ')).snoc ((A.rename (ρ₁.liftN m)).rename (ρ₂.liftN m)) =
      (Ctx.renameN (Ren.comp ρ₂ ρ₁) Δ').snoc (A.rename ((Ren.comp ρ₂ ρ₁).liftN m))
    rw [ih, Expr.rename_rename, Ren.liftN_comp]

private theorem typeEq_castEnd_rr {ζ : Sigs} {E : Env ζ} {ℓ m₁ m₂ : Nat} (hm : m₁ = m₂)
    (Γ : Ctx ζ ℓ 0 m₁) (A B : Expr ζ ℓ m₂) (h : E[Γ.castEnd hm] ⊢ A ≡ B typ) :
    E[Γ] ⊢ A.rename (Fin.cast hm.symm) ≡ B.rename (Fin.cast hm.symm) typ := by
  subst hm
  change E[Γ] ⊢ A.rename Ren.id ≡ B.rename Ren.id typ
  rwa [Expr.rename_id, Expr.rename_id]

private theorem ctx_get_castEnd_rename_rr {ζ : Sigs} {ℓ m₁ m₂ : Nat} (hm : m₁ = m₂)
    (Γ : Ctx ζ ℓ 0 m₁) (x : Var m₁) :
    (Ctx.get (x.cast hm) (Γ.castEnd hm)).rename (Fin.cast hm.symm) = Ctx.get x Γ := by
  subst hm
  change (Ctx.get x Γ).rename Ren.id = Ctx.get x Γ
  exact Expr.rename_id _

private theorem ctx_entry_ofTypes_rr {ζ : Sigs} {ℓ a₀ k₀ : Nat} (types : Fin k₀ → Expr ζ ℓ a₀)
    (f : Fin k₀) {p₀ : Nat} (hp : p₀ = a₀ + f.val) (ha₀ : a₀ ≤ p₀) (hb₀ : p₀ < a₀ + k₀) :
    (Ctx.ofTypes types).entry ha₀ hb₀ = ((types f).wkN f.val).rename (Fin.cast hp.symm) := by
  subst hp
  change (Ctx.ofTypes types).entry ha₀ hb₀ = ((types f).wkN f.val).rename Ren.id
  rw [Expr.rename_id]
  exact Ctx.entry_ofTypes types f

private theorem pi_sortType_rename_rr {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    {ℓ a b k : Nat} (ρ : Ren a b) (Δ : Ctx ζ ℓ a (a + k)) (ts : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ)
    (ha : ι.nparams ≤ a) (hb : ι.nparams ≤ b)
    (hρ : ∀ q : Fin ι.nparams, (ρ ⟨q.val, by have := q.isLt; omega⟩).val = q.val)
    (is : Fin (ι.allNindices ts) → Expr ζ ℓ (a + k)) :
    (Δ.pi (I.sortType η ts ls (fun q => .var ⟨q.val, by have := q.isLt; omega⟩) is)).rename ρ =
      (Ctx.renameN ρ Δ).pi (I.sortType η ts ls (fun q => .var ⟨q.val, by have := q.isLt; omega⟩)
        (fun i => (is i).rename (Ren.liftN ρ k))) := by
  rw [ctx_pi_rename_rr, sortType_rename_rr]
  refine congrArg (fun ps => (Ctx.renameN ρ Δ).pi (I.sortType η ts ls ps _)) ?_
  funext q
  have hq : (⟨q.val, by have := q.isLt; omega⟩ : Fin (a + k)) = Fin.castAdd k ⟨q.val, by have := q.isLt; omega⟩ :=
    Fin.ext rfl
  change Expr.var (Ren.liftN ρ k ⟨q.val, _⟩) = _
  rw [hq, ren_liftN_castAdd_apply]
  exact congrArg Expr.var (Fin.ext (hρ q))

/-- The recursive field's stage entry type is a Π over the mapped recursive telescope into the block's sort type. -/
private theorem recField_inv_prim_entrySort_rr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length)
    (c : Fin ((blockSig P b syn bev).allNctors (.inl s)))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ι := blockSig P b syn bev
    let j := Fin.castAdd syn.registry.length s
    let ev := bev.ctor j (c.cast (bev.dims_prim_ctors s))
    let g := ev.recFields[k]
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive ι) := .step .refl
    let tSort := toSortIdx b.types.length syn.registry.length (ev.recTargetFin k)
    E₁[I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le] ⊢
      teleAt (extMapCtx P b syn bev ev.Φ) g ≡
      (extMapCtx P b syn bev (ev.recTele k)).pi
        ((E₁.get .here).block.sortType .here tSort Level.param
          (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
          (fun i => extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin k)))))) typ := by
  intro I E₁ ι j ev g stepSig tSort
  have ⟨hΔexp, hconvExp⟩ := recExit_spec ev g (ev.recFields_get_isRec k)
  have hEntryExp : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g.val g.isLt.le] ⊢
      teleAt ev.Φ g ≡
      (ev.recTele k).pi
        ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) (ev.recTargetFin k)).apps
          (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices k))) typ :=
    .ofDefEq ((ev.ann_conv g).symm.trans hconvExp)
  have hEntryExt : E₁[I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le] ⊢
      teleAt (extMapCtx P b syn bev ev.Φ) g ≡
      (extMapCtx P b syn bev (ev.recTele k)).pi
        (extMap P b syn bev
          ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) (ev.recTargetFin k)).apps
            (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices k)))) typ := by
    have h1 := (extMap_typeEq P b syn bev hlay hEntryExp).mono (K₂ := .all) (fun _ _ _ => trivial)
    have hctx : extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g.val g.isLt.le) =
        I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le :=
      extMapCtx_paramsUp_teleTake_rr P b syn bev ev.Φ g.val g.isLt.le
    have hL : extMap P b syn bev (teleAt ev.Φ g) = teleAt (extMapCtx P b syn bev ev.Φ) g := by
      rw [teleTake_entry ev.Φ g, teleTake_entry (extMapCtx P b syn bev ev.Φ) g]
      exact (axMapCtx_entry stepSig (extTerm P b syn bev) ev.Φ _ _).symm
    have hR : extMap P b syn bev ((ev.recTele k).pi
          ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) (ev.recTargetFin k)).apps
            (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices k)))) =
        (extMapCtx P b syn bev (ev.recTele k)).pi
          (extMap P b syn bev
            ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) (ev.recTargetFin k)).apps
              (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices k)))) :=
      axMap_pi stepSig (extTerm P b syn bev) (ev.recTele k) _
    change E₁[extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g.val g.isLt.le)] ⊢
      extMap P b syn bev (teleAt ev.Φ g) ≡ extMap P b syn bev ((ev.recTele k).pi _) typ at h1
    rw [hctx, hL, hR] at h1; exact h1
  let t' := ev.recTargetFin k
  have hΓexp_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le] ⊢ ok :=
    bev.fe.exp_to_tele_ctxWF (ev.ctxWF_prefix g.val g.isLt.le)
  have hΓΔ_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k] ⊢ ok :=
    (bev.fe.exp_to_tele_teleWF hΔexp).appendCtxWF hΓexp_wf
  have ⟨_, hBody⟩ := pi_body_sort (bev.fe.exp_to_tele hconvExp.right)
  have ⟨hArgs_tele, _⟩ := famAx_apps_inv P.wf bev.fe hΓΔ_wf t'
    (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (ev.recIndices k) hBody
  have hBodySort : E₁[(I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) ++
        extMapCtx P b syn bev (ev.recTele k)] ⊢
      extMap P b syn bev
        ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t').apps
          (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices k))) ≡
      (E₁.get .here).block.sortType .here tSort Level.param
        (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
        (fun i => extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev t')))) : .sort I.level := by
    have hSubExt : SubstWFR E₁ .noRec ((bev.fe.params ++ bev.fe.indices t').map stepSig)
        ((I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) ++
          extMapCtx P b syn bev (ev.recTele k))
        (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr _ _ _))
          (fun i : Fin (bev.fe.nidx t') => extMap P b syn bev (ev.recIndices k i))) := by
      intro v
      have hv := axInst_sound (extAxInst P b syn bev hlay) (hArgs_tele v)
      have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive I) .refl).sigs = stepSig :=
        sigsPrefix_eq _ _
      simp only [extAxInst, hpre] at hv
      have hctxEq : axMapCtx stepSig (extTerm P b syn bev) (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ ev.recTele k) =
          (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) ++
            extMapCtx P b syn bev (ev.recTele k) := by
        rw [axMapCtx_append]
        exact congrArg (· ++ extMapCtx P b syn bev (ev.recTele k))
          (extMapCtx_paramsUp_teleTake_rr P b syn bev ev.Φ g.val g.isLt.le)
      rw [hctxEq] at hv
      have hvalEq : axMap stepSig (extTerm P b syn bev)
            (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices k) v) =
          Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr _ _ _))
            (fun i : Fin (bev.fe.nidx t') => extMap P b syn bev (ev.recIndices k i)) v := by
        cases v using Fin.addCases with
        | left q => rw [Fin.append_left, Fin.append_left]; rfl
        | right i => rw [Fin.append_right, Fin.append_right]; rfl
      have htyEq : axMap stepSig (extTerm P b syn bev)
            ((((bev.fe.params ++ bev.fe.indices t').map (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get v).subst
              (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices k))) =
          (((bev.fe.params ++ bev.fe.indices t').map stepSig).get v).subst
            (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr _ _ _))
              (fun i : Fin (bev.fe.nidx t') => extMap P b syn bev (ev.recIndices k i))) := by
        rw [← axMap_subst]
        congr 1
        · funext w; cases w using Fin.addCases with
          | left q => rw [Fin.append_left, Fin.append_left]; rfl
          | right i => rw [Fin.append_right, Fin.append_right]; rfl
        · rw [Ctx.get_map, axMap_of_prefix]
          exact (Ctx.get_map stepSig v _).symm
      rw [hvalEq, htyEq] at hv; exact hv
    have hbeta := (extTerm_apps_defeqNoRec P b syn bev hlay t'
      (fun q => .var ⟨q.val, by omega⟩)
      (fun i => extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev t'))))
      (by
        convert hSubExt using 1
        funext w; cases w using Fin.addCases with
        | left _ => rw [Fin.append_left, Fin.append_left]
        | right i => rw [Fin.append_right, Fin.append_right]; congr 2)).mono (K₂ := .all) (fun _ _ _ => trivial)
    have hL : extMap P b syn bev
          ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t').apps
            (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices k))) =
        ((extTerm P b syn bev t' Level.param).wkClosed).apps
          (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr _ _ _))
            (fun i => extMap P b syn bev (ev.recIndices k i))) := by
      simp only [extMap, Leap.SessionTheory.famAxConst, axMap_apps, axMap_const_fam]
      congr 1; funext w; cases w using Fin.addCases with
      | left q => rw [Fin.append_left, Fin.append_left]; rfl
      | right i => rw [Fin.append_right, Fin.append_right]
    have hL' : ((extTerm P b syn bev t' Level.param).wkClosed).apps
          (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr _ _ _))
            (fun i => extMap P b syn bev (ev.recIndices k ((i.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm).cast
              (blockSig_allNindices_toSortIdx P b syn bev t'))))) =
        extMap P b syn bev
          ((Leap.SessionTheory.famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t').apps
            (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) (ev.recIndices k))) := by
      rw [hL]; congr 1
    simpa only [hL'] using hbeta
  have hPreCtxEq : extMapCtx P b syn bev
        (bev.fe.paramsUp (b.types.length + syn.registry.length) ++ teleTake ev.Φ g.val g.isLt.le) =
      I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le :=
    extMapCtx_paramsUp_teleTake_rr P b syn bev ev.Φ g.val g.isLt.le
  have hPreWF : E₁[(I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) ++
        extMapCtx P b syn bev (ev.recTele k)] ⊢ ok := by
    have h1 := teleWFR_to_all (extMap_teleWF P b syn bev hlay hΔexp)
    rw [hPreCtxEq] at h1
    have h2 := teleWFR_to_all (extMap_teleWF P b syn bev hlay
      (ctxWF_to_teleWF_rr (ev.ctxWF_prefix g.val g.isLt.le)))
    have h2' : E₁[I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le] ⊢ ok := by
      have h3 := h2.appendCtxWF .nil
      change E₁[Ctx.nil ++ _] ⊢ ok at h3
      rwa [Tele.nil_append, hPreCtxEq] at h3
    exact h1.appendCtxWF h2'
  exact hEntryExt.trans (ctxEquiv_pi_congr (ctxEquiv_refl hPreWF) hPreWF (.ofDefEq hBodySort))

/-- Transport of the recursive field's entry type from the stage context to the public context. -/
private theorem recField_inv_prim_pubGetStage_rr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length)
    (c : Fin ((blockSig P b syn bev).allNctors (.inl s)))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let j := Fin.castAdd syn.registry.length s
    let ev := bev.ctor j (c.cast (bev.dims_prim_ctors s))
    let arity := ι.allCtorArity (.inl s) c
    let g := ev.recFields[k]
    let recArity := ev.recArity k
    let pubCtx : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 (ι.nparams + arity) :=
      (E₁.get .here).block.params ++ dec.srcFields (.inl s) c
    let wkG : Ren (bev.fe.np + g.val) (ι.nparams + arity) :=
      fun v => ⟨v.val, by have := v.isLt; have := g.isLt; have : arity = ev.nf := ev.ordFields_add_recFields; have : ι.allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields; have : ι.nparams = bev.fe.np := rfl; omega⟩
    let stageRecTele : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) (ι.nparams + arity + recArity) :=
      Ctx.renameN wkG (extMapCtx P b syn bev (ev.recTele k))
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive ι) := .step .refl
    let tSort := toSortIdx b.types.length syn.registry.length (ev.recTargetFin k)
    E₁[I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le] ⊢
      teleAt (extMapCtx P b syn bev ev.Φ) g ≡
      (extMapCtx P b syn bev (ev.recTele k)).pi
        ((E₁.get .here).block.sortType .here tSort Level.param
          (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
          (fun i => extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin k)))))) typ →
    E₁[pubCtx] ⊢
    pubCtx.get ⟨ι.nparams + g.val, by have := g.isLt; have : arity = ev.nf := ev.ordFields_add_recFields; have : ι.allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields; have : ι.nparams = bev.fe.np := rfl; omega⟩ ≡
    stageRecTele.pi
      ((E₁.get .here).block.sortType .here tSort Level.param
        (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
        (fun i => (extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin k))))).rename
          (Ren.liftN wkG recArity))) typ := by
  intro I E₁ dec ι j ev arity g recArity pubCtx wkG stageRecTele stepSig tSort hEntrySort
  let t' := ev.recTargetFin k
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay (.inl s) c
  have hPubWF : E₁[pubCtx] ⊢ ok := hrfe.1
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive ι) := .step .refl
  have hParamsEq : (E₁.get .here).block.params = I.params.map stepSig := by
    change (I.map stepSig).params = I.params.map stepSig; rfl
  have hnf : arity = ev.nf := ev.ordFields_add_recFields
  have hStageCtx : CtxEquiv E₁ (I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ)
      (pubCtx.castEnd (congrArg (bev.fe.np + ·) hnf)) := by
    dsimp only [pubCtx]; rw [hParamsEq, tele_castEnd_append]
    exact blockOf_stage_fields_ctxEquiv P b syn bev hlay (.inl s) c
  let stageCtx := I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
  have hStageWF : E₁[stageCtx] ⊢ ok := ctxEquiv_wf_left hStageCtx (by
    have h1 : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂) (Γ : Ctx _ syn.universes.length 0 m₁),
        (E₁[Γ] ⊢ ok) → (E₁[Γ.castEnd hm] ⊢ ok) := by intro _ _ hm _ h; subst hm; exact h
    exact h1 _ pubCtx hPubWF)
  let wkG_ev : Ren (bev.fe.np + g.val) (bev.fe.np + ev.nf) :=
    fun v => ⟨v.val, by have := v.isLt; have := g.isLt; omega⟩
  let stageRecTeleEv : Ctx _ syn.universes.length (bev.fe.np + ev.nf) (bev.fe.np + ev.nf + recArity) :=
    Ctx.renameN wkG_ev (extMapCtx P b syn bev (ev.recTele k))
  have hWkEvSub : E₁[stageCtx] ⊢ (fun v => .var (wkG_ev v)) ⊣
      (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) := by
    intro v
    have hv := hStageWF.var (wkG_ev v)
    have hget1 : stageCtx.get (wkG_ev v) =
        ((I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le).get v).rename wkG_ev := by
      rw [Ctx.get_eq_entry_rename stageCtx (wkG_ev v) v.val (by have := v.isLt; have := g.isLt; omega) rfl,
        Ctx.get_eq_entry_rename (I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le) v v.val v.isLt rfl,
        Expr.rename_rename]
      congr 1
      by_cases hvp : v.val < bev.fe.np
      · rw [Ctx.entry_append_left _ _ (Nat.zero_le _) hvp, Ctx.entry_append_left _ _ (Nat.zero_le _) hvp]
      · have hvLt := v.isLt; have hgLt := g.isLt
        have hnp_eq : ι.nparams = bev.fe.np := rfl
        have hnp_bs : (blockSig P b syn bev).nparams = bev.fe.np := rfl
        rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) (by omega),
          Ctx.entry_append_right _ _ (Nat.zero_le _) (by omega) (by omega)]
        exact (teleTake_entry_rr (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le (p := v.val) (by omega) (by omega)).symm
    rw [hget1, ← Expr.subst_vars] at hv
    exact hv
  have hStageGetEq : E₁[stageCtx] ⊢
      stageCtx.get ⟨bev.fe.np + g.val, by have := g.isLt; omega⟩ ≡
      stageRecTeleEv.pi
        ((E₁.get .here).block.sortType .here tSort Level.param
          (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
          (fun i => (extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev t')))).rename
            (Ren.liftN wkG_ev recArity))) typ := by
    have h1 := hEntrySort.substitution hWkEvSub
    have hL : (teleAt (extMapCtx P b syn bev ev.Φ) g).subst (fun v => .var (wkG_ev v)) =
        stageCtx.get ⟨bev.fe.np + g.val, by have := g.isLt; omega⟩ := by
      rw [Expr.subst_vars, Ctx.get_eq_entry_rename stageCtx ⟨bev.fe.np + g.val, by have := g.isLt; omega⟩
        (bev.fe.np + g.val) (by have := g.isLt; omega) rfl,
        Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by have := g.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega),
        teleTake_entry]
      rfl
    have hR : ((extMapCtx P b syn bev (ev.recTele k)).pi
          ((E₁.get .here).block.sortType .here tSort Level.param
            (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
            (fun i => extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev t')))))).subst
            (fun v => .var (wkG_ev v)) =
        stageRecTeleEv.pi
          ((E₁.get .here).block.sortType .here tSort Level.param
            (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
            (fun i => (extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev t')))).rename
              (Ren.liftN wkG_ev recArity))) := by
      rw [Expr.subst_vars]
      exact pi_sortType_rename_rr (E₁.get .here).block .here wkG_ev (extMapCtx P b syn bev (ev.recTele k)) tSort Level.param
        (by have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega)
        (by have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega) (fun _ => rfl) _
    rwa [hL, hR] at h1
  have hStageGet' := (ctxEquiv_get_eq (ctxEquiv_symm hStageCtx) ⟨bev.fe.np + g.val, by have := g.isLt; omega⟩).trans
    (typeEq_map_ctx (ctxEquiv_transport_all hStageCtx).1 hStageGetEq)
  have h3 := typeEq_castEnd_rr (congrArg (bev.fe.np + ·) hnf) pubCtx _ _ hStageGet'
  have hL : (Ctx.get ⟨bev.fe.np + g.val, by have := g.isLt; omega⟩ (pubCtx.castEnd (congrArg (bev.fe.np + ·) hnf))).rename
        (Fin.cast (congrArg (bev.fe.np + ·) hnf).symm) =
      pubCtx.get ⟨ι.nparams + g.val, by have := g.isLt; have : arity = ev.nf := ev.ordFields_add_recFields; have : ι.allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields; have : ι.nparams = bev.fe.np := rfl; omega⟩ := by
    exact ctx_get_castEnd_rename_rr (congrArg (bev.fe.np + ·) hnf) pubCtx ⟨ι.nparams + g.val, by have := g.isLt; have : arity = ev.nf := ev.ordFields_add_recFields; have : ι.allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields; have : ι.nparams = bev.fe.np := rfl; omega⟩
  have hR : (stageRecTeleEv.pi
        ((E₁.get .here).block.sortType .here tSort Level.param
          (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
          (fun i => (extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev t')))).rename
            (Ren.liftN wkG_ev recArity)))).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf).symm) =
      stageRecTele.pi
        ((E₁.get .here).block.sortType .here tSort Level.param
          (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
          (fun i => (extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev t')))).rename
            (Ren.liftN wkG recArity))) := by
    rw [pi_sortType_rename_rr (E₁.get .here).block .here (Fin.cast (congrArg (bev.fe.np + ·) hnf).symm) stageRecTeleEv tSort Level.param
      (by have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega)
      (by have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega) (fun _ => rfl)]
    have htele : Ctx.renameN (Fin.cast (congrArg (bev.fe.np + ·) hnf).symm) stageRecTeleEv = stageRecTele := by
      dsimp only [stageRecTeleEv, stageRecTele]
      rw [ctx_renameN_renameN_rr]; rfl
    have hliftComp : Ren.comp (Ren.liftN (Fin.cast (congrArg (bev.fe.np + ·) hnf).symm) recArity)
        (Ren.liftN wkG_ev recArity) = Ren.liftN wkG recArity := by
      rw [← Ren.liftN_comp]; rfl
    rw [htele]
    refine congrArg (fun is => stageRecTele.pi ((E₁.get .here).block.sortType .here tSort Level.param _ is)) ?_
    funext i; rw [Expr.rename_rename, hliftComp]
  rwa [hL, hR] at h3
/-- The positional-to-public renaming, precomposed with the field-prefix inclusion, is the public
parameter-and-field tuple. -/
private theorem recField_inv_prim_subEq_rr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length)
    (c : Fin ((blockSig P b syn bev).allNctors (.inl s)))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) :
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let arity := ι.allCtorArity (.inl s) c
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields (.inl s) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨f.val, by have := f.isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inl s) c).toLean ⟨f.val, by have := f.isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩).isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩
    Subst.comp
      (Fin.append (α := Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + (ι.ctors s c).nfields))
      (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; have : ι.allCtorArity (.inl s) c = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; omega⟩)
      (fun f => .var ⟨ι.nparams + f.val, by have hf : f.val < (ι.ctors s c).nfields := f.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; have : ι.allCtorArity (.inl s) c = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; omega⟩))
      (Subst.precomp
      (fun v => if h : v.val < ι.nparams then .var v
        else .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by have := v.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; have : ι.allCtorArity (.inl s) c = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; omega⟩).val,
          by have hlt := ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by have := v.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; have : ι.allCtorArity (.inl s) c = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; omega⟩).isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; have : ι.allCtorArity (.inl s) c = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; omega⟩)
      (Ren.comp (Fin.castLE (m := ι.nparams + arity) (by have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; have : ι.allCtorArity (.inl s) c = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; omega))
        (Fin.castLE (m := ι.nparams + (ι.allCtorIhFieldPos (.inl s) c k).val) (by have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; have : ι.allCtorArity (.inl s) c = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; omega)))) =
    Fin.append psPub fdsPub := by
  intro dec ι arity psPub fdsPub
  funext v; cases v using Fin.addCases with
  | left q =>
    simp only [Subst.comp, Fin.append_left, Expr.subst_var, psPub]
    simp only [Subst.precomp, Ren.comp, Fin.val_castLE, q.isLt, ↓reduceDIte]
    rfl
  | right f =>
    simp only [Subst.comp, Fin.append_right, Expr.subst_var, fdsPub]
    simp only [Subst.precomp, Ren.comp, Fin.val_castLE,
      show ¬ (ι.nparams + f.val < ι.nparams) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- The recursive field's instantiated type at the public field tuple, once its parameters weaken to
variables, is the Π over the block's instantiated telescope. -/
private theorem recField_inv_prim_bridge_rr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (s : Fin b.types.length)
    (c : Fin ((blockSig P b syn bev).allNctors (.inl s)))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let j := Fin.castAdd syn.registry.length s
    let ev := bev.ctor j (c.cast (bev.dims_prim_ctors s))
    let arity := ι.allCtorArity (.inl s) c
    let recArity := ev.recArity k
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields (.inl s) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨f.val, by have := f.isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inl s) c).toLean ⟨f.val, by have := f.isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩).isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩
    let blockRecTele : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) (ι.nparams + arity + recArity) :=
      (((E₁.get .here).block.ctors s c).recursive k).instantiatedTelescope Level.param (Fin.append psPub fdsPub)
    let tSort := toSortIdx b.types.length syn.registry.length (ev.recTargetFin k)
    ∀ ps' : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity),
      (∀ q : Fin ι.nparams, (ps' q).wkN recArity = .var ⟨q.val, by have := q.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩) →
      (((E₁.get .here).block.ctors s c).recursive k).instantiatedType (E₁.get .here).block .here Level.param ps'
          (Fin.append psPub fdsPub) =
        blockRecTele.pi
          ((E₁.get .here).block.sortType .here tSort Level.param
            (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩)
            (fun i => (((E₁.get .here).block.ctors s c).recursive k).instantiatedIndices .here Level.param
              (Fin.append psPub fdsPub) i)) := by
  intro I E₁ dec ι j ev arity recArity psPub fdsPub blockRecTele tSort ps' hps
  exact congrArg (fun ps => Ctx.pi ((E₁.get .here).block.sortType .here tSort Level.param ps
      (fun i => (((E₁.get .here).block.ctors s c).recursive k).instantiatedIndices .here Level.param
        (Fin.append psPub fdsPub) i)) blockRecTele) (funext hps)

/-- The positional field telescope's entry at the recursive field `k` is its instantiated type. -/
private theorem recField_inv_prim_posFieldGet_rr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (s : Fin b.types.length)
    (c : Fin ((blockSig P b syn bev).allNctors (.inl s)))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ι := blockSig P b syn bev
    let arity := ι.allCtorArity (.inl s) c
    (posFields E₁ .here (.inl s) c).entry (p := ι.nparams + (ι.allCtorIhFieldPos (.inl s) c k).val)
      (Nat.le_add_right _ _) (by have hlt := (ι.allCtorIhFieldPos (.inl s) c k).isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ((blockSig P b syn bev).ctors s c).nfields = (ι.ctors s c).nfields := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = arity := rfl; have : arity = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorArity (.inl s) c = arity := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; omega) =
    ((((E₁.get .here).block.ctors s c).recursive k).instantiatedType (n := ι.nparams + (ι.ctors s c).nfields)
      (E₁.get .here).block .here Level.param
      (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ((blockSig P b syn bev).ctors s c).nfields = (ι.ctors s c).nfields := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = arity := rfl; have : arity = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorArity (.inl s) c = arity := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; omega⟩)
      (Fin.append (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ((blockSig P b syn bev).ctors s c).nfields = (ι.ctors s c).nfields := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = arity := rfl; have : arity = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorArity (.inl s) c = arity := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; omega⟩)
        (fun f => .var ⟨ι.nparams + f.val, by have hf : f.val < (ι.ctors s c).nfields := f.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ((blockSig P b syn bev).ctors s c).nfields = (ι.ctors s c).nfields := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = arity := rfl; have : arity = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorArity (.inl s) c = arity := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; omega⟩))).rename
        (Fin.castLE (by have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ((blockSig P b syn bev).ctors s c).nfields = (ι.ctors s c).nfields := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = arity := rfl; have : arity = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl; have : ι.allCtorArity (.inl s) c = arity := rfl; have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl; have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl; omega)) := by
  intro I E₁ ι arity
  have : ι.nparams = (blockSig P b syn bev).nparams := rfl
  have : ((blockSig P b syn bev).ctors s c).nfields = (ι.ctors s c).nfields := rfl
  have : ((blockSig P b syn bev).ctors s c).nrecFields = (ι.ctors s c).nrecFields := rfl
  have : (blockSig P b syn bev).allCtorArity (.inl s) c = arity := rfl
  have : arity = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl
  have : ι.allCtorArity (.inl s) c = arity := rfl
  have : ι.allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl
  have : (blockSig P b syn bev).allCtorNIhs (.inl s) c = (ι.ctors s c).nrecFields := rfl
  have : ι.allCtorNfields (.inl s) c = (ι.ctors s c).nfields := rfl
  have : ι.allCtorNrecFields (.inl s) c = (ι.ctors s c).nrecFields := rfl
  have : (blockSig P b syn bev).allCtorNfields (.inl s) c = (ι.ctors s c).nfields := rfl
  have : (blockSig P b syn bev).allCtorNrecFields (.inl s) c = (ι.ctors s c).nrecFields := rfl
  have : (ι.allCtorIhFieldPos (.inl s) c k).val = (ι.ctors s c).nfields + k.val := rfl
  unfold posFields Env.allFieldTele Ctor.fieldTele
  rw [ctx_entry_castEnd_rr,
    Ctx.entry_append_right _ _ (Nat.le_add_right _ _)
      (by omega) (by have hk := k.isLt; omega)]
  unfold Ctor.recursiveFieldTeleAux
  rw [ctx_entry_ofTypes_rr _ k (by omega)]
  simp only [RecField.instantiatedType, Expr.wkN_eq_rename, Expr.rename_rename]
  congr 1

/-- The positional recursive field type, read in public field order, is a Π over the block's instantiated telescope. -/
private theorem recField_inv_prim_posGet_rr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (s : Fin b.types.length)
    (c : Fin ((blockSig P b syn bev).allNctors (.inl s)))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let j := Fin.castAdd syn.registry.length s
    let ev := bev.ctor j (c.cast (bev.dims_prim_ctors s))
    let arity := ι.allCtorArity (.inl s) c
    let recArity := ev.recArity k
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields (.inl s) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨f.val, by have := f.isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inl s) c).toLean ⟨f.val, by have := f.isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩).isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩
    let blockRecTele : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) (ι.nparams + arity + recArity) :=
      (((E₁.get .here).block.ctors s c).recursive k).instantiatedTelescope Level.param (Fin.append psPub fdsPub)
    let tSort := toSortIdx b.types.length syn.registry.length (ev.recTargetFin k)
    (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
        ⟨ι.nparams + (ι.allCtorIhFieldPos (.inl s) c k).val,
          by have hlt := (ι.allCtorIhFieldPos (.inl s) c k).isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; omega⟩).subst
      (fun v => if h : v.val < ι.nparams then .var v
        else .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by have := v.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; omega⟩).val,
          by have hlt := ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by have := v.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; omega⟩).isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; omega⟩) =
      blockRecTele.pi
        ((E₁.get .here).block.sortType .here tSort Level.param
          (fun q => .var ⟨q.val, by have hq := q.isLt; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; omega⟩)
          (fun i => (((E₁.get .here).block.ctors s c).recursive k).instantiatedIndices .here Level.param
            (Fin.append psPub fdsPub) i)) := by
  intro I E₁ dec ι j ev arity recArity psPub fdsPub blockRecTele tSort
  rw [Ctx.get_eq_entry_rename ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c) _
    (ι.nparams + (ι.allCtorIhFieldPos (.inl s) c k).val)
    (by have hlt := (ι.allCtorIhFieldPos (.inl s) c k).isLt; have : arity = ι.allCtorArity (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; omega) rfl,
    Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right _ _) (by
      have hlt := (ι.allCtorIhFieldPos (.inl s) c k).isLt; have : arity = ι.allCtorArity (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; have : ι.allCtorArity (.inl s) c = (blockSig P b syn bev).allCtorArity (.inl s) c := rfl; omega),
    recField_inv_prim_posFieldGet_rr P b syn bev s c k, Expr.rename_rename, Expr.rename_subst,
    RecField.instantiatedType_subst]
  rw [recField_inv_prim_subEq_rr P b syn bev s c k]
  refine recField_inv_prim_bridge_rr P b syn bev s c k _ (fun q => ?_)
  rw [Expr.subst_var]
  have hqLt : q.val < ι.nparams := q.isLt
  simp only [Subst.precomp, Ren.comp, Fin.val_castLE, hqLt, ↓reduceDIte]
  rw [Expr.wkN_eq_rename, Expr.rename.var]
  exact congrArg Expr.var (Fin.ext rfl)

/-- The recursive field's public type, read from the row field exchange, is a Π over the block's instantiated telescope. -/
private theorem recField_inv_prim_pubGetBlock_rr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length)
    (c : Fin ((blockSig P b syn bev).allNctors (.inl s)))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let j := Fin.castAdd syn.registry.length s
    let ev := bev.ctor j (c.cast (bev.dims_prim_ctors s))
    let arity := ι.allCtorArity (.inl s) c
    let g := ev.recFields[k]
    let recArity := ev.recArity k
    let pubCtx : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 (ι.nparams + arity) :=
      (E₁.get .here).block.params ++ dec.srcFields (.inl s) c
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields (.inl s) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨f.val, by have := f.isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inl s) c).toLean ⟨f.val, by have := f.isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩).isLt; have : ι.allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : (blockSig P b syn bev).allCtorArity (.inl s) c = ι.allCtorNfields (.inl s) c + ι.allCtorNrecFields (.inl s) c := rfl; have : ι.nparams = (blockSig P b syn bev).nparams := rfl; omega⟩
    let blockRecTele : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) (ι.nparams + arity + recArity) :=
      (((E₁.get .here).block.ctors s c).recursive k).instantiatedTelescope Level.param (Fin.append psPub fdsPub)
    let tSort := toSortIdx b.types.length syn.registry.length (ev.recTargetFin k)
    E₁[pubCtx] ⊢
    pubCtx.get ⟨ι.nparams + g.val, by have := g.isLt; have : arity = ev.nf := ev.ordFields_add_recFields; have : ι.allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields; have : ι.nparams = bev.fe.np := rfl; omega⟩ ≡
    blockRecTele.pi
      ((E₁.get .here).block.sortType .here tSort Level.param
        (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
        (fun i => (((E₁.get .here).block.ctors s c).recursive k).instantiatedIndices .here Level.param
          (Fin.append psPub fdsPub) i)) typ := by
  intro I E₁ dec ι j ev arity g recArity pubCtx psPub fdsPub blockRecTele tSort
  have hrfe := blockOf_all_rowFieldExchange P b syn bev hlay (.inl s) c
  have : (ι.ctors s c).nfields = ev.ordFields.length := rfl
  have : arity = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := rfl
  have : (blockSig P b syn bev).allCtorArity (.inl s) c = arity := rfl
  have hih := hrfe.2.2.2.2.2.2.2.2.1 k
  dsimp only at hih
  have hkCore := publicIhCoreIdx_blockDecor P b syn bev (.inl s) c k
  let fieldAt := fun core : Fin (ι.allCtorNIhs (.inl s) c) =>
    (E₁[pubCtx] ⊢
      pubCtx.get ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean (ι.allCtorIhFieldPos (.inl s) c core)).val,
        by have hlt := ((dec.ctorPerm (.inl s) c).toLean (ι.allCtorIhFieldPos (.inl s) c core)).isLt; omega⟩ ≡
      (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).get
        ⟨ι.nparams + (ι.allCtorIhFieldPos (.inl s) c core).val,
          Nat.add_lt_add_left (ι.allCtorIhFieldPos (.inl s) c core).isLt _⟩).subst
        (fun v => if h : v.val < ι.nparams then .var v
          else .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by have hv := v.isLt; omega⟩).val,
            by have hlt := ((dec.ctorPerm (.inl s) c).toLean ⟨v.val - ι.nparams, by have hv := v.isLt; omega⟩).isLt; omega⟩) typ)
  have hpubField : ((dec.ctorPerm (.inl s) c).toLean (ι.allCtorIhFieldPos (.inl s) c k)).val = g.val := by
    have hge : ¬ ((ι.ctors s c).nfields + k.val < ev.ordFields.length) := by omega
    have hsub : (ι.ctors s c).nfields + k.val - ev.ordFields.length = k.val := by omega
    change (if h : (ι.ctors s c).nfields + k.val < ev.ordFields.length then
      (ev.ordFields[(ι.ctors s c).nfields + k.val]'h).cast _
    else (ev.recFields[(ι.ctors s c).nfields + k.val - ev.ordFields.length]'(by rw [hsub]; exact k.isLt)).cast _).val = g.val
    simp only [hge, ↓reduceDIte, Fin.val_cast]
    dsimp only [g]
    simp only [hsub]
    rfl
  have hL : pubCtx.get ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean (ι.allCtorIhFieldPos (.inl s) c k)).val,
        by have hlt := ((dec.ctorPerm (.inl s) c).toLean (ι.allCtorIhFieldPos (.inl s) c k)).isLt; omega⟩ =
      pubCtx.get ⟨ι.nparams + g.val, by have := g.isLt; omega⟩ := by
    congr 1; exact Fin.ext (by dsimp; omega)
  rw [← hL, ← recField_inv_prim_posGet_rr P b syn bev s c k]
  exact (congrArg fieldAt hkCore).mp hih

/-- Primary recursive-field bridge: `extMapCtx (ev.recTele k)` is `CtxEquiv` to
`RecField.instantiatedTelescope` and every `extMap (ev.recIndices k i)` is `Defeq` to
`RecField.instantiatedIndices` in public field order. -/
theorem blockOf_stage_recField_inv_prim (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length)
    (c : Fin ((blockSig P b syn bev).allNctors (.inl s)))
    (k : Fin ((blockSig P b syn bev).allCtorNIhs (.inl s) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let ι := blockSig P b syn bev
    let j := Fin.castAdd syn.registry.length s
    let ev := bev.ctor j (c.cast (bev.dims_prim_ctors s))
    let arity := ι.allCtorArity (.inl s) c
    let g := ev.recFields[k]
    let recArity := ev.recArity k
    let pubCtx : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length 0 (ι.nparams + arity) :=
      (E₁.get .here).block.params ++ dec.srcFields (.inl s) c
    let psPub : Fin ι.nparams → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; omega⟩
    let fdsPub : Fin (ι.allCtorNfields (.inl s) c) → Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) :=
      fun f => .var ⟨ι.nparams + ((dec.ctorPerm (.inl s) c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).val,
        by have hlt := ((dec.ctorPerm (.inl s) c).toLean ⟨f.val, by have hf := f.isLt; dsimp [ι, arity, IndSig.allCtorArity] at hf ⊢; omega⟩).isLt; dsimp [ι, arity] at hlt ⊢; omega⟩
    let wkG : Ren (bev.fe.np + g.val) (ι.nparams + arity) :=
      fun v => ⟨v.val, by have hv := v.isLt; have := g.isLt; have hadd : arity = ev.nf := ev.ordFields_add_recFields; dsimp [ι, blockSig] at *; omega⟩
    let stageRecTele : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) (ι.nparams + arity + recArity) :=
      Ctx.renameN wkG (extMapCtx P b syn bev (ev.recTele k))
    let blockRecTele : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity) (ι.nparams + arity + recArity) :=
      (((E₁.get .here).block.ctors s c).recursive k).instantiatedTelescope Level.param (Fin.append psPub fdsPub)
    CtxEquiv E₁ (pubCtx ++ stageRecTele) (pubCtx ++ blockRecTele) ∧
    (∀ i : Fin (ι.allNindices (toSortIdx b.types.length syn.registry.length (ev.recTargetFin k))),
      ∃ T : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (ι.nparams + arity + recArity),
        E₁[pubCtx ++ stageRecTele] ⊢
          (extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).rename
            (Ren.liftN wkG recArity) ≡
          (((E₁.get .here).block.ctors s c).recursive k).instantiatedIndices .here Level.param
            (Fin.append psPub fdsPub) i : T) := by
  intro I E₁ dec ι j ev arity g recArity pubCtx psPub fdsPub wkG stageRecTele blockRecTele
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hPubWF : E₁[pubCtx] ⊢ ok := (blockOf_all_rowFieldExchange P b syn bev hlay (.inl s) c).1
  let tSort := toSortIdx b.types.length syn.registry.length (ev.recTargetFin k)
  have hPubGetStage : E₁[pubCtx] ⊢
      pubCtx.get ⟨ι.nparams + g.val, by have := g.isLt; have : arity = ev.nf := ev.ordFields_add_recFields; have : ι.allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields; have : ι.nparams = bev.fe.np := rfl; omega⟩ ≡
      stageRecTele.pi
        ((E₁.get .here).block.sortType .here tSort Level.param
          (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
          (fun i => (extMap P b syn bev (ev.recIndices k (i.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin k))))).rename
            (Ren.liftN wkG recArity))) typ :=
    recField_inv_prim_pubGetStage_rr P b syn bev hlay s c k (recField_inv_prim_entrySort_rr P b syn bev hlay s c k)
  have hPubGetBlock : E₁[pubCtx] ⊢
      pubCtx.get ⟨ι.nparams + g.val, by have := g.isLt; have : arity = ev.nf := ev.ordFields_add_recFields; have : ι.allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields; have : ι.nparams = bev.fe.np := rfl; omega⟩ ≡
      blockRecTele.pi
        ((E₁.get .here).block.sortType .here tSort Level.param
          (fun q => .var ⟨q.val, by have := q.isLt; have : ι.nparams = bev.fe.np := rfl; have : (blockSig P b syn bev).nparams = bev.fe.np := rfl; omega⟩)
          (fun i => (((E₁.get .here).block.ctors s c).recursive k).instantiatedIndices .here Level.param
            (Fin.append psPub fdsPub) i)) typ :=
    recField_inv_prim_pubGetBlock_rr P b syn bev hlay s c k
  have hPiEq := hPubGetStage.symm.trans hPubGetBlock
  have ⟨hCtx, hCtxWF, hSortEq⟩ := ctx_pi_typeEq_inv hE₁ hPubWF hPiEq
  exact ⟨hCtx, sortType_typeEq_indices_inv hE₁ hCtxWF hSortEq⟩

end Model
