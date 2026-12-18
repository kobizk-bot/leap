module

public import Model.Inductive.PrimaryExchange
public import SessionTheory.Inductive.TeleAt

/-!
# Propositional projection motives and written constructor telescopes

Provides:
1. `blockOf_rawUses_iff_srcFieldMentioned`: for a qualifying primary constructor,
   `t.rawUses np f ↔ SrcFieldMentioned (dec.srcFields (.inl s) c) f`, and
   `Term.RawSupport t np g j ↔ j ∈ supportOfT (syn.pubFields s c) g`.
2. `ReplaceBodyAt.thin` & `support_restore_ctxEquiv`: S2 restricted to the support telescopes
   `supportTele` / `supportTeleW`.
3. `blockOf_supportConvT` & `blockOf_writtenCtorTeleT`: `WrittenCtorTeleT` for qualifying primary
   constructors in `E₁`.
4. `supportCollapseSubst_wf` & `blockOf_propProj_here`: P1 (`PropProjMotiveOKMapStable`)
   for `.here` in `E₁` at `blockDecor P b syn bev`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (famIndTerm famAuxTerm head_map_trans CtxEquivNoRec teleWFNoRec_ctxEquiv ctx_lam_wkClosed_apps_beta_R
  defeq_mapHead inductiveMapHead ctorMapHead fieldMapHead recField_instantiatedType_mapHead ctx_entry_mapHead)
open Leap.SessionTheory (FormerEv EntryEv ExitEv CtorEv PubCtorEv SupportEv SupportTyped
  ExitRenames Qualifies supportThin supportField supportTele supportTeleW teleOfFn teleTake teleAt
  famAxSigs famAxPrefix famAxHeadOf classifyFamAxHead famAxConst paramVars
  axEnvPrefix axEnvPrefix_sigs
  CtxEquiv Ren.toSubst posFields RowFieldExchange
  PropProjMotiveOKForDecor PropProjMotiveOKMapStable
  SessionHead DExpr ReplaceBodyAt ReplaceCtorsAt ReplaceQueueAt ContainerHit SiblingsAt privApp
  sessionLitSupport envMap_step)
open Leap.SessionTheory (ctxEquiv_refl typeEq_map_ctx typeEq_wk_snoc ctxEquiv_toRight ctxEquiv_toLeft ctxEquiv_wf_left ctxEquiv_symm subst_lift_inst canonicalProjTerm_typing_inv)

/-! ### Section 0: Shared small telescope/context helpers -/

private theorem ctx_get_snoc_castSucc {ζ : Sigs} {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (t : Expr ζ ℓ n) (v : Var n) :
    (Γ.snoc t).get v.castSucc = (Γ.get v).wk := by
  simp [Ctx.get, Nat.ne_of_lt v.isLt]

private theorem ctx_get_append_left {ζ : Sigs} {ℓ a b : Nat}
    (Γ : Ctx ζ ℓ 0 a) (Δ : Ctx ζ ℓ a b) (v : Var a) :
    (Γ ++ Δ).get (v.castLE Δ.le) = (Γ.get v).rename (Fin.castLE Δ.le) := by
  induction Δ with
  | nil =>
    change Γ.get (v.castLE (Nat.le_refl a)) = (Γ.get v).rename (Fin.castLE (Nat.le_refl a))
    rw [show v.castLE (Nat.le_refl a) = v from rfl, show Fin.castLE (Nat.le_refl a) = Ren.id from rfl, Expr.rename_id]
  | snoc Δ t ih =>
    change ((Γ ++ Δ).snoc t).get (v.castLE Δ.le).castSucc = _
    rw [ctx_get_snoc_castSucc, ih, Expr.wk, Expr.wkFrom, Expr.rename_rename]
    congr 1; funext w; ext; simp [Ren.comp, Ren.wkFrom, Nat.lt_of_lt_of_le w.isLt Δ.le]

private theorem ctxWF_castEnd {ζ : Sigs} {E : Env ζ} {ℓ n n' : Nat} (h : n = n')
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) : E[Γ.castEnd h] ⊢ ok := by
  subst h; exact hΓ

private theorem substWF_castEnd_right {ζ : Sigs} {E : Env ζ} {ℓ a b b' : Nat} (h : b = b')
    {Γ : Ctx ζ ℓ 0 b} {Δ : Ctx ζ ℓ 0 a} {σ : Subst ζ ℓ a b} (hσ : E[Γ] ⊢ σ ⊣ Δ) :
    E[Γ.castEnd h] ⊢ (fun v => (σ v).rename (Fin.cast h)) ⊣ Δ := by
  subst h
  simpa only [Tele.castEnd, show Fin.cast rfl = Ren.id from rfl, Expr.rename_id] using hσ

private theorem substWF_wk_right {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ₁ : Ctx ζ ℓ 0 a} {Γ₂ : Ctx ζ ℓ 0 b} {A : Expr ζ ℓ b} {σ : Subst ζ ℓ a b}
    (hσ : E[Γ₂] ⊢ σ ⊣ Γ₁) :
    E[Γ₂.snoc A] ⊢ (fun v => (σ v).wk) ⊣ Γ₁ := by
  intro v
  have hv := (hσ v).wk A
  have hsub : ((Γ₁.get v).subst σ).wk = (Γ₁.get v).subst (fun w => (σ w).wk) := by
    simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
  rwa [← hsub]

private theorem ctxWF_to_teleWF {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) : TeleWF E (fun _ => True) .nil Γ := by
  induction Γ with
  | nil => exact .nil
  | snoc Γ t ih =>
    have .snoc hΓ₀ ⟨u, ht⟩ := hΓ
    exact .snoc (ih hΓ₀) ⟨u, trivial, by simpa [Tele.nil_append] using ht⟩

private theorem paramsUp_pub_wf {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (fe : FormerEv E₀ ℓ₀ (p + r)) :
    fe.pubEnv[fe.paramsUp p] ⊢ ok := by
  have htele := fe.params_wf.map (axEnvPrefix E₀ (fun s' : Fin p => fe.A (Fin.castAdd r s')) p (Nat.le_refl p))
  rw [axEnvPrefix_sigs] at htele
  simpa [FormerEv.pubEnv, FormerEv.paramsUp, Leap.SessionTheory.axEnv, Tele.nil_append]
    using htele.appendCtxWF .nil

private theorem paramsUp_exp_wf {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (fe : FormerEv E₀ ℓ₀ (p + r)) :
    fe.expEnv[fe.paramsUp (p + r)] ⊢ ok := by
  have htele := fe.params_wf.map (axEnvPrefix E₀ fe.A (p + r) (Nat.le_refl (p + r)))
  rw [axEnvPrefix_sigs] at htele
  simpa [FormerEv.expEnv, FormerEv.paramsUp, Leap.SessionTheory.axEnv, Tele.nil_append]
    using htele.appendCtxWF .nil

private theorem teleWFR_mono {ζ : Sigs} {E : Env ζ} {K₁ K₂ : HeadRuleSet ζ} {ℓ a : Nat}
    {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 a} (hK : ∀ {σ} (η : Head ζ σ) r, K₁.allow η r → K₂.allow η r) :
    ∀ {b : Nat} {Δ : Ctx ζ ℓ a b}, TeleWFR E K₁ P Γ Δ → TeleWFR E K₂ P Γ Δ
  | _, .nil, .nil => .nil
  | _, .snoc _ _, .snoc hΔ ⟨u, hPu, hA⟩ => .snoc (teleWFR_mono hK hΔ) ⟨u, hPu, hA.mono hK⟩

private theorem extMap_ctxWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n : Nat} {Γ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length 0 n}
    (hΓ : bev.fe.expEnv[Γ] ⊢ ok) :
    (P.E.snoc (.inductive (blockOf P b syn bev)))[extMapCtx P b syn bev Γ] ⊢ ok := by
  have h := (teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial)
    (extMap_teleWF P b syn bev hlay (ctxWF_to_teleWF hΓ))).appendCtxWF .nil
  simpa [extMapCtx, axMapCtx, Tele.map, Tele.nil_append] using h

private theorem primMap_ctxWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {n : Nat} {Γ : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0 n}
    (hΓ : bev.fe.pubEnv[Γ] ⊢ ok) :
    (P.E.snoc (.inductive (blockOf P b syn bev)))[primMapCtx P b syn bev Γ] ⊢ ok := by
  have h := (teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial)
    (primMap_teleWF P b syn bev (ctxWF_to_teleWF hΓ))).appendCtxWF .nil
  simpa [primMapCtx, axMapCtx, Tele.map, Tele.nil_append] using h

private theorem ctx_entry_castEnd {ζ : Sigs} {ℓ a b₁ b₂ p : Nat} (h : b₁ = b₂)
    (Γ : Ctx ζ ℓ a b₁) (h1 : a ≤ p) (h2 : p < b₂) :
    Ctx.entry (Γ.castEnd h) h1 h2 = Ctx.entry Γ h1 (h ▸ h2) := by
  subst h; rfl

private theorem primMap_subst (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ m n : Nat} (e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ m)
    (σ : Subst (famAxSigs P.ζ syn.universes.length b.types.length) ℓ m n) :
    (primMap P b syn bev e).subst (fun v => primMap P b syn bev (σ v)) =
      primMap P b syn bev (e.subst σ) :=
  axMap_subst _ _ σ e

private theorem expr_apps_rename {ζ : Sigs} {ℓ m n k : Nat} (f : Expr ζ ℓ m) (args : Fin k → Expr ζ ℓ m)
    (ρ : Ren m n) :
    (f.apps args).rename ρ = (f.rename ρ).apps (fun i => (args i).rename ρ) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [Expr.apps, Fin.foldl_succ]
    exact ih (f.app (args 0)) (fun i => args i.succ)

private theorem expr_mentions_mapHead {ζ₁ ζ₂ : Sigs} (r : HeadRen ζ₁ ζ₂) {ℓ n : Nat} :
    ∀ (e : Expr ζ₁ ℓ n) (v : Var n), (e.mapHead r).mentions v = e.mentions v
  | .var _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, v => by simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r f, expr_mentions_mapHead r a]
  | .lam t b, v => by simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r t, expr_mentions_mapHead r b]
  | .forallE t b, v => by simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r t, expr_mentions_mapHead r b]
  | .letE t val b, v => by simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r t, expr_mentions_mapHead r val, expr_mentions_mapHead r b]
  | .ind _ _ _ ps is, v => by simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r]
  | .ctor _ _ _ _ ps fds rfds, v => by simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r]
  | .recr _ _ _ _ ps ms mins is maj, v => by simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r]
  | .quot _ _ α r', v => by simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r α, expr_mentions_mapHead r r']
  | .quotMk _ _ α r' a, v => by simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r α, expr_mentions_mapHead r r', expr_mentions_mapHead r a]
  | .quotLift _ _ _ α r' β f h q, v => by
    simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r α, expr_mentions_mapHead r r',
      expr_mentions_mapHead r β, expr_mentions_mapHead r f, expr_mentions_mapHead r h, expr_mentions_mapHead r q]
  | .quotInd _ _ α r' β f q, v => by
    simp [Expr.mapHead, Expr.mentions, expr_mentions_mapHead r α, expr_mentions_mapHead r r',
      expr_mentions_mapHead r β, expr_mentions_mapHead r f, expr_mentions_mapHead r q]

private theorem srcFieldMentioned_mapHead_iff {ζ₁ ζ₂ : Sigs} {ι : IndSig} {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (r : HeadRen ζ₁ ζ₂)
    (W : Ctx ζ₁ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl s) c)) (f : Nat) :
    SrcFieldMentioned (W.mapHead r) f ↔ SrcFieldMentioned W f := by
  constructor <;> rintro ⟨k, hk, hfk, hm⟩
  · exact ⟨k, hk, hfk, by rwa [ctx_entry_mapHead, expr_mentions_mapHead] at hm⟩
  · exact ⟨k, hk, hfk, by rwa [ctx_entry_mapHead, expr_mentions_mapHead]⟩

private theorem ren_liftN_inj {m n : Nat} {ρ : Ren m n} (h : Function.Injective ρ) :
    ∀ (d : Nat), Function.Injective (ρ.liftN d)
  | 0 => h
  | d + 1 => fun v₁ v₂ hv => by
    cases v₁ using Fin.lastCases <;> cases v₂ using Fin.lastCases
    · rfl
    · change (ρ.liftN d).lift (Fin.last _) = (ρ.liftN d).lift (Fin.castSucc _) at hv
      rw [Ren.lift_last, Ren.lift_castSucc] at hv
      exact absurd hv.symm (Fin.ne_of_lt (Fin.castSucc_lt_last _))
    · change (ρ.liftN d).lift (Fin.castSucc _) = (ρ.liftN d).lift (Fin.last _) at hv
      rw [Ren.lift_castSucc, Ren.lift_last] at hv
      exact absurd hv (Fin.ne_of_lt (Fin.castSucc_lt_last _))
    · change (ρ.liftN d).lift (Fin.castSucc _) = (ρ.liftN d).lift (Fin.castSucc _) at hv
      rw [Ren.lift_castSucc, Ren.lift_castSucc] at hv
      exact congrArg Fin.castSucc (ren_liftN_inj h d (Fin.castSucc_injective _ hv))

private theorem ctx_map_pi_supp {ζ₁ ζ₂ : Sigs} {ℓ a : Nat} (pre : ζ₁ ⟶ ζ₂) :
    ∀ {b : Nat} (Δ : Ctx ζ₁ ℓ a b) (body : Expr ζ₁ ℓ b),
      (Δ.pi body).map pre = (Δ.map pre).pi (body.map pre)
  | _, .nil, _ => rfl
  | _, .snoc Δ A, body => by
    change ((Δ.pi (.forallE A body)).map pre) = ((Δ.map pre).pi (.forallE (A.map pre) (body.map pre)))
    rw [ctx_map_pi_supp pre Δ (.forallE A body)]; rfl

private theorem expr_apps_subst {ζ : Sigs} {ℓ n m k : Nat} (f : Expr ζ ℓ n)
    (xs : Fin k → Expr ζ ℓ n) (σ : Subst ζ ℓ n m) :
    (f.apps xs).subst σ = (f.subst σ).apps (fun i => (xs i).subst σ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Expr.apps_last, Expr.apps_last, Expr.subst_app, ih]

private theorem avoidsPriv_of_spine_mem {priv : Nat → Name} :
    ∀ {t : OpenTerm}, t.AvoidsPriv priv → ∀ a ∈ t.spine.2, a.AvoidsPriv priv
  | .app f a, ⟨hf, ha⟩, x, hx => by
    simp only [OpenTermH.spine, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact avoidsPriv_of_spine_mem hf x hx
    · exact ha
  | .bound _, _, _, hx | .free _, _, _, hx | .sort _, _, _, hx
  | .const _ _, _, _, hx | .lam _ _, _, _, hx | .pi _ _, _, _, hx
  | .letE _ _ _, _, _, hx | .proj _ _ _, _, _, hx
  | .natLit _, _, _, hx | .strLit _, _, _, hx => by
    simp [OpenTermH.spine] at hx

private theorem ordBefore_mono_len {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {s : Fin (p + r)} (ev : CtorEv fe s)
    {a b : Nat} (hab : a ≤ b) :
    (ev.ordBefore a).length ≤ (ev.ordBefore b).length := by
  unfold CtorEv.ordBefore
  have hsub : List.Sublist
      ((List.finRange ev.nf).filter (fun g => decide (g.val < a) && !ev.isRec g))
      ((List.finRange ev.nf).filter (fun g => decide (g.val < b) && !ev.isRec g)) := by
    induction List.finRange ev.nf with
    | nil => exact .slnil
    | cons x xs ih =>
      simp only [List.filter_cons]
      split
      · rename_i h1
        have h2 : (decide (x.val < b) && !ev.isRec x) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
          exact ⟨Nat.lt_of_lt_of_le h1.1 hab, h1.2⟩
        simp only [h2, ↓reduceIte]
        exact List.Sublist.cons_cons x ih
      · split
        · exact List.Sublist.cons x ih
        · exact ih
  exact hsub.length_le

private theorem pubCtor_W_teleWF {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {s : Fin p} (pubEv : PubCtorEv fe s) :
    TeleWF fe.pubEnv (fun _ => True) (fe.paramsUp p) pubEv.W := by
  have hgo : ∀ (k : Nat) (hk : k ≤ pubEv.nf),
      TeleWF fe.pubEnv (fun _ => True) (fe.paramsUp p) (teleTake pubEv.W k hk) ∧
      CtxEquiv fe.pubEnv (fe.paramsUp p ++ teleTake pubEv.Wu k hk) (fe.paramsUp p ++ teleTake pubEv.W k hk) := by
    intro k; induction k with
    | zero =>
      intro _
      simp only [teleTake_zero, Tele.append_nil]
      exact ⟨.nil, ctxEquiv_refl (paramsUp_pub_wf fe)⟩
    | succ k ihk =>
      intro hk
      obtain ⟨hW, hEq⟩ := ihk (Nat.le_of_succ_le hk)
      have hWt := ctxEquiv_toRight hEq (pubEv.W_typed ⟨k, hk⟩)
      have hConv := pubEv.ann_conv ⟨k, hk⟩
      rw [teleTake_succ _ ⟨k, hk⟩, teleTake_succ _ ⟨k, hk⟩]
      exact ⟨.snoc hW ⟨pubEv.uW ⟨k, hk⟩, trivial, hWt⟩,
        .snoc hEq (.single ⟨pubEv.uW ⟨k, hk⟩, hConv.symm⟩)⟩
  have hfull := (hgo pubEv.nf (Nat.le_refl _)).1
  rwa [teleTake_full] at hfull

private theorem blockDecor_ctorPerm_toMeta_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hord : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec g = false) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    (((blockDecor P b syn bev).ctorPerm (.inl s) c).toMeta (g.cast ev.ordFields_add_recFields.symm)).val =
      (ev.ordBefore g.val).length := by
  intro ev
  have hord' : ev.isRec g = false := hord
  change (ev.stablePerm.toMeta (g.cast ev.ordFields_add_recFields.symm)).val = _
  dsimp only [CtorEv.stablePerm]
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq, hord', ↓reduceDIte, Fin.val_castAdd]

private theorem blockDecor_ctorPerm_toMeta_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hrec : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec g = true) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    (((blockDecor P b syn bev).ctorPerm (.inl s) c).toMeta (g.cast ev.ordFields_add_recFields.symm)).val =
      ev.ordFields.length + (ev.recBefore g.val).length := by
  intro ev
  have hrec' : ev.isRec g = true := hrec
  change (ev.stablePerm.toMeta (g.cast ev.ordFields_add_recFields.symm)).val = _
  dsimp only [CtorEv.stablePerm]
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq, hrec', Bool.true_eq_false, ↓reduceDIte, Fin.val_natAdd]

private theorem blockDecor_ctorPerm_toLean_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (q : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields.length) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    (((blockDecor P b syn bev).ctorPerm (.inl s) c).toLean
      ⟨q.val, by have := q.isLt; have _ := ev.ordFields_add_recFields; dsimp [blockSig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val =
      (ev.ordFields[q]).val := by
  intro ev
  change (ev.stablePerm.toLean ⟨q.val, _⟩).val = _
  dsimp only [CtorEv.stablePerm]
  split
  · rfl
  · rename_i h; exact absurd q.isLt h

private theorem tele_split_append_take {ζ : Sigs} {ℓ a n : Nat}
    (G₀ : Ctx ζ ℓ 0 a) (D : Ctx ζ ℓ a (a + n)) (k : Nat) (hk : k ≤ n) :
    (Tele.split (Nat.zero_le (a + k)) (n - k)
      ((G₀ ++ D).castEnd (b' := a + k + (n - k)) (by omega))).1 =
    G₀ ++ teleTake D k hk := by
  have hsplit : ∀ (d : Nat) {c : Nat} (hac : a ≤ c) (Ψ : Ctx ζ ℓ a (c + d)),
      (Tele.split (Nat.zero_le c) d (G₀ ++ Ψ)).1 = G₀ ++ (Tele.split hac d Ψ).1 := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ih =>
      intro _ hac Ψ; cases Ψ with
      | nil => omega
      | snoc Ψ' A => exact ih hac Ψ'
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Ψ : Ctx ζ ℓ a n₁),
      (G₀ ++ Ψ).castEnd hn = G₀ ++ Ψ.castEnd hn := by
    intro _ _ hn _; subst hn; rfl
  unfold teleTake
  rw [hcast, hsplit (n - k) (Nat.le_add_right a k)]

private theorem expr_subst_toSubst {ζ : Sigs} {ℓ m n : Nat} (ρ : Ren m n) (e : Expr ζ ℓ m) :
    e.subst (Ren.toSubst ρ) = e.rename ρ :=
  Expr.subst_vars ρ e

private theorem term_closedAt_of_toOpen {d : Nat} {t : Term} (h : t.toOpen.ClosedAt d) : t.ClosedAt d := by
  induction t generalizing d with
  | bound _ => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | lam _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | pi _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | letE _ _ _ ihA ihv ihB => exact ⟨ihA h.1, ihv h.2.1, ihB h.2.2⟩
  | proj _ _ _ ih => exact ih h

private def piBodyOpt (x : Term) : Nat → Option Term
  | 0 => some x
  | n + 1 => x.piBodyAt n

/-- The entry at a position in a telescope built from a function is its value there. -/
theorem teleAt_teleOfFn {ζ : Sigs} {ℓ a : Nat} :
    ∀ {n : Nat} (f : (k : Fin n) → Expr ζ ℓ (a + k.val)) (k : Fin n),
      teleAt (teleOfFn n f) k = f k
  | 0, _, k => k.elim0
  | n + 1, f, k => by
    cases k using Fin.lastCases with
    | last =>
      have h1 := teleTake_succ (teleOfFn (n + 1) f) (Fin.last n)
      simp only [Fin.val_last] at h1; rw [teleTake_full] at h1
      exact congrArg (fun (Ψ : Ctx ζ ℓ a (a + n + 1)) => match Ψ with | .snoc _ A => A) h1.symm
    | cast k =>
      have h1 := teleTake_succ (teleOfFn (n + 1) f) k.castSucc
      have h2 := teleTake_succ (teleOfFn n fun j => f j.castSucc) k
      have h3 := teleTake_snoc_le (teleOfFn n fun j => f j.castSucc) (f (Fin.last n)) (k.val + 1) k.isLt
      have hEq : teleAt (teleOfFn (n + 1) f) k.castSucc = teleAt (teleOfFn n fun j => f j.castSucc) k :=
        congrArg (fun (Ψ : Ctx ζ ℓ a (a + k.val + 1)) => match Ψ with | .snoc _ A => A) (h1.symm.trans (h3.trans h2))
      rw [hEq, teleAt_teleOfFn]

private theorem teleAt_map_supp {ζ₁ ζ₂ : Sigs} {ℓ a n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Δ : Ctx ζ₁ ℓ a (a + n)) (i : Fin n) :
    teleAt (Δ.map pre) i = (teleAt Δ i).map pre := by
  rw [teleTake_entry, teleTake_entry, Ctx.entry_map]

private theorem expr_mentions_rename_of_mentions {ζ : Sigs} {ℓ m n : Nat} {e : Expr ζ ℓ m}
    {ρ : Ren m n} {v : Var m} (hm : e.mentions v = true) :
    (e.rename ρ).mentions (ρ v) = true := by
  induction e generalizing n with
  | var u =>
    simp only [Expr.mentions, beq_iff_eq] at hm; subst hm
    rw [Expr.rename.var]; simp [Expr.mentions]
  | sort _ | const _ _ => simp [Expr.mentions] at hm
  | app f a ihf iha =>
    rw [Expr.rename.app]
    simp only [Expr.mentions, Bool.or_eq_true] at hm ⊢
    exact hm.elim (fun h => Or.inl (ihf h)) (fun h => Or.inr (iha h))
  | lam d b ihd ihb =>
    rw [Expr.rename.lam]
    simp only [Expr.mentions, Bool.or_eq_true] at hm ⊢
    rcases hm with hd | hb
    · exact Or.inl (ihd hd)
    · exact Or.inr (by simpa [Ren.lift_castSucc] using ihb (ρ := Ren.lift ρ) hb)
  | forallE d b ihd ihb =>
    rw [Expr.rename.forallE]
    simp only [Expr.mentions, Bool.or_eq_true] at hm ⊢
    rcases hm with hd | hb
    · exact Or.inl (ihd hd)
    · exact Or.inr (by simpa [Ren.lift_castSucc] using ihb (ρ := Ren.lift ρ) hb)
  | letE d val b ihd ihv ihb =>
    rw [Expr.rename.letE]
    simp only [Expr.mentions, Bool.or_eq_true] at hm ⊢
    rcases hm with (hd | hv) | hb
    · exact Or.inl (Or.inl (ihd hd))
    · exact Or.inl (Or.inr (ihv hv))
    · exact Or.inr (by simpa [Ren.lift_castSucc] using ihb (ρ := Ren.lift ρ) hb)
  | ind _ _ _ ps is ihp ihi =>
    rw [Expr.rename.ind]
    simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true] at hm ⊢
    rcases hm with ⟨p, hp, hmp⟩ | ⟨i, hi, hmi⟩
    · exact Or.inl ⟨p, hp, ihp p hmp⟩
    · exact Or.inr ⟨i, hi, ihi i hmi⟩
  | ctor _ _ _ _ ps fds rfs ihp ihf ihr =>
    rw [Expr.rename.ctor]
    simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true] at hm ⊢
    rcases hm with (⟨p, hp, hmp⟩ | ⟨f, hf, hmf⟩) | ⟨r, hr, hmr⟩
    · exact Or.inl (Or.inl ⟨p, hp, ihp p hmp⟩)
    · exact Or.inl (Or.inr ⟨f, hf, ihf f hmf⟩)
    · exact Or.inr ⟨r, hr, ihr r hmr⟩
  | recr _ _ _ _ ps ms mins is maj ihp ihm ihmin ihi ihM =>
    rw [Expr.rename.recr]
    simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true] at hm ⊢
    rcases hm with (((((⟨p, hp, hmp⟩ | ⟨s, hs, hms⟩) | ⟨a, ha, hma⟩) | ⟨s, hs, c, hc, hmc⟩) | ⟨a, ha, c, hc, hmc⟩) | ⟨i, hi, hmi⟩) | hM
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hp, ihp p hmp⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, ihm (.inl s) hms⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ha, ihm (.inr a) hma⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, c, hc, ihmin (.inl s) c hmc⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨a, ha, c, hc, ihmin (.inr a) c hmc⟩))
    · exact Or.inl (Or.inr ⟨i, hi, ihi i hmi⟩)
    · exact Or.inr (ihM hM)
  | quot _ _ a r iha ihr =>
    rw [Expr.rename.quot]
    simp only [Expr.mentions, Bool.or_eq_true] at hm ⊢
    exact hm.elim (fun h => Or.inl (iha h)) (fun h => Or.inr (ihr h))
  | quotMk _ _ a r x iha ihr ihx =>
    rw [Expr.rename.quotMk]
    simp only [Expr.mentions, Bool.or_eq_true] at hm ⊢
    rcases hm with (ha | hr) | hx
    · exact Or.inl (Or.inl (iha ha))
    · exact Or.inl (Or.inr (ihr hr))
    · exact Or.inr (ihx hx)
  | quotLift _ _ _ a r b g hf q iha ihr ihb ihg ihh ihq =>
    rw [Expr.rename.quotLift]
    simp only [Expr.mentions, Bool.or_eq_true] at hm ⊢
    rcases hm with ((((ha | hr) | hb) | hg) | hh) | hq
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (iha ha)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (ihr hr)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (ihb hb))))
    · exact Or.inl (Or.inl (Or.inr (ihg hg)))
    · exact Or.inl (Or.inr (ihh hh))
    · exact Or.inr (ihq hq)
  | quotInd _ _ a r b hf q iha ihr ihb ihh ihq =>
    rw [Expr.rename.quotInd]
    simp only [Expr.mentions, Bool.or_eq_true] at hm ⊢
    rcases hm with (((ha | hr) | hb) | hh) | hq
    · exact Or.inl (Or.inl (Or.inl (Or.inl (iha ha))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (ihr hr))))
    · exact Or.inl (Or.inl (Or.inr (ihb hb)))
    · exact Or.inl (Or.inr (ihh hh))
    · exact Or.inr (ihq hq)

private theorem ordBefore_mono {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) :
    (ev.ordBefore m₁).length ≤ (ev.ordBefore m₂).length := by
  unfold CtorEv.ordBefore
  have hsub : ∀ {α : Type} (l : List α) (p₁ p₂ : α → Bool),
      (∀ x, p₁ x = true → p₂ x = true) → (l.filter p₁).length ≤ (l.filter p₂).length := by
    intro α l p₁ p₂ hp; induction l with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
      cases h1 : p₁ x with
      | false =>
        cases h2 : p₂ x <;> simp [h1, h2] <;> omega
      | true =>
        have h2 := hp x h1
        simp [h1, h2]; exact ih
  exact hsub _ _ _ fun x hx => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    exact ⟨Nat.lt_of_lt_of_le hx.1 hle, hx.2⟩

/-! ### Section 1: `Term.avoids`, `RawSupport`, `supportOfT`, and `SrcFieldMentioned` -/

section RawUsesAndSupport

private theorem expr_mentions_rename_false {ζ : Sigs} {ℓ m k : Nat} (e : Expr ζ ℓ m)
    (ρ : Ren m k) (w : Var k) (h : ∀ u : Var m, ρ u ≠ w) :
    (e.rename ρ).mentions w = false := by
  have hlift : ∀ {m' k' : Nat} {ρ' : Ren m' k'} {w' : Var k'},
      (∀ u : Var m', ρ' u ≠ w') → ∀ u : Var (m' + 1), Ren.lift ρ' u ≠ w'.castSucc := by
    intro m' k' ρ' w' h' u
    cases u using Fin.lastCases with
    | last => simp [Ren.lift_last, Fin.ne_of_gt (Fin.castSucc_lt_last w')]
    | cast u => simp [Ren.lift_castSucc, h' u]
  induction e generalizing k with
  | var u => rw [Expr.rename.var]; simp [Expr.mentions, h u]
  | sort _ | const _ _ => rfl
  | app f a ihf iha =>
    rw [Expr.rename.app]; simp only [Expr.mentions, ihf ρ w h, iha ρ w h, Bool.or_self]
  | lam d b ihd ihb =>
    rw [Expr.rename.lam]
    simp only [Expr.mentions, ihd ρ w h, ihb (Ren.lift ρ) w.castSucc (hlift h), Bool.or_self]
  | forallE d b ihd ihb =>
    rw [Expr.rename.forallE]
    simp only [Expr.mentions, ihd ρ w h, ihb (Ren.lift ρ) w.castSucc (hlift h), Bool.or_self]
  | letE t x b iht ihx ihb =>
    rw [Expr.rename.letE]
    simp only [Expr.mentions, iht ρ w h, ihx ρ w h, ihb (Ren.lift ρ) w.castSucc (hlift h), Bool.or_self]
  | ind _ _ _ ps is ihp ihi =>
    rw [Expr.rename.ind]
    simp only [Expr.mentions, Bool.or_eq_false_iff, List.any_eq_false]
    exact ⟨fun p _ => by simp [ihp p ρ w h], fun i _ => by simp [ihi i ρ w h]⟩
  | ctor _ _ _ _ ps fds rfs ihp ihf ihr =>
    rw [Expr.rename.ctor]
    simp only [Expr.mentions, Bool.or_eq_false_iff, List.any_eq_false]
    exact ⟨⟨fun p _ => by simp [ihp p ρ w h], fun f _ => by simp [ihf f ρ w h]⟩,
      fun r _ => by simp [ihr r ρ w h]⟩
  | recr _ _ _ _ ps ms mins is maj ihp ihm ihmin ihi ihM =>
    rw [Expr.rename.recr]
    simp only [Expr.mentions, Bool.or_eq_false_iff, List.any_eq_false]
    exact ⟨⟨⟨⟨⟨⟨fun p _ => by simp [ihp p ρ w h],
        fun s _ => by simp [ihm (.inl s) ρ w h]⟩,
        fun a _ => by simp [ihm (.inr a) ρ w h]⟩,
        fun s _ => by simp [fun c => ihmin (.inl s) c ρ w h]⟩,
        fun a _ => by simp [fun c => ihmin (.inr a) c ρ w h]⟩,
        fun i _ => by simp [ihi i ρ w h]⟩, ihM ρ w h⟩
  | quot _ _ a r iha ihr =>
    rw [Expr.rename.quot]; simp only [Expr.mentions, iha ρ w h, ihr ρ w h, Bool.or_self]
  | quotMk _ _ a r x iha ihr ihx =>
    rw [Expr.rename.quotMk]
    simp only [Expr.mentions, iha ρ w h, ihr ρ w h, ihx ρ w h, Bool.or_self]
  | quotLift _ _ _ a r b f hf q iha ihr ihb ihf ihh ihq =>
    rw [Expr.rename.quotLift]
    simp only [Expr.mentions, iha ρ w h, ihr ρ w h, ihb ρ w h, ihf ρ w h, ihh ρ w h, ihq ρ w h, Bool.or_self]
  | quotInd _ _ a r b hf q iha ihr ihb ihh ihq =>
    rw [Expr.rename.quotInd]
    simp only [Expr.mentions, iha ρ w h, ihr ρ w h, ihb ρ w h, ihh ρ w h, ihq ρ w h, Bool.or_self]

private theorem expr_mentions_wkClosed_false {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ 0) (v : Var n) :
    e.wkClosed.mentions v = false := by
  rw [Expr.wkClosed_eq_rename]
  exact expr_mentions_rename_false e Fin.elim0 v fun u => u.elim0

theorem expr_mentions_axMap {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ n : Nat} (pre : ζ₀ ⟶ ζ₁)
    (f : ∀ (_ : Fin k) {ℓ' : Nat}, (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) (v : Var n) :
    (axMap pre f e).mentions v = e.mentions v := by
  induction e with
  | var _ | sort _ => rfl
  | const η ls =>
    dsimp only [axMap]
    cases classifyFamAxHead ζ₀ ℓ₀ k η with
    | base _ => rfl
    | fam _ => exact expr_mentions_wkClosed_false _ v
  | app a b iha ihb =>
    change (Expr.app _ _).mentions v = _; dsimp only [Expr.mentions]; rw [iha, ihb]
  | lam d b ihd ihb =>
    change (Expr.lam _ _).mentions v = _; dsimp only [Expr.mentions]; rw [ihd, ihb]
  | forallE d b ihd ihb =>
    change (Expr.forallE _ _).mentions v = _; dsimp only [Expr.mentions]; rw [ihd, ihb]
  | letE t x b iht ihx ihb =>
    change (Expr.letE _ _ _).mentions v = _; dsimp only [Expr.mentions]; rw [iht, ihx, ihb]
  | ind _ _ _ _ _ ihp ihi =>
    change (Expr.ind _ _ _ _ _).mentions v = _; dsimp only [Expr.mentions]; simp only [ihp, ihi]
  | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
    change (Expr.ctor _ _ _ _ _ _ _).mentions v = _; dsimp only [Expr.mentions]; simp only [ihp, ihf, ihr]
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihM =>
    change (Expr.recr _ _ _ _ _ _ _ _ _).mentions v = _; dsimp only [Expr.mentions]
    simp only [ihp, ihm, ihmin, ihi, ihM]
  | quot _ _ a r iha ihr =>
    change (Expr.quot _ _ _ _).mentions v = _; dsimp only [Expr.mentions]; rw [iha, ihr]
  | quotMk _ _ a r x iha ihr ihx =>
    change (Expr.quotMk _ _ _ _ _).mentions v = _; dsimp only [Expr.mentions]; rw [iha, ihr, ihx]
  | quotLift _ _ _ a r b g hf q iha ihr ihb ihg ihh ihq =>
    change (Expr.quotLift _ _ _ _ _ _ _ _ _).mentions v = _; dsimp only [Expr.mentions]
    rw [iha, ihr, ihb, ihg, ihh, ihq]
  | quotInd _ _ a r b hf q iha ihr ihb ihh ihq =>
    change (Expr.quotInd _ _ _ _ _ _ _).mentions v = _; dsimp only [Expr.mentions]
    rw [iha, ihr, ihb, ihh, ihq]

private theorem expr_mentions_rename_ex {ζ : Sigs} {ℓ m n : Nat} (e : Expr ζ ℓ m)
    (ρ : Ren m n) (w : Var n) (hm : (e.rename ρ).mentions w = true) :
    ∃ v : Var m, ρ v = w ∧ e.mentions v = true := by
  have hlift : ∀ {k n' : Nat} {ρ' : Ren k n'} {b : Expr ζ ℓ (k + 1)} {w' : Var n'},
      (∃ v : Var (k + 1), Ren.lift ρ' v = w'.castSucc ∧ b.mentions v = true) →
      ∃ v : Var k, ρ' v = w' ∧ b.mentions v.castSucc = true := by
    intro k n' ρ' b w' ⟨v, hv, hb⟩
    cases v using Fin.lastCases with
    | last =>
      simp only [Ren.lift_last] at hv
      exact absurd hv (Fin.ne_of_gt (Fin.castSucc_lt_last w'))
    | cast v =>
      simp only [Ren.lift_castSucc] at hv
      exact ⟨v, Fin.castSucc_injective _ hv, hb⟩
  induction e generalizing n with
  | var u =>
    rw [Expr.rename.var] at hm
    simp only [Expr.mentions, beq_iff_eq] at hm
    exact ⟨u, hm, by simp [Expr.mentions]⟩
  | sort _ => rw [Expr.rename.sort] at hm; simp [Expr.mentions] at hm
  | const _ _ => rw [Expr.rename.const] at hm; simp [Expr.mentions] at hm
  | app f a ihf iha =>
    rw [Expr.rename.app] at hm
    simp only [Expr.mentions, Bool.or_eq_true] at hm
    rcases hm with hf | ha
    · obtain ⟨v, hv, hmv⟩ := ihf ρ w hf; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := iha ρ w ha; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
  | lam d b ihd ihb =>
    rw [Expr.rename.lam] at hm
    simp only [Expr.mentions, Bool.or_eq_true] at hm
    rcases hm with hd | hb
    · obtain ⟨v, hv, hmv⟩ := ihd ρ w hd; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := hlift (ihb (Ren.lift ρ) w.castSucc hb)
      exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
  | forallE d b ihd ihb =>
    rw [Expr.rename.forallE] at hm
    simp only [Expr.mentions, Bool.or_eq_true] at hm
    rcases hm with hd | hb
    · obtain ⟨v, hv, hmv⟩ := ihd ρ w hd; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := hlift (ihb (Ren.lift ρ) w.castSucc hb)
      exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
  | letE t x b iht ihx ihb =>
    rw [Expr.rename.letE] at hm
    simp only [Expr.mentions, Bool.or_eq_true] at hm
    rcases hm with (ht | hx) | hb
    · obtain ⟨v, hv, hmv⟩ := iht ρ w ht; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihx ρ w hx; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := hlift (ihb (Ren.lift ρ) w.castSucc hb)
      exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
  | ind _ _ _ ps is ihp ihi =>
    rw [Expr.rename.ind] at hm
    simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true] at hm
    rcases hm with ⟨p, hp, hmp⟩ | ⟨i, hi, hmi⟩
    · obtain ⟨v, hv, hmv⟩ := ihp p ρ w hmp
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inl ⟨p, hp, hmv⟩⟩
    · obtain ⟨v, hv, hmv⟩ := ihi i ρ w hmi
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨i, hi, hmv⟩⟩
  | ctor _ _ _ _ ps fds rfs ihp ihf ihr =>
    rw [Expr.rename.ctor] at hm
    simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true] at hm
    rcases hm with (⟨p, hp, hmp⟩ | ⟨f, hf, hmf⟩) | ⟨r, hr, hmr⟩
    · obtain ⟨v, hv, hmv⟩ := ihp p ρ w hmp
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inl (Or.inl ⟨p, hp, hmv⟩)⟩
    · obtain ⟨v, hv, hmv⟩ := ihf f ρ w hmf
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inl (Or.inr ⟨f, hf, hmv⟩)⟩
    · obtain ⟨v, hv, hmv⟩ := ihr r ρ w hmr
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨r, hr, hmv⟩⟩
  | recr _ _ _ _ ps ms mins is maj ihp ihm ihmin ihi ihM =>
    rw [Expr.rename.recr] at hm
    simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true] at hm
    rcases hm with (((((⟨p, hp, hmp⟩ | ⟨s, hs, hms⟩) | ⟨a, ha, hma⟩) | ⟨s, hs, hms⟩) | ⟨a, ha, hma⟩) | ⟨i, hi, hmi⟩) | hM
    · obtain ⟨v, hv, hmv⟩ := ihp p ρ w hmp
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨p, hp, hmv⟩)))))⟩
    · obtain ⟨v, hv, hmv⟩ := ihm (.inl s) ρ w hms
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, hmv⟩)))))⟩
    · obtain ⟨v, hv, hmv⟩ := ihm (.inr a) ρ w hma
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, ha, hmv⟩))))⟩
    · obtain ⟨c, hc, hmc⟩ := hms
      obtain ⟨v, hv, hmv⟩ := ihmin (.inl s) c ρ w hmc
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, hs, c, hc, hmv⟩)))⟩
    · obtain ⟨c, hc, hmc⟩ := hma
      obtain ⟨v, hv, hmv⟩ := ihmin (.inr a) c ρ w hmc
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inl (Or.inl (Or.inr ⟨a, ha, c, hc, hmv⟩))⟩
    · obtain ⟨v, hv, hmv⟩ := ihi i ρ w hmi
      exact ⟨v, hv, by simp only [Expr.mentions, Bool.or_eq_true, List.any_eq_true]; exact Or.inl (Or.inr ⟨i, hi, hmv⟩)⟩
    · obtain ⟨v, hv, hmv⟩ := ihM ρ w hM
      exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
  | quot _ _ a r iha ihr =>
    rw [Expr.rename.quot] at hm
    simp only [Expr.mentions, Bool.or_eq_true] at hm
    rcases hm with ha | hr
    · obtain ⟨v, hv, hmv⟩ := iha ρ w ha; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihr ρ w hr; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
  | quotMk _ _ a r x iha ihr ihx =>
    rw [Expr.rename.quotMk] at hm
    simp only [Expr.mentions, Bool.or_eq_true] at hm
    rcases hm with (ha | hr) | hx
    · obtain ⟨v, hv, hmv⟩ := iha ρ w ha; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihr ρ w hr; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihx ρ w hx; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
  | quotLift _ _ _ a r b f hf q iha ihr ihb ihf ihh ihq =>
    rw [Expr.rename.quotLift] at hm
    simp only [Expr.mentions, Bool.or_eq_true] at hm
    rcases hm with ((((ha | hr) | hb) | hf) | hh) | hq
    · obtain ⟨v, hv, hmv⟩ := iha ρ w ha; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihr ρ w hr; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihb ρ w hb; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihf ρ w hf; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihh ρ w hh; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihq ρ w hq; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
  | quotInd _ _ a r b hf q iha ihr ihb ihh ihq =>
    rw [Expr.rename.quotInd] at hm
    simp only [Expr.mentions, Bool.or_eq_true] at hm
    rcases hm with (((ha | hr) | hb) | hh) | hq
    · obtain ⟨v, hv, hmv⟩ := iha ρ w ha; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihr ρ w hr; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihb ρ w hb; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihh ρ w hh; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩
    · obtain ⟨v, hv, hmv⟩ := ihq ρ w hq; exact ⟨v, hv, by simp [Expr.mentions, hmv]⟩

private theorem reads_mentions_of_avoids_false {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n}
    (hr : Reads E R ρ ps hnd Ξ φ t e) :
    ∀ (i : Nat) (hi : i < n), t.avoids i = false → e.mentions ⟨n - 1 - i, by omega⟩ = true := by
  induction hr with
  | @bound n' _ _ _ j hj =>
    intro i hi hav
    simp only [Term.avoids, bne_eq_false_iff_eq] at hav
    subst hav; simp [Expr.mentions]
  | free _ => intro i _ hav; simp [Term.avoids] at hav
  | sort _ => intro i _ hav; simp [Term.avoids] at hav
  | const _ _ => intro i _ hav; simp [Term.avoids] at hav
  | natLit _ => intro i _ hav; simp [Term.avoids] at hav
  | strLit _ => intro i _ hav; simp [Term.avoids] at hav
  | app _ _ ihf iha =>
    intro i hi hav
    simp only [Term.avoids, Bool.and_eq_false_iff] at hav
    simp only [Expr.mentions, Bool.or_eq_true]
    rcases hav with hf | ha
    · exact Or.inl (ihf i hi hf)
    · exact Or.inr (iha i hi ha)
  | @lam n' _ _ _ _ _ _ _ _ _ ihd ihb =>
    intro i hi hav
    simp only [Term.avoids, Bool.and_eq_false_iff] at hav
    simp only [Expr.mentions, Bool.or_eq_true]
    rcases hav with hd | hb
    · exact Or.inl (ihd i hi hd)
    · have h := ihb (i + 1) (by omega) hb
      have hidx : (⟨n' + 1 - 1 - (i + 1), by omega⟩ : Var (n' + 1)) = (⟨n' - 1 - i, by omega⟩ : Var n').castSucc :=
        Fin.ext (by simp; omega)
      rw [hidx] at h; exact Or.inr h
  | @pi n' _ _ _ _ _ _ _ _ _ ihd ihb =>
    intro i hi hav
    simp only [Term.avoids, Bool.and_eq_false_iff] at hav
    simp only [Expr.mentions, Bool.or_eq_true]
    rcases hav with hd | hb
    · exact Or.inl (ihd i hi hd)
    · have h := ihb (i + 1) (by omega) hb
      have hidx : (⟨n' + 1 - 1 - (i + 1), by omega⟩ : Var (n' + 1)) = (⟨n' - 1 - i, by omega⟩ : Var n').castSucc :=
        Fin.ext (by simp; omega)
      rw [hidx] at h; exact Or.inr h
  | @letE n' _ _ _ _ _ _ _ _ _ _ _ _ iht ihv ihb =>
    intro i hi hav
    simp only [Term.avoids, Bool.and_eq_false_iff] at hav
    simp only [Expr.mentions, Bool.or_eq_true]
    rcases hav with (ht | hv) | hb
    · exact Or.inl (Or.inl (iht i hi ht))
    · exact Or.inl (Or.inr (ihv i hi hv))
    · have h := ihb (i + 1) (by omega) hb
      have hidx : (⟨n' + 1 - 1 - (i + 1), by omega⟩ : Var (n' + 1)) = (⟨n' - 1 - i, by omega⟩ : Var n').castSucc :=
        Fin.ext (by simp; omega)
      rw [hidx] at h; exact Or.inr h
  | proj _ _ _ _ _ _ _ _ _ ihs =>
    intro i hi hav
    have hm := ihs i hi hav
    simp [canonicalProjTerm, derivedProjTerm, Expr.mentions, hm]

/-! #### OpenTerm helpers for `bindRaw`, `piDomainAt`, `piBodyAt`, `avoids` -/

private def OpenTermH.abstractAt {Hd : Type} (x : Nat) (d : Nat) (e : OpenTermH Hd) : OpenTermH Hd :=
  e.mapVars (fun _ i => .bound i) (fun d' j => if j = x then .bound d' else .free j) d

private def OpenTermH.avoids {Hd : Type} : OpenTermH Hd → Nat → Bool
  | .bound j, i => j != i
  | .free _, _ => true
  | .sort _, _ => true
  | .const _ _, _ => true
  | .natLit _, _ => true
  | .strLit _, _ => true
  | .app f a, i => f.avoids i && a.avoids i
  | .lam d b, i => d.avoids i && b.avoids (i + 1)
  | .pi d b, i => d.avoids i && b.avoids (i + 1)
  | .letE ty v b, i => ty.avoids i && v.avoids i && b.avoids (i + 1)
  | .proj _ _ s, i => s.avoids i

private def OpenTermH.piDomainAt {Hd : Type} : OpenTermH Hd → Nat → Option (OpenTermH Hd)
  | .pi d _, 0 => some d
  | .pi _ b, k + 1 => b.piDomainAt k
  | _, _ => none

private def OpenTermH.piBodyAt {Hd : Type} : OpenTermH Hd → Nat → Option (OpenTermH Hd)
  | .pi _ b, 0 => some b
  | .pi _ b, k + 1 => b.piBodyAt k
  | _, _ => none

private theorem term_avoids_toOpen : ∀ (t : Term) (i : Nat), t.avoids i = t.toOpen.avoids i
  | .bound _, _ => rfl
  | .free _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .natLit _, _ => rfl
  | .strLit _, _ => rfl
  | .app f a, i => by simp [Term.avoids, Term.toOpen, OpenTermH.avoids, term_avoids_toOpen f i, term_avoids_toOpen a i]
  | .lam d b, i => by simp [Term.avoids, Term.toOpen, OpenTermH.avoids, term_avoids_toOpen d i, term_avoids_toOpen b (i + 1)]
  | .pi d b, i => by simp [Term.avoids, Term.toOpen, OpenTermH.avoids, term_avoids_toOpen d i, term_avoids_toOpen b (i + 1)]
  | .letE t v b, i => by simp [Term.avoids, Term.toOpen, OpenTermH.avoids, term_avoids_toOpen t i, term_avoids_toOpen v i, term_avoids_toOpen b (i + 1)]
  | .proj _ _ s, i => by simp [Term.avoids, Term.toOpen, OpenTermH.avoids, term_avoids_toOpen s i]

private theorem term_piDomainAt_toOpen : ∀ (t : Term) (k : Nat),
    (t.piDomainAt k).map Term.toOpen = t.toOpen.piDomainAt k
  | .pi d _, 0 => rfl
  | .pi _ b, k + 1 => term_piDomainAt_toOpen b k
  | .bound _, k | .free _, k | .sort _, k | .const _ _, k | .app _ _, k
  | .lam _ _, k | .letE _ _ _, k | .proj _ _ _, k | .natLit _, k | .strLit _, k => by
    cases k <;> rfl

private theorem term_piBodyAt_toOpen : ∀ (t : Term) (k : Nat),
    (t.piBodyAt k).map Term.toOpen = t.toOpen.piBodyAt k
  | .pi _ b, 0 => rfl
  | .pi _ b, k + 1 => term_piBodyAt_toOpen b k
  | .bound _, k | .free _, k | .sort _, k | .const _ _, k | .app _ _, k
  | .lam _ _, k | .letE _ _ _, k | .proj _ _ _, k | .natLit _, k | .strLit _, k => by
    cases k <;> rfl

private theorem openTerm_avoids_of_closedAt {Hd : Type} :
    ∀ (e : OpenTermH Hd) {d : Nat}, e.ClosedAt d → ∀ i, d ≤ i → e.avoids i = true
  | .bound j, d, h, i, hi => by
    simp only [OpenTermH.ClosedAt] at h
    simp [OpenTermH.avoids]; omega
  | .free _, _, _, _, _ | .sort _, _, _, _, _ | .const _ _, _, _, _, _
  | .natLit _, _, _, _, _ | .strLit _, _, _, _, _ => rfl
  | .app f a, d, ⟨hf, ha⟩, i, hi => by
    simp [OpenTermH.avoids, openTerm_avoids_of_closedAt f hf i hi, openTerm_avoids_of_closedAt a ha i hi]
  | .lam t b, d, ⟨ht, hb⟩, i, hi => by
    simp [OpenTermH.avoids, openTerm_avoids_of_closedAt t ht i hi, openTerm_avoids_of_closedAt b hb (i + 1) (by omega)]
  | .pi t b, d, ⟨ht, hb⟩, i, hi => by
    simp [OpenTermH.avoids, openTerm_avoids_of_closedAt t ht i hi, openTerm_avoids_of_closedAt b hb (i + 1) (by omega)]
  | .letE t v b, d, ⟨ht, hv, hb⟩, i, hi => by
    simp [OpenTermH.avoids, openTerm_avoids_of_closedAt t ht i hi, openTerm_avoids_of_closedAt v hv i hi,
      openTerm_avoids_of_closedAt b hb (i + 1) (by omega)]
  | .proj _ _ s, d, hs, i, hi => openTerm_avoids_of_closedAt s hs i hi

private theorem openTerm_abstractAt_avoids_eq {Hd : Type} (x : Nat) :
    ∀ (e : OpenTermH Hd) (d : Nat),
      (e.abstractAt x d).avoids d = (e.avoids d && !e.freeIn x)
  | .bound j, d => by simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.avoids, OpenTermH.freeIn]
  | .free y, d => by
    by_cases h : y = x <;> simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.avoids, OpenTermH.freeIn, h]
  | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, d => by
    have h1 : (OpenTermH.app f a).abstractAt x d = .app (f.abstractAt x d) (a.abstractAt x d) := rfl
    rw [h1]
    simp only [OpenTermH.avoids, OpenTermH.freeIn, openTerm_abstractAt_avoids_eq x f d, openTerm_abstractAt_avoids_eq x a d]
    cases f.avoids d <;> cases a.avoids d <;> cases f.freeIn x <;> cases a.freeIn x <;> rfl
  | .lam t b, d => by
    have h1 : (OpenTermH.lam t b).abstractAt x d = .lam (t.abstractAt x d) (b.abstractAt x (d + 1)) := rfl
    rw [h1]
    simp only [OpenTermH.avoids, OpenTermH.freeIn, openTerm_abstractAt_avoids_eq x t d, openTerm_abstractAt_avoids_eq x b (d + 1)]
    cases t.avoids d <;> cases b.avoids (d + 1) <;> cases t.freeIn x <;> cases b.freeIn x <;> rfl
  | .pi t b, d => by
    have h1 : (OpenTermH.pi t b).abstractAt x d = .pi (t.abstractAt x d) (b.abstractAt x (d + 1)) := rfl
    rw [h1]
    simp only [OpenTermH.avoids, OpenTermH.freeIn, openTerm_abstractAt_avoids_eq x t d, openTerm_abstractAt_avoids_eq x b (d + 1)]
    cases t.avoids d <;> cases b.avoids (d + 1) <;> cases t.freeIn x <;> cases b.freeIn x <;> rfl
  | .letE t v b, d => by
    have h1 : (OpenTermH.letE t v b).abstractAt x d = .letE (t.abstractAt x d) (v.abstractAt x d) (b.abstractAt x (d + 1)) := rfl
    rw [h1]
    simp only [OpenTermH.avoids, OpenTermH.freeIn, openTerm_abstractAt_avoids_eq x t d, openTerm_abstractAt_avoids_eq x v d,
      openTerm_abstractAt_avoids_eq x b (d + 1)]
    cases t.avoids d <;> cases v.avoids d <;> cases b.avoids (d + 1) <;>
      cases t.freeIn x <;> cases v.freeIn x <;> cases b.freeIn x <;> rfl
  | .proj _ _ s, d => openTerm_abstractAt_avoids_eq x s d

private theorem openTerm_abstractAt_avoids_ne {Hd : Type} (x : Nat) :
    ∀ (e : OpenTermH Hd) (d i : Nat), i ≠ d →
      (e.abstractAt x d).avoids i = e.avoids i
  | .bound _, _, _, _ => rfl
  | .free y, d, i, hne => by
    by_cases h : y = x <;> simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.avoids, h, hne.symm]
  | .sort _, _, _, _ | .const _ _, _, _, _ | .natLit _, _, _, _ | .strLit _, _, _, _ => rfl
  | .app f a, d, i, hne => by
    have h1 : (OpenTermH.app f a).abstractAt x d = .app (f.abstractAt x d) (a.abstractAt x d) := rfl
    rw [h1]; simp only [OpenTermH.avoids, openTerm_abstractAt_avoids_ne x f d i hne, openTerm_abstractAt_avoids_ne x a d i hne]
  | .lam t b, d, i, hne => by
    have h1 : (OpenTermH.lam t b).abstractAt x d = .lam (t.abstractAt x d) (b.abstractAt x (d + 1)) := rfl
    rw [h1]; simp only [OpenTermH.avoids, openTerm_abstractAt_avoids_ne x t d i hne, openTerm_abstractAt_avoids_ne x b (d + 1) (i + 1) (by omega)]
  | .pi t b, d, i, hne => by
    have h1 : (OpenTermH.pi t b).abstractAt x d = .pi (t.abstractAt x d) (b.abstractAt x (d + 1)) := rfl
    rw [h1]; simp only [OpenTermH.avoids, openTerm_abstractAt_avoids_ne x t d i hne, openTerm_abstractAt_avoids_ne x b (d + 1) (i + 1) (by omega)]
  | .letE t v b, d, i, hne => by
    have h1 : (OpenTermH.letE t v b).abstractAt x d = .letE (t.abstractAt x d) (v.abstractAt x d) (b.abstractAt x (d + 1)) := rfl
    rw [h1]; simp only [OpenTermH.avoids, openTerm_abstractAt_avoids_ne x t d i hne, openTerm_abstractAt_avoids_ne x v d i hne,
      openTerm_abstractAt_avoids_ne x b (d + 1) (i + 1) (by omega)]
  | .proj _ _ s, d, i, hne => openTerm_abstractAt_avoids_ne x s d i hne

private theorem openTerm_abstractAt_freeIn_ne {Hd : Type} {x y : Nat} (hne : y ≠ x) :
    ∀ (e : OpenTermH Hd) (d : Nat), (e.abstractAt x d).freeIn y = e.freeIn y
  | .bound _, _ => rfl
  | .free z, d => by
    by_cases hzx : z = x
    · subst hzx; simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn, hne.symm]
    · simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.freeIn, hzx]
  | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, d => by
    have h1 : (OpenTermH.app f a).abstractAt x d = .app (f.abstractAt x d) (a.abstractAt x d) := rfl
    rw [h1]; simp only [OpenTermH.freeIn, openTerm_abstractAt_freeIn_ne hne f d, openTerm_abstractAt_freeIn_ne hne a d]
  | .lam t b, d => by
    have h1 : (OpenTermH.lam t b).abstractAt x d = .lam (t.abstractAt x d) (b.abstractAt x (d + 1)) := rfl
    rw [h1]; simp only [OpenTermH.freeIn, openTerm_abstractAt_freeIn_ne hne t d, openTerm_abstractAt_freeIn_ne hne b (d + 1)]
  | .pi t b, d => by
    have h1 : (OpenTermH.pi t b).abstractAt x d = .pi (t.abstractAt x d) (b.abstractAt x (d + 1)) := rfl
    rw [h1]; simp only [OpenTermH.freeIn, openTerm_abstractAt_freeIn_ne hne t d, openTerm_abstractAt_freeIn_ne hne b (d + 1)]
  | .letE t v b, d => by
    have h1 : (OpenTermH.letE t v b).abstractAt x d = .letE (t.abstractAt x d) (v.abstractAt x d) (b.abstractAt x (d + 1)) := rfl
    rw [h1]; simp only [OpenTermH.freeIn, openTerm_abstractAt_freeIn_ne hne t d, openTerm_abstractAt_freeIn_ne hne v d,
      openTerm_abstractAt_freeIn_ne hne b (d + 1)]
  | .proj _ _ s, d => openTerm_abstractAt_freeIn_ne hne s d

private theorem openTerm_abstractAt_piDomainAt {Hd : Type} (x : Nat) :
    ∀ (e : OpenTermH Hd) (d k : Nat),
      (e.abstractAt x d).piDomainAt k = (e.piDomainAt k).map (OpenTermH.abstractAt x (d + k))
  | .pi t _, d, 0 => by simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.piDomainAt]
  | .pi _ b, d, k + 1 => by
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.piDomainAt]
    have h := openTerm_abstractAt_piDomainAt x b (d + 1) k
    simpa [OpenTermH.abstractAt, show d + 1 + k = d + (k + 1) by omega] using h
  | .bound _, _, k | .free _, _, k | .sort _, _, k | .const _ _, _, k | .app _ _, _, k
  | .lam _ _, _, k | .letE _ _ _, _, k | .proj _ _ _, _, k | .natLit _, _, k | .strLit _, _, k => by
    cases k <;> simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.piDomainAt] <;> split <;> rfl

private theorem openTerm_abstractAt_piBodyAt {Hd : Type} (x : Nat) :
    ∀ (e : OpenTermH Hd) (d k : Nat),
      (e.abstractAt x d).piBodyAt k = (e.piBodyAt k).map (OpenTermH.abstractAt x (d + k + 1))
  | .pi _ b, d, 0 => by simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.piBodyAt]
  | .pi _ b, d, k + 1 => by
    simp only [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.piBodyAt]
    have h := openTerm_abstractAt_piBodyAt x b (d + 1) k
    simpa [OpenTermH.abstractAt, show d + 1 + k + 1 = d + (k + 1) + 1 by omega] using h
  | .bound _, _, k | .free _, _, k | .sort _, _, k | .const _ _, _, k | .app _ _, _, k
  | .lam _ _, _, k | .letE _ _ _, _, k | .proj _ _ _, _, k | .natLit _, _, k | .strLit _, _, k => by
    cases k <;> simp [OpenTermH.abstractAt, OpenTermH.mapVars, OpenTermH.piBodyAt] <;> split <;> rfl

private def abstractPrefix {Hd : Type} : List Nat → Nat → OpenTermH Hd → OpenTermH Hd
  | [], _, e => e
  | x :: xs, d, e => (abstractPrefix xs d e).abstractAt x (d + xs.length)

private theorem openTerm_bindRaw_piDomainAt {Hd : Type} :
    ∀ (bs : List (OpenBinderH Hd)) (body : OpenTermH Hd) (k : Nat) (hk : k < bs.length),
      (OpenTermH.bindRaw false bs body).piDomainAt k =
        some (abstractPrefix ((bs.take k).map Prod.fst) 0 (bs[k]'hk).2)
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | (x, A) :: bs, body, 0, _ => by
    simp [OpenTermH.bindRaw, OpenTermH.piDomainAt, abstractPrefix]
  | (x, A) :: bs, body, k + 1, hk => by
    have hk' : k < bs.length := Nat.lt_of_succ_lt_succ hk
    change (OpenTermH.pi A ((OpenTermH.bindRaw false bs body).abstractAt x 0)).piDomainAt (k + 1) = _
    simp only [OpenTermH.piDomainAt, openTerm_abstractAt_piDomainAt,
      openTerm_bindRaw_piDomainAt bs body k hk', Option.map_some, Nat.zero_add]
    simp [abstractPrefix, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk')]

private theorem openTerm_bindRaw_piBodyAt {Hd : Type} :
    ∀ (bs : List (OpenBinderH Hd)) (body : OpenTermH Hd) (k : Nat) (_hk : k < bs.length),
      (OpenTermH.bindRaw false bs body).piBodyAt k =
        some (abstractPrefix ((bs.take (k + 1)).map Prod.fst) 0
          (OpenTermH.bindRaw false (bs.drop (k + 1)) body))
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | (x, A) :: bs, body, 0, _ => by
    simp [OpenTermH.bindRaw, OpenTermH.piBodyAt, abstractPrefix, OpenTermH.abstractOne, OpenTermH.abstractAt]
  | (x, A) :: bs, body, k + 1, hk => by
    have hk' : k < bs.length := Nat.lt_of_succ_lt_succ hk
    change (OpenTermH.pi A ((OpenTermH.bindRaw false bs body).abstractAt x 0)).piBodyAt (k + 1) = _
    simp only [OpenTermH.piBodyAt, openTerm_abstractAt_piBodyAt,
      openTerm_bindRaw_piBodyAt bs body k hk', Option.map_some, Nat.zero_add]
    simp [abstractPrefix, List.length_take, Nat.min_eq_left hk']

private theorem openTerm_bindRaw_append {Hd : Type} (bs₁ bs₂ : List (OpenBinderH Hd)) (body : OpenTermH Hd) :
    OpenTermH.bindRaw false (bs₁ ++ bs₂) body = OpenTermH.bindRaw false bs₁ (OpenTermH.bindRaw false bs₂ body) := by
  simp [OpenTermH.bindRaw, List.foldr_append]

private theorem abstractPrefix_avoids_get {Hd : Type} :
    ∀ (xs : List Nat) (_hnd : xs.Nodup) (d : Nat) (e : OpenTermH Hd)
      (_hcl : e.ClosedAt d) (j : Nat) (hj : j < xs.length),
      (abstractPrefix xs d e).avoids (d + (xs.length - 1 - j)) = !e.freeIn (xs[j]'hj)
  | [], _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | x :: xs, hnd, d, e, hcl, 0, _ => by
    rw [List.nodup_cons] at hnd
    simp only [abstractPrefix, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero]
    rw [openTerm_abstractAt_avoids_eq]
    have hav : (abstractPrefix xs d e).avoids (d + xs.length) = true := by
      have hgen : ∀ (ys : List Nat) (i : Nat), d + ys.length ≤ i →
          (abstractPrefix ys d e).avoids i = true := by
        intro ys; induction ys with
        | nil => intro i hi; exact openTerm_avoids_of_closedAt e hcl i (by omega)
        | cons y ys ih =>
          intro i hi
          simp only [abstractPrefix]
          rw [openTerm_abstractAt_avoids_ne y _ (d + ys.length) i (by simp at hi; omega)]
          exact ih i (by simp at hi; omega)
      exact hgen xs (d + xs.length) le_rfl
    have hfr : (abstractPrefix xs d e).freeIn x = e.freeIn x := by
      have hgen : ∀ (ys : List Nat), x ∉ ys → (abstractPrefix ys d e).freeIn x = e.freeIn x := by
        intro ys; induction ys with
        | nil => intro _; rfl
        | cons y ys ih =>
          intro hnot
          have hne : x ≠ y := fun h => hnot (h ▸ List.mem_cons_self)
          have hnot' : x ∉ ys := fun h => hnot (List.mem_cons_of_mem y h)
          simp only [abstractPrefix, openTerm_abstractAt_freeIn_ne hne, ih hnot']
      exact hgen xs hnd.1
    simp [hav, hfr]
  | x :: xs, hnd, d, e, hcl, j + 1, hj => by
    rw [List.nodup_cons] at hnd
    have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
    have hidx : d + ((x :: xs).length - 1 - (j + 1)) = d + (xs.length - 1 - j) := by simp; omega
    simp only [abstractPrefix, hidx, List.getElem_cons_succ]
    rw [openTerm_abstractAt_avoids_ne x _ (d + xs.length) (d + (xs.length - 1 - j)) (by omega)]
    exact abstractPrefix_avoids_get xs hnd.2 d e hcl j hj'

private theorem piDomainAt_of_bindRaw {t : Term} {ps fs : List OpenBinderT} {ret : OpenTerm}
    (hbind : t.toOpen = OpenTermH.bindRaw false ps (OpenTermH.bindRaw false fs ret))
    (k : Nat) (hk : k < fs.length) :
    ∃ d : Term, t.piDomainAt (ps.length + k) = some d ∧
      d.toOpen = abstractPrefix (ps.map Prod.fst ++ (fs.take k).map Prod.fst) 0 (fs[k]'hk).2 := by
  have h1 := term_piDomainAt_toOpen t (ps.length + k)
  rw [hbind, ← openTerm_bindRaw_append, openTerm_bindRaw_piDomainAt (ps ++ fs) ret (ps.length + k)
    (by simp; omega)] at h1
  cases hdm : t.piDomainAt (ps.length + k) with
  | none => simp [hdm] at h1
  | some d =>
    simp only [hdm, Option.map_some, Option.some.injEq] at h1
    refine ⟨d, rfl, ?_⟩
    rw [h1]
    have htake : ((ps ++ fs).take (ps.length + k)).map Prod.fst = ps.map Prod.fst ++ (fs.take k).map Prod.fst := by
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.map_append]
    have hget : (ps ++ fs)[ps.length + k]'(by simp; omega) = fs[k]'hk := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    rw [htake, hget]

private theorem directSupportT_iff_raw {t : Term} {ps fs : List OpenBinderT} {ret : OpenTerm}
    (hbind : t.toOpen = OpenTermH.bindRaw false ps (OpenTermH.bindRaw false fs ret))
    (hnd : (ps.map Prod.fst ++ fs.map Prod.fst).Nodup)
    (hcl : ∀ f ∈ fs, f.2.ClosedAt 0)
    (k : Nat) (hk : k < fs.length) (j : Nat) :
    j ∈ directSupportT fs k ↔
      j < k ∧ ∃ d : Term, t.piDomainAt (ps.length + k) = some d ∧ d.avoids (k - 1 - j) = false := by
  obtain ⟨d, hdm, hdOpen⟩ := piDomainAt_of_bindRaw hbind k hk
  constructor
  · intro hj
    have hlt := mem_directSupportT hj
    simp only [directSupportT, List.mem_filter, List.mem_range] at hj
    have hfr : (fs[k]'hk).2.freeIn (fs[j]'(by omega)).1 = true := by
      simpa [List.getElem?_eq_getElem (by omega : j < fs.length), List.getElem?_eq_getElem hk] using hj.2
    refine ⟨hlt, d, hdm, ?_⟩
    rw [term_avoids_toOpen, hdOpen]
    have hndK : (ps.map Prod.fst ++ (fs.take k).map Prod.fst).Nodup :=
      hnd.sublist (List.Sublist.append (List.Sublist.refl _) ((List.take_sublist k fs).map _))
    have hlenK : (ps.map Prod.fst ++ (fs.take k).map Prod.fst).length = ps.length + k := by
      simp [List.length_take, Nat.min_eq_left hk.le]
    have hidx : 0 + ((ps.map Prod.fst ++ (fs.take k).map Prod.fst).length - 1 - (ps.length + j)) = k - 1 - j := by
      rw [hlenK]; omega
    have hget : (ps.map Prod.fst ++ (fs.take k).map Prod.fst)[ps.length + j]'(by rw [hlenK]; omega) =
        (fs[j]'(by omega)).1 := by
      rw [List.getElem_append_right (by simp)]
      simp [List.getElem_take]
    have hav := abstractPrefix_avoids_get (ps.map Prod.fst ++ (fs.take k).map Prod.fst) hndK 0
      (fs[k]'hk).2 (hcl _ (List.getElem_mem hk)) (ps.length + j) (by rw [hlenK]; omega)
    rw [hidx, hget, hfr] at hav
    exact hav
  · rintro ⟨hlt, d', hdm', hav'⟩
    rw [hdm] at hdm'; injection hdm' with hdd; subst hdd
    rw [term_avoids_toOpen, hdOpen] at hav'
    have hndK : (ps.map Prod.fst ++ (fs.take k).map Prod.fst).Nodup :=
      hnd.sublist (List.Sublist.append (List.Sublist.refl _) ((List.take_sublist k fs).map _))
    have hlenK : (ps.map Prod.fst ++ (fs.take k).map Prod.fst).length = ps.length + k := by
      simp [List.length_take, Nat.min_eq_left hk.le]
    have hidx : 0 + ((ps.map Prod.fst ++ (fs.take k).map Prod.fst).length - 1 - (ps.length + j)) = k - 1 - j := by
      rw [hlenK]; omega
    have hget : (ps.map Prod.fst ++ (fs.take k).map Prod.fst)[ps.length + j]'(by rw [hlenK]; omega) =
        (fs[j]'(by omega)).1 := by
      rw [List.getElem_append_right (by simp)]
      simp [List.getElem_take]
    have hav := abstractPrefix_avoids_get (ps.map Prod.fst ++ (fs.take k).map Prod.fst) hndK 0
      (fs[k]'hk).2 (hcl _ (List.getElem_mem hk)) (ps.length + j) (by rw [hlenK]; omega)
    rw [hidx, hget] at hav
    rw [hav] at hav'
    have hfr : (fs[k]'hk).2.freeIn (fs[j]'(by omega)).1 = true := by
      cases h : (fs[k]'hk).2.freeIn (fs[j]'(by omega)).1 <;> simp [h] at hav' ⊢
    simp only [directSupportT, List.mem_filter, List.mem_range]
    exact ⟨hlt, by simpa [List.getElem?_eq_getElem (by omega : j < fs.length), List.getElem?_eq_getElem hk] using hfr⟩

/-- Support consists of direct dependencies and their transitive supports. -/
theorem mem_supportOfT_iff (fs : List OpenBinderT) :
    ∀ (g j : Nat),
      j ∈ supportOfT fs g ↔
        j ∈ directSupportT fs g ∨ ∃ j' ∈ directSupportT fs g, j ∈ supportOfT fs j' := by
  intro g j
  conv_lhs => unfold supportOfT
  rw [List.mem_mergeSort, List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨⟨j', hj'⟩, _, hmem⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact Or.inl hj'
    · exact Or.inr ⟨j', hj', hmem'⟩
  · rintro (hj | ⟨j', hj', hmem⟩)
    · exact ⟨⟨j, hj⟩, List.mem_attach _ _, List.mem_cons_self⟩
    · exact ⟨⟨j', hj'⟩, List.mem_attach _ _, List.mem_cons_of_mem j' hmem⟩

private theorem mem_supportOfT_lt (fs : List OpenBinderT) :
    ∀ (g j : Nat), j ∈ supportOfT fs g → j < g := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro j hj
    rw [mem_supportOfT_iff] at hj
    rcases hj with hdir | ⟨j', hj', hsub⟩
    · exact mem_directSupportT hdir
    · have hj'lt := mem_directSupportT hj'
      exact Nat.lt_trans (ih j' hj'lt j hsub) hj'lt

private theorem supportOfT_nodup (fs : List OpenBinderT) (g : Nat) : (supportOfT fs g).Nodup := by
  unfold supportOfT
  exact (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr (List.nodup_dedup _)

private theorem supportOfT_pairwise_lt (fs : List OpenBinderT) (g : Nat) :
    (supportOfT fs g).Pairwise (· < ·) := by
  have hle : (supportOfT fs g).Pairwise (fun a b => decide (a ≤ b) = true) := by
    unfold supportOfT
    exact List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have hnd := supportOfT_nodup fs g
  have hgo : ∀ {l : List Nat}, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
    intro l hp hnd; induction l with
    | nil => exact .nil
    | cons a l ih =>
      rw [List.pairwise_cons] at hp ⊢
      rw [List.nodup_cons] at hnd
      exact ⟨fun b hb => Nat.lt_of_le_of_ne (hp.1 b hb) (fun h => hnd.1 (h ▸ hb)), ih hp.2 hnd.2⟩
  exact hgo (by simpa [decide_eq_true_eq] using hle) hnd

/-- Forgetting the bounds on the selected field indices recovers the ordered support. -/
theorem supportFinsT_map_val (fs : List OpenBinderT) (g : Nat) :
    (supportFinsT fs g).map Fin.val = supportOfT fs g := by
  unfold supportFinsT
  have hgen : ∀ (l : List Nat), (∀ x ∈ l, x < g) →
      (l.filterMap fun j => if hj : j < g then some (⟨j, hj⟩ : Fin g) else none).map Fin.val = l := by
    intro l hl; induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : x < g := hl x List.mem_cons_self
      simp only [List.filterMap_cons, hx, ↓reduceDIte, List.map_cons]
      exact congrArg (x :: ·) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))
  exact hgen (supportOfT fs g) (mem_supportOfT_lt fs g)

/-- Support positions select earlier fields in strictly increasing order. -/
theorem supportFinsT_strictMono (fs : List OpenBinderT) (g : Nat) :
    ∀ (i j : Fin (supportFinsT fs g).length), i < j → (supportFinsT fs g)[i] < (supportFinsT fs g)[j] := by
  intro i j hij
  have hpw := supportOfT_pairwise_lt fs g
  rw [← supportFinsT_map_val fs g] at hpw
  have h := List.pairwise_iff_getElem.mp hpw i.val j.val (by simp) (by simp) hij
  simpa using h

/-- The support of a selected field is contained in the support of the selecting field. -/
theorem supportOfT_trans (fs : List OpenBinderT) :
    ∀ (g j' j : Nat), j' ∈ supportOfT fs g → j ∈ supportOfT fs j' → j ∈ supportOfT fs g := by
  intro g
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    intro j' j hj' hj
    rw [mem_supportOfT_iff] at hj' ⊢
    rcases hj' with hdir | ⟨k, hk, hkj'⟩
    · exact Or.inr ⟨j', hdir, hj⟩
    · exact Or.inr ⟨k, hk, ih k (mem_directSupportT hk) j' j hkj' hj⟩

private theorem mem_supportOfT_iff_rawSupport {t : Term} {ps fs : List OpenBinderT} {ret : OpenTerm}
    (hbind : t.toOpen = OpenTermH.bindRaw false ps (OpenTermH.bindRaw false fs ret))
    (hnd : (ps.map Prod.fst ++ fs.map Prod.fst).Nodup)
    (hcl : ∀ f ∈ fs, f.2.ClosedAt 0)
    (g : Nat) (hg : g < fs.length) (j : Nat) :
    j ∈ supportOfT fs g ↔ Term.RawSupport t ps.length g j := by
  constructor
  · intro hj
    induction g using Nat.strong_induction_on generalizing j with
    | ind g ih =>
      rw [mem_supportOfT_iff] at hj
      rcases hj with hdir | ⟨j', hj', hsub⟩
      · obtain ⟨hlt, d, hdm, hav⟩ := (directSupportT_iff_raw hbind hnd hcl g hg j).mp hdir
        exact .direct hlt hdm hav
      · have hj'lt := mem_directSupportT hj'
        have hr1 : Term.RawSupport t ps.length g j' :=
          let ⟨hlt, d, hdm, hav⟩ := (directSupportT_iff_raw hbind hnd hcl g hg j').mp hj'
          .direct hlt hdm hav
        have hr2 : Term.RawSupport t ps.length j' j := ih j' hj'lt (Nat.lt_trans hj'lt hg) j hsub
        -- Compose `RawSupport t np g j'` with `RawSupport t np j' j`:
        have hcomp : ∀ {a b c : Nat}, Term.RawSupport t ps.length a b → Term.RawSupport t ps.length b c →
            Term.RawSupport t ps.length a c := by
          intro a b c h1 h2; induction h2 with
          | direct hlt hdm hav => exact .trans h1 hlt hdm hav
          | trans _ hlt hdm hav ih2 => exact .trans ih2 hlt hdm hav
        exact hcomp hr1 hr2
  · intro hr
    induction hr with
    | @direct j d hlt hdm hav =>
      rw [mem_supportOfT_iff]
      exact Or.inl ((directSupportT_iff_raw hbind hnd hcl g hg j).mpr ⟨hlt, d, hdm, hav⟩)
    | @trans j j' d hr1 hlt hdm hav ih =>
      have hj'lt := mem_supportOfT_lt fs g j' ih
      have hdir : j ∈ directSupportT fs j' :=
        (directSupportT_iff_raw hbind hnd hcl j' (Nat.lt_trans hj'lt hg) j).mpr ⟨hlt, d, hdm, hav⟩
      exact supportOfT_trans fs g j' j ih ((mem_supportOfT_iff fs j' j).mpr (Or.inl hdir))

private theorem rawUses_of_piDomainAt {t : Term} {ps fs : List OpenBinderT} {ret : OpenTerm}
    (_hbind : t.toOpen = OpenTermH.bindRaw false ps (OpenTermH.bindRaw false fs ret))
    {k j : Nat} (_hk : k < fs.length) (hjk : j < k)
    {d : Term} (hdm : t.piDomainAt (ps.length + k) = some d)
    (hav : d.avoids (k - 1 - j) = false) :
    t.rawUses ps.length j := by
  -- Extract `piBodyAt (ps.length + j)` and notice its `(k - 1 - j)`-th leading pi domain is `d`!
  have hpi : ∀ (u : Term) (n m : Nat) (d₀ : Term),
      u.piDomainAt (n + 1 + m) = some d₀ →
      ∃ b, u.piBodyAt n = some b ∧ b.piDomainAt m = some d₀ := by
    intro u n; induction n generalizing u with
    | zero =>
      intro m d₀ h
      cases u with
      | pi _ b => exact ⟨b, rfl, by simpa [Term.piDomainAt, show 0 + 1 + m = m + 1 by omega] using h⟩
      | _ => simp [Term.piDomainAt] at h
    | succ n ih =>
      intro m d₀ h
      cases u with
      | pi _ b =>
        have h' : b.piDomainAt (n + 1 + m) = some d₀ := by
          simpa [Term.piDomainAt, show n + 1 + 1 + m = (n + 1 + m) + 1 by omega] using h
        exact ih b m d₀ h'
      | _ => simp [Term.piDomainAt] at h
  have hdom_av : ∀ (b : Term) (m : Nat) (d₀ : Term),
      b.piDomainAt m = some d₀ → d₀.avoids m = false → b.avoids 0 = false := by
    intro b m; induction m generalizing b with
    | zero =>
      intro d₀ hd ha; cases b with
      | pi d' _ =>
        simp only [Term.piDomainAt, Option.some.injEq] at hd; subst hd
        simp [Term.avoids, ha]
      | _ => simp [Term.piDomainAt] at hd
    | succ m ih =>
      intro d₀ hd ha; cases b with
      | pi _ b' =>
        have h1 : ∀ (x : Term) (k i : Nat) (d' : Term),
            x.piDomainAt k = some d' → d'.avoids (i + k) = false → x.avoids i = false := by
          intro x k; induction k generalizing x with
          | zero =>
            intro i d' h' ha'; cases x with
            | pi d'' _ =>
              simp only [Term.piDomainAt, Option.some.injEq] at h'; subst h'
              simp only [Nat.add_zero] at ha'
              simp [Term.avoids, ha']
            | _ => simp [Term.piDomainAt] at h'
          | succ k ihk =>
            intro i d' h' ha'; cases x with
            | pi _ x' =>
              have := ihk x' (i + 1) d' h' (by simpa [show i + 1 + k = i + (k + 1) by omega] using ha')
              simp [Term.avoids, this]
            | _ => simp [Term.piDomainAt] at h'
        have := h1 b' m 1 d₀ hd (by simpa [show 1 + m = m + 1 by omega] using ha)
        simp [Term.avoids, this]
      | _ => simp [Term.piDomainAt] at hd
  have heq : ps.length + k = (ps.length + j) + 1 + (k - 1 - j) := by omega
  rw [heq] at hdm
  obtain ⟨b, hb, hbd⟩ := hpi t (ps.length + j) (k - 1 - j) d hdm
  exact ⟨b, hb, hdom_av b (k - 1 - j) d hbd hav⟩

private theorem rawUses_of_rawSupport {t : Term} {ps fs : List OpenBinderT} {ret : OpenTerm}
    (hbind : t.toOpen = OpenTermH.bindRaw false ps (OpenTermH.bindRaw false fs ret))
    {g j : Nat} (hg : g < fs.length) (hr : Term.RawSupport t ps.length g j) :
    t.rawUses ps.length j := by
  induction hr with
  | @direct j d hlt hdm hav => exact rawUses_of_piDomainAt hbind hg hlt hdm hav
  | @trans j j' d hr1 hlt hdm hav _ =>
    have hltOfSup : ∀ {a b : Nat}, Term.RawSupport t ps.length a b → b < a := by
      intro a b h; induction h with
      | direct h _ _ => exact h
      | trans _ h _ _ ih => exact Nat.lt_trans h ih
    exact rawUses_of_piDomainAt hbind (Nat.lt_trans (hltOfSup hr1) hg) hlt hdm hav

private theorem pi_avoids_find_dom : ∀ (len : Nat) (x tailFull : Term) (i : Nat),
    (∀ j < len, (x.piDomainAt j).isSome) →
    x.avoids i = false →
    piBodyOpt x len = some tailFull →
    tailFull.avoids (i + len) = true →
    ∃ j < len, ∃ d, x.piDomainAt j = some d ∧ d.avoids (i + j) = false
  | 0, x, tailFull, i, _, hav, htail, htv => by
    injection htail with hx; subst hx; simp at htv; rw [htv] at hav; cases hav
  | len + 1, x, tailFull, i, hpis, hav, htail, htv => by
    cases x with
    | pi d b =>
      simp only [Term.avoids, Bool.and_eq_false_iff] at hav
      rcases hav with hd | hb
      · exact ⟨0, Nat.zero_lt_succ _, d, rfl, by simpa using hd⟩
      · have htail' : piBodyOpt b len = some tailFull := by cases len <;> exact htail
        obtain ⟨j, hj, d', hdm', hav'⟩ := pi_avoids_find_dom len b tailFull (i + 1)
          (fun j hj => by
            have hp := hpis (j + 1) (Nat.succ_lt_succ hj)
            simpa [Term.piDomainAt] using hp) hb htail'
          (by simpa [show i + 1 + len = i + (len + 1) by omega] using htv)
        exact ⟨j + 1, Nat.succ_lt_succ hj, d', hdm', by simpa [show i + (j + 1) = i + 1 + j by omega] using hav'⟩
    | _ => have := hpis 0 (Nat.zero_lt_succ _); simp [Term.piDomainAt] at this

private theorem piBodyAt_shiftDom : ∀ (n : Nat) (x : Term) (j : Nat) (b : Term),
    x.piBodyAt n = some b → b.piDomainAt j = x.piDomainAt (n + 1 + j)
  | 0, x, j, b, hb => by
    cases x with
    | pi _ x' =>
      simp only [Term.piBodyAt, Option.some.injEq] at hb; subst hb
      simp [Term.piDomainAt, show 0 + 1 + j = j + 1 by omega]
    | _ => simp [Term.piBodyAt] at hb
  | n + 1, x, j, b, hb => by
    cases x with
    | pi _ x' =>
      have := piBodyAt_shiftDom n x' j b hb
      simpa [Term.piDomainAt, show n + 1 + 1 + j = (n + 1 + j) + 1 by omega] using this
    | _ => simp [Term.piBodyAt] at hb

private theorem piBodyAt_shiftBody (x : Term) (n l : Nat) (b : Term) (hb : x.piBodyAt n = some b) :
    piBodyOpt b l = x.piBodyAt (n + l) := by
  cases l with
  | zero => simpa [piBodyOpt] using hb.symm
  | succ l' =>
    induction n generalizing x with
    | zero =>
      cases x with
      | pi _ x' =>
        simp only [Term.piBodyAt, Option.some.injEq] at hb; subst hb
        simp [piBodyOpt, Term.piBodyAt]
      | _ => simp [Term.piBodyAt] at hb
    | succ n ihn =>
      cases x with
      | pi _ x' =>
        have h1 : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂) (x : Term), x.piBodyAt n₁ = x.piBodyAt n₂ := by
          intro _ _ h _; rw [h]
        rw [h1 (show n + 1 + (l' + 1) = (n + (l' + 1)) + 1 by omega)]
        exact ihn x' hb
      | _ => simp [Term.piBodyAt] at hb

/-- For a qualifying primary constructor, `t.rawUses np f ↔ SrcFieldMentioned (dec.srcFields (.inl s) c) f`. -/
theorem blockOf_rawUses_iff_srcFieldMentioned (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin ((b.types[s]).ctors.length))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s) :
    let dec := blockDecor P b syn bev
    let t := ((b.types[s]).ctors[c]).sig.type
    ∀ (f : Nat) (_ : f < (blockSig P b syn bev).allCtorArity (.inl s) c),
      t.rawUses (blockSig P b syn bev).nparams f ↔ SrcFieldMentioned (dec.srcFields (.inl s) c) f := by
  intro dec t f hf
  let p := b.types.length
  let r := syn.registry.length
  let ev := bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))
  let pubEv := bev.pubCtor s c
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := by
    dsimp [blockSig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]
    exact ev.ordFields_add_recFields
  have hfEv : f < ev.nf := by omega
  have hfPub : f < pubEv.nf := by rw [bev.nf_eq s c]; exact hfEv
  have hPubLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hPubRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hP_len : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPsLen : (syn.pubParams s c).length = bev.fe.np := by
    have := congrArg List.length hPubLay.1; simp [hP_len, ← bev.np_eq] at this; exact this
  have hFsLen : (syn.pubFields s c).length = pubEv.nf := (bev.dims_pub s c).symm
  have hbind : t.toOpen = OpenTermH.bindRaw false (syn.pubParams s c)
      (OpenTermH.bindRaw false (syn.pubFields s c) (syn.pubRet s c)) := by
    simpa [t, hPubRoot] using hPubLay.2.1
  have hnd : ((syn.pubParams s c).map Prod.fst ++ (syn.pubFields s c).map Prod.fst).Nodup := by
    rw [hPubLay.1]; exact hPubLay.2.2.2.1
  have hcl : ∀ x ∈ syn.pubFields s c, x.2.ClosedAt 0 := hPubLay.2.2.2.2.2.1
  have haxEntry : ∀ {ζ₀ ζ₁ : Sigs} {ℓ₀ k' ℓ a b' p' : Nat} (pre : ζ₀ ⟶ ζ₁)
      (target : Fin k' → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
      (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k') ℓ a b') (h1 : a ≤ p') (h2 : p' < b'),
      (axMapCtx pre target Δ).entry h1 h2 = axMap pre target (Δ.entry h1 h2) := by
    intro ζ₀ ζ₁ ℓ₀ k' ℓ a b' p' pre target Δ
    induction Δ with
    | nil => intro h1 h2; omega
    | @snoc n Δ' A ih =>
      intro h1 h2
      by_cases hpn : p' = n
      · subst hpn; simp [axMapCtx, Tele.map, Ctx.entry]
      · have hlt : p' < n := by omega
        simp only [axMapCtx, Tele.map, Ctx.entry, hpn, ↓reduceDIte]
        exact ih h1 hlt
  have hSrcEntry : ∀ (k : Nat) (hk : k < (blockSig P b syn bev).allCtorArity (.inl s) c) (hfk : f < k),
      ((dec.srcFields (.inl s) c).entry (p := bev.fe.np + k) (by dsimp [blockSig]; omega)
          (by dsimp [blockSig]; rw [hArityNf]; omega)).mentions
        ⟨bev.fe.np + f, by omega⟩ =
      (teleAt pubEv.W ⟨k, by rw [bev.nf_eq s c, ← hArityNf]; exact hk⟩).mentions ⟨bev.fe.np + f, by dsimp; omega⟩ := by
    intro k hk hfk
    have hkPub : k < pubEv.nf := by rw [bev.nf_eq s c, ← hArityNf]; exact hk
    have hcastEntry : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
        (hk₁ : bev.fe.np + k < n₁) (hk₂ : bev.fe.np + k < n₂),
        (Ctx.entry (G.castEnd hn) (Nat.le_add_right _ _) hk₂).mentions ⟨bev.fe.np + f, by omega⟩ =
          (Ctx.entry G (Nat.le_add_right _ _) hk₁).mentions ⟨bev.fe.np + f, by omega⟩ := by
      intro _ _ hn _ _ _; subst hn; rfl
    have h1 := hcastEntry (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm))
      (primMapCtx P b syn bev pubEv.W) (Nat.add_lt_add_left hkPub bev.fe.np) (by dsimp [blockSig]; rw [hArityNf]; omega)
    dsimp only [dec, blockDecor]
    rw [h1, primMapCtx, haxEntry, expr_mentions_axMap, teleTake_entry]
  constructor
  · -- `→`: `t.rawUses np f → SrcFieldMentioned (dec.srcFields (.inl s) c) f`
    rintro ⟨bRaw, hbRaw, havB⟩
    have hrdRoot := (bev.reads.1.2.2.1 s c).1
    rw [hPubRoot] at hrdRoot
    rw [pubEv.ty_shape] at hrdRoot
    -- Peel `pubEv.cparams ++ pubEv.W` via induction on `Θ : Ctx _ _ 0 n`!
    have hpeel : ∀ {n : Nat} (Θ : Ctx (famAxSigs P.ζ syn.universes.length p) syn.universes.length 0 n)
        (R : Expr (famAxSigs P.ζ syn.universes.length p) syn.universes.length n) (u : Term),
        (∀ i < n, (u.piDomainAt i).isSome) →
        Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
          syn.universes bev.universes_nodup .nil (fun _ => none) u (Θ.pi R) →
        (∃ (m : Nat) (Ξ : LocalContext (famAxSigs P.ζ syn.universes.length p) syn.universes.length n m) (tail : Term),
          piBodyOpt u n = some tail ∧
          Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
            syn.universes bev.universes_nodup Ξ (fun _ => none) tail R) ∧
        (∀ (i : Fin n),
          ∃ (m : Nat) (Ξ : LocalContext (famAxSigs P.ζ syn.universes.length p) syn.universes.length i.val m) (d : Term),
            u.piDomainAt i.val = some d ∧
            Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
              syn.universes bev.universes_nodup Ξ (fun _ => none) d (Θ.entry (Nat.zero_le _) i.isLt)) := by
      intro n Θ; induction Θ with
      | nil =>
        intro R u _ hr
        exact ⟨⟨0, .nil, u, rfl, hr⟩, fun i => i.elim0⟩
      | snoc Θ' A ih =>
        rename_i n'
        intro R u hpis hr
        have ⟨⟨m', Ξ', tail', htail', hrd'⟩, hdoms'⟩ :=
          ih (.forallE A R) u (fun i hi => hpis i (Nat.lt_succ_of_lt hi)) hr
        have hdom_isPi : ∀ (x : Term) (k : Nat) (y : Term),
            piBodyOpt x k = some y →
            (x.piDomainAt k).isSome →
            ∃ d b, y = .pi d b ∧ x.piDomainAt k = some d ∧ x.piBodyAt k = some b := by
          intro x k; induction k generalizing x with
          | zero =>
            intro y hy hdom; injection hy with hxy; subst hxy
            cases x with
            | pi d b => exact ⟨d, b, rfl, rfl, rfl⟩
            | _ => simp [Term.piDomainAt] at hdom
          | succ k ihk =>
            intro y hy hdom; cases x with
            | pi _ x' =>
              cases k with
              | zero =>
                simp only [piBodyOpt, Term.piBodyAt] at hy; injection hy with hxy; subst hxy
                cases x' with
                | pi d b => exact ⟨d, b, rfl, rfl, rfl⟩
                | _ => simp [Term.piDomainAt] at hdom
              | succ k' => exact ihk x' y hy hdom
            | _ => simp [Term.piDomainAt] at hdom
        obtain ⟨d_last, b_last, rfl, hdLast, hbLast⟩ := hdom_isPi u n' tail' htail' (hpis n' (Nat.lt_succ_self n'))
        cases hrd' with
        | pi hrdD hrdB =>
          have hliftNone : liftFree (n := n') (fun _ => none) = (fun _ => none) := funext fun _ => rfl
          rw [hliftNone] at hrdB
          refine ⟨⟨m' + 1, Ξ'.snocVar A, b_last, hbLast, hrdB⟩, ?_⟩
          intro i; cases i using Fin.lastCases with
          | last =>
            refine ⟨m', Ξ', d_last, hdLast, ?_⟩
            simpa [Ctx.entry] using hrdD
          | cast j =>
            obtain ⟨mj, Ξj, dj, hdj, hrdj⟩ := hdoms' j
            refine ⟨mj, Ξj, dj, hdj, ?_⟩
            simpa [Ctx.entry, Nat.ne_of_lt j.isLt] using hrdj
    have hpisAll : ∀ i < bev.fe.np + pubEv.nf, (t.piDomainAt i).isSome := by
      intro i hi
      have h1 := term_piDomainAt_toOpen t i
      rw [hbind, ← openTerm_bindRaw_append, openTerm_bindRaw_piDomainAt (syn.pubParams s c ++ syn.pubFields s c)
        (syn.pubRet s c) i (by simp [hPsLen, hFsLen]; exact hi)] at h1
      cases hdm : t.piDomainAt i with
      | none => simp [hdm] at h1
      | some _ => rfl
    obtain ⟨⟨mTail, ΞTail, tailFull, htailFull, hrdTail⟩, hdomsAll⟩ :=
      hpeel (pubEv.cparams ++ pubEv.W) _ t hpisAll hrdRoot
    -- `tailFull` avoids `pubEv.nf - 1 - f`, because its reading `(famAxConst s).apps (paramVars ++ isW)` has `isW` empty!
    have htailAv : tailFull.avoids (pubEv.nf - 1 - f) = true := by
      cases h : tailFull.avoids (pubEv.nf - 1 - f) with
      | true => rfl
      | false =>
        exfalso
        have hmen := reads_mentions_of_avoids_false hrdTail (pubEv.nf - 1 - f) (by omega) h
        have hidxEq : (⟨bev.fe.np + pubEv.nf - 1 - (pubEv.nf - 1 - f), by omega⟩ : Var (bev.fe.np + pubEv.nf)) =
            ⟨bev.fe.np + f, by omega⟩ := Fin.ext (by simp; omega)
        rw [hidxEq] at hmen
        -- Show `((famAxConst ... s).apps (Fin.append (paramVars ...) pubEv.isW)).mentions ⟨np + f, _⟩ = false`:
        have happsMen : ∀ {k : Nat} (hd : Expr (famAxSigs P.ζ syn.universes.length p) syn.universes.length (bev.fe.np + pubEv.nf))
            (xs : Fin k → Expr (famAxSigs P.ζ syn.universes.length p) syn.universes.length (bev.fe.np + pubEv.nf))
            (v : Var (bev.fe.np + pubEv.nf)),
            hd.mentions v = false → (∀ i, (xs i).mentions v = false) → (hd.apps xs).mentions v = false := by
          intro k; induction k with
          | zero => intro hd _ _ hhd _; simpa [Expr.apps] using hhd
          | succ k ih =>
            intro hd xs v hhd hxs
            rw [Expr.apps_last]
            simp only [Expr.mentions, ih hd (fun i => xs i.castSucc) v hhd (fun i => hxs i.castSucc),
              hxs (Fin.last k), Bool.or_self]
        have hfalse : ((famAxConst P.ζ syn.universes.length p s).apps
            (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW)).mentions ⟨bev.fe.np + f, by omega⟩ = false := by
          apply happsMen
          · rfl
          · intro w; cases w using Fin.addCases with
            | left q =>
              simp only [Fin.append_left, paramVars, Expr.mentions, beq_eq_false_iff_ne]
              intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
            | right i =>
              have hi0 : bev.fe.nidx (Fin.castAdd r s) = 0 := hq.2.2
              have hiLt : i.val < 0 := hi0 ▸ i.isLt
              exact absurd hiLt (Nat.not_lt_zero _)
        rw [hfalse] at hmen; cases hmen
    have htailMatch : piBodyOpt bRaw (pubEv.nf - 1 - f) = some tailFull := by
      rw [piBodyAt_shiftBody t (bev.fe.np + f) (pubEv.nf - 1 - f) bRaw hbRaw]
      have hnpnfEq : ∃ m', bev.fe.np + pubEv.nf = m' + 1 := ⟨bev.fe.np + pubEv.nf - 1, by omega⟩
      obtain ⟨m', hm'⟩ := hnpnfEq
      have htailFull' : t.piBodyAt m' = some tailFull := by
        have hgo : ∀ (k : Nat) (hk : k = m' + 1),
            piBodyOpt t k = some tailFull →
            t.piBodyAt m' = some tailFull := by
          intro k hk h; subst hk; exact h
        exact hgo (bev.fe.np + pubEv.nf) hm' htailFull
      have hidx : bev.fe.np + f + (pubEv.nf - 1 - f) = m' := by omega
      rw [hidx]; exact htailFull'
    obtain ⟨j, hj, d, hdmB, havD⟩ := pi_avoids_find_dom (pubEv.nf - 1 - f) bRaw tailFull 0
      (fun j hj => by rw [piBodyAt_shiftDom (bev.fe.np + f) t j bRaw hbRaw]; exact hpisAll _ (by omega))
      havB htailMatch (by simpa using htailAv)
    rw [piBodyAt_shiftDom (bev.fe.np + f) t j bRaw hbRaw] at hdmB
    let k : Nat := f + 1 + j
    have hkPub : k < pubEv.nf := by omega
    have hkArity : k < (blockSig P b syn bev).allCtorArity (.inl s) c := by rw [hArityNf, ← bev.nf_eq s c]; exact hkPub
    have hfk : f < k := by omega
    obtain ⟨md, Ξd, d', hdm', hrdD⟩ := hdomsAll ⟨bev.fe.np + k, by omega⟩
    have hdmEq : bev.fe.np + f + 1 + j = bev.fe.np + k := by omega
    rw [hdmEq] at hdmB
    rw [hdmB] at hdm'; injection hdm' with hdd; subst hdd
    have hmen := reads_mentions_of_avoids_false hrdD j (by dsimp [k]; omega) (by simpa using havD)
    have hidxEq : (⟨bev.fe.np + k - 1 - j, by dsimp [k]; omega⟩ : Var (bev.fe.np + k)) = ⟨bev.fe.np + f, by omega⟩ :=
      Fin.ext (by simp [k]; omega)
    rw [hidxEq] at hmen
    have hentryEq : (pubEv.cparams ++ pubEv.W).entry (Nat.zero_le _) (by omega : bev.fe.np + k < bev.fe.np + pubEv.nf) =
        teleAt pubEv.W ⟨k, hkPub⟩ := by
      rw [teleTake_entry]
      exact Ctx.entry_append_right pubEv.cparams pubEv.W (Nat.zero_le _) (Nat.le_add_right _ _) (by omega)
    rw [hentryEq] at hmen
    exact ⟨k, hkArity, hfk, by rw [hSrcEntry k hkArity hfk]; exact hmen⟩
  · -- `←`: `SrcFieldMentioned (dec.srcFields (.inl s) c) f → t.rawUses np f`
    rintro ⟨k, hk, hfk, hmen⟩
    rw [hSrcEntry k hk hfk] at hmen
    let kEv : Fin ev.nf := ⟨k, by omega⟩
    have hren := (bev.support s c hq kEv).domW_ren
    rw [← hren, expr_subst_toSubst] at hmen
    obtain ⟨v, hv, _⟩ := expr_mentions_rename_ex _ _ _ hmen
    have hvf : (supportThin (np := bev.fe.np) (supportFinsT (syn.pubFields s c) k) _ le_rfl v).val =
        bev.fe.np + f := congrArg Fin.val hv
    have hvGe : ¬ v.val < bev.fe.np := by
      intro hlt; simp only [supportThin, hlt, ↓reduceDIte] at hvf; omega
    simp only [supportThin, hvGe, ↓reduceDIte] at hvf
    have hvLt : v.val - bev.fe.np < (supportFinsT (syn.pubFields s c) k).length := by
      have := v.isLt; dsimp [kEv] at this; omega
    have hfInFins : f ∈ (supportFinsT (syn.pubFields s c) k).map Fin.val := by
      refine List.mem_map.mpr ⟨(supportFinsT (syn.pubFields s c) k)[v.val - bev.fe.np]'hvLt,
        List.getElem_mem _, by omega⟩
    rw [supportFinsT_map_val] at hfInFins
    have hkPubLen : k < (syn.pubFields s c).length := by
      have hglt : k < ev.nf := kEv.isLt
      rw [hFsLen, bev.nf_eq s c]; exact hglt
    have hraw := (mem_supportOfT_iff_rawSupport hbind hnd hcl k hkPubLen f).mp hfInFins
    simpa [hPsLen] using rawUses_of_rawSupport hbind hkPubLen hraw

end RawUsesAndSupport

/-! ### Section 2: `ReplaceBodyAt.thin` and support-restricted S2 (`support_restore_ctxEquiv`) -/

section SupportRestore

private def thinDExpr {Hd : Type} (g : Nat) (L : List (Fin g)) : Nat → DExpr Hd → DExpr Hd
  | d, .bound i =>
    if i < d then .bound i
    else if i < d + g then
      match L.findIdx? (fun x => x.val == g - 1 - (i - d)) with
      | some idx => .bound (d + (L.length - 1 - idx))
      | none => .bound i
    else .bound (d + L.length + (i - (d + g)))
  | _, .sort u => .sort u
  | _, .const hd us => .const hd us
  | d, .app f a => .app (thinDExpr g L d f) (thinDExpr g L d a)
  | d, .lam t b => .lam (thinDExpr g L d t) (thinDExpr g L (d + 1) b)
  | d, .pi t b => .pi (thinDExpr g L d t) (thinDExpr g L (d + 1) b)
  | d, .letE t v b => .letE (thinDExpr g L d t) (thinDExpr g L d v) (thinDExpr g L (d + 1) b)
  | d, .proj o i s => .proj o i (thinDExpr g L d s)
  | _, .natLit n => .natLit n
  | _, .strLit s => .strLit s

private theorem thinDExpr_spine {Hd : Type} (g : Nat) (L : List (Fin g)) (d : Nat) :
    ∀ (e : DExpr Hd),
      (thinDExpr g L d e).spine = (thinDExpr g L d e.spine.1, e.spine.2.map (thinDExpr g L d))
  | .app f a => by
    simp only [thinDExpr, DExpr.spine]
    rw [thinDExpr_spine g L d f]
    simp [List.map_append]
  | .bound i => by
    simp only [thinDExpr, DExpr.spine]
    split
    · rfl
    · split
      · cases L.findIdx? (fun x => x.val == g - 1 - (i - d)) <;> rfl
      · rfl
  | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ _ _ | .natLit _ | .strLit _ => rfl

private theorem thinDExpr_eq_const_iff {Hd : Type} (g : Nat) (L : List (Fin g)) (d : Nat)
    (e : DExpr Hd) (hd : Hd) (ls : List RawUniv) :
    thinDExpr g L d e = .const hd ls ↔ e = .const hd ls := by
  cases e with
  | bound i =>
    simp only [thinDExpr]
    split
    · simp
    · split
      · cases L.findIdx? (fun x => x.val == g - 1 - (i - d)) <;> simp
      · simp
  | const hd' ls' => simp [thinDExpr]
  | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ => simp [thinDExpr]

private theorem thinDExpr_mentions_iff {Hd : Type} (g : Nat) (L : List (Fin g))
    (P : Hd → Prop) (lit : Bool → Hd → Prop) :
    ∀ (d : Nat) (e : DExpr Hd), (thinDExpr g L d e).Mentions P lit ↔ e.Mentions P lit
  | d, .bound i => by
    simp only [thinDExpr]
    split
    · rfl
    · split
      · cases L.findIdx? (fun x => x.val == g - 1 - (i - d)) <;> simp [DExpr.Mentions]
      · simp [DExpr.Mentions]
  | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .strLit _ => Iff.rfl
  | d, .app f a => by
    simp only [thinDExpr, DExpr.Mentions, thinDExpr_mentions_iff g L P lit d f, thinDExpr_mentions_iff g L P lit d a]
  | d, .lam t b => by
    simp only [thinDExpr, DExpr.Mentions, thinDExpr_mentions_iff g L P lit d t, thinDExpr_mentions_iff g L P lit (d + 1) b]
  | d, .pi t b => by
    simp only [thinDExpr, DExpr.Mentions, thinDExpr_mentions_iff g L P lit d t, thinDExpr_mentions_iff g L P lit (d + 1) b]
  | d, .letE t v b => by
    simp only [thinDExpr, DExpr.Mentions, thinDExpr_mentions_iff g L P lit d t,
      thinDExpr_mentions_iff g L P lit d v, thinDExpr_mentions_iff g L P lit (d + 1) b]
  | d, .proj _ _ s => by
    simp only [thinDExpr, DExpr.Mentions, thinDExpr_mentions_iff g L P lit d s]

private theorem thinDExpr_containerHit_of {Hd Pl : Type}
    {containers : Hd → Option (Leap.SessionTheory.ContainerAt Hd Pl)}
    {primary : List Hd} {privAt : Nat → Hd} {litSupport : Bool → Hd → Prop}
    {reg : List (Leap.SessionTheory.AuxEntryAt Hd Pl)}
    {g : Nat} {L : List (Fin g)} {d : Nat} {e : DExpr Hd} {hd : Hd} {ls : List RawUniv}
    {args : List (DExpr Hd)} {ci : Leap.SessionTheory.ContainerAt Hd Pl}
    (h : ContainerHit containers primary privAt litSupport reg e hd ls args ci) :
    ContainerHit containers primary privAt litSupport reg (thinDExpr g L d e) hd ls (args.map (thinDExpr g L d)) ci := by
  obtain ⟨hsp, hci, hls, hlen, x, hx, hmen⟩ := h
  refine ⟨?_, hci, hls, by simp [hlen], thinDExpr g L d x, ?_, (thinDExpr_mentions_iff g L _ _ d x).mpr hmen⟩
  · rw [thinDExpr_spine, hsp]; rfl
  · rw [← List.map_take]; exact List.mem_map_of_mem hx

private theorem thinDExpr_containerHit_inv {Hd Pl : Type}
    {containers : Hd → Option (Leap.SessionTheory.ContainerAt Hd Pl)}
    {primary : List Hd} {privAt : Nat → Hd} {litSupport : Bool → Hd → Prop}
    {reg : List (Leap.SessionTheory.AuxEntryAt Hd Pl)}
    {g : Nat} {L : List (Fin g)} {d : Nat} {e : DExpr Hd} {hd : Hd} {ls : List RawUniv}
    {args' : List (DExpr Hd)} {ci : Leap.SessionTheory.ContainerAt Hd Pl}
    (h : ContainerHit containers primary privAt litSupport reg (thinDExpr g L d e) hd ls args' ci) :
    ∃ args, ContainerHit containers primary privAt litSupport reg e hd ls args ci := by
  obtain ⟨hsp, hci, hls, hlen, x', hx', hmen'⟩ := h
  rw [thinDExpr_spine] at hsp
  injection hsp with h1 h2
  have hhd : e.spine.1 = .const hd ls := (thinDExpr_eq_const_iff g L d e.spine.1 hd ls).mp h1
  refine ⟨e.spine.2, ?_, hci, hls, ?_, ?_⟩
  · exact Prod.ext hhd rfl
  · rw [← h2, List.length_map] at hlen; exact hlen
  · rw [← h2, ← List.map_take] at hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
    exact ⟨x, hx, (thinDExpr_mentions_iff g L _ _ d x).mp hmen'⟩

private theorem thinDExpr_abstractParam {Hd : Type} (np g : Nat) (L : List (Fin g)) :
    ∀ (d k : Nat) (e absD : DExpr Hd),
      DExpr.abstractParam np (g + d) k e = some absD →
      DExpr.abstractParam np (L.length + d) k (thinDExpr g L (d + k) e) = some absD
  | d, k, .bound i, absD, h => by
    simp only [DExpr.abstractParam] at h
    by_cases h1 : i < k
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
      have h1' : i < d + k := by omega
      simp [thinDExpr, h1', DExpr.abstractParam, h1]
    · by_cases h2 : i < k + (g + d)
      · simp [h1, h2] at h
      · by_cases h3 : i < k + (g + d) + np
        · simp only [h1, h2, h3, ↓reduceIte, Option.some.injEq] at h; subst h
          have hnot1 : ¬ i < d + k := by omega
          have hnot2 : ¬ i < d + k + g := by omega
          have hres1 : ¬ d + k + L.length + (i - (d + k + g)) < k := by omega
          have hres2 : ¬ d + k + L.length + (i - (d + k + g)) < k + (L.length + d) := by omega
          have hres3 : d + k + L.length + (i - (d + k + g)) < k + (L.length + d) + np := by omega
          have hsub : d + k + L.length + (i - (d + k + g)) - (L.length + d) = i - (g + d) := by omega
          simp [thinDExpr, hnot1, hnot2, DExpr.abstractParam, hres1, hres2, hres3, hsub]
        · simp [h1, h2, h3] at h
  | _, _, .sort _, _, h => by simpa [thinDExpr, DExpr.abstractParam] using h
  | _, _, .const _ _, _, h => by simpa [thinDExpr, DExpr.abstractParam] using h
  | _, _, .natLit _, _, h => by simpa [thinDExpr, DExpr.abstractParam] using h
  | _, _, .strLit _, _, h => by simpa [thinDExpr, DExpr.abstractParam] using h
  | d, k, .app f a, absD, h => by
    simp only [DExpr.abstractParam, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', rfl⟩ := h
    simp [thinDExpr, DExpr.abstractParam, thinDExpr_abstractParam np g L d k f f' hf',
      thinDExpr_abstractParam np g L d k a a' ha']
  | d, k, .lam t b, absD, h => by
    simp only [DExpr.abstractParam, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    have hb := thinDExpr_abstractParam np g L d (k + 1) b b' hb'
    simp only [show d + (k + 1) = d + k + 1 by omega] at hb
    simp [thinDExpr, DExpr.abstractParam, thinDExpr_abstractParam np g L d k t t' ht', hb]
  | d, k, .pi t b, absD, h => by
    simp only [DExpr.abstractParam, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    have hb := thinDExpr_abstractParam np g L d (k + 1) b b' hb'
    simp only [show d + (k + 1) = d + k + 1 by omega] at hb
    simp [thinDExpr, DExpr.abstractParam, thinDExpr_abstractParam np g L d k t t' ht', hb]
  | d, k, .letE t v b, absD, h => by
    simp only [DExpr.abstractParam, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', v', hv', b', hb', rfl⟩ := h
    have hb := thinDExpr_abstractParam np g L d (k + 1) b b' hb'
    simp only [show d + (k + 1) = d + k + 1 by omega] at hb
    simp [thinDExpr, DExpr.abstractParam, thinDExpr_abstractParam np g L d k t t' ht',
      thinDExpr_abstractParam np g L d k v v' hv', hb]
  | d, k, .proj o i s, absD, h => by
    simp only [DExpr.abstractParam, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s', hs', rfl⟩ := h
    simp [thinDExpr, DExpr.abstractParam, thinDExpr_abstractParam np g L d k s s' hs']

private theorem thinDExpr_privApp {Hd : Type} (privAt : Nat → Hd) (np : Nat) (lsB : List RawUniv)
    (g : Nat) (L : List (Fin g)) (d a : Nat) (tail : List (DExpr Hd)) :
    thinDExpr g L d (privApp privAt np lsB (g + d) a tail) =
      privApp privAt np lsB (L.length + d) a (tail.map (thinDExpr g L d)) := by
  have hfold : ∀ (hd : DExpr Hd) (xs : List (DExpr Hd)),
      thinDExpr g L d (xs.foldl .app hd) = (xs.map (thinDExpr g L d)).foldl .app (thinDExpr g L d hd) := by
    intro hd xs; induction xs generalizing hd with
    | nil => rfl
    | cons x xs ih => simp [List.foldl, ih, thinDExpr]
  unfold privApp
  rw [hfold, List.map_append]
  congr 1
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn; funext j; dsimp only [Function.comp]
  have hnot1 : ¬ g + d + (np - 1 - j.val) < d := by omega
  have hnot2 : ¬ g + d + (np - 1 - j.val) < d + g := by omega
  have hsub : d + L.length + (g + d + (np - 1 - j.val) - (d + g)) = L.length + d + (np - 1 - j.val) := by omega
  simp [thinDExpr, hnot1, hnot2, hsub]

private theorem replaceBodyAt_thin {Hd Pl : Type}
    {containers : Hd → Option (Leap.SessionTheory.ContainerAt Hd Pl)}
    {primary : List Hd} {privAt : Nat → Hd} {litSupport : Bool → Hd → Prop}
    {np : Nat} {lsB : List RawUniv}
    {g : Nat} {L : List (Fin g)}
    {cb : Nat} {e out : DExpr Hd} {σ τ : Leap.SessionTheory.RunState Hd Pl}
    (hrb : ReplaceBodyAt containers primary privAt litSupport np lsB cb e σ out τ) :
    ∀ {d : Nat}, cb = g + d →
      ReplaceBodyAt containers primary privAt litSupport np lsB (L.length + d)
        (thinDExpr g L d e) σ (thinDExpr g L d out) τ := by
  induction hrb with
  | @existing cb e hd ls args ci absDs σ hhit habs a hkey =>
    intro d hcb; subst hcb
    have habs' : ((args.map (thinDExpr g L d)).take ci.nparams).mapM (DExpr.abstractParam np (L.length + d) 0) = some absDs := by
      rw [← List.map_take]
      have hgo : ∀ (xs ys : List (DExpr Hd)),
          xs.mapM (DExpr.abstractParam np (g + d) 0) = some ys →
          (xs.map (thinDExpr g L d)).mapM (DExpr.abstractParam np (L.length + d) 0) = some ys := by
        intro xs; induction xs with
        | nil => intro ys h; simpa using h
        | cons x xs ih =>
          intro ys h
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨y, hy, ys', hys', rfl⟩ := h
          have h1 := thinDExpr_abstractParam np g L d 0 x y hy
          rw [Nat.add_zero] at h1
          have h2 := ih ys' hys'
          simp only [List.map_cons, List.mapM_cons, bind, pure, h1, h2, Option.bind_some]
      exact hgo _ _ habs
    rw [thinDExpr_privApp, List.map_drop]
    exact .existing (thinDExpr_containerHit_of hhit) habs' a hkey
  | @allocate cb e hd ls args ci absDs σ entries hhit habs hne hsib hsort =>
    intro d hcb; subst hcb
    have habs' : ((args.map (thinDExpr g L d)).take ci.nparams).mapM (DExpr.abstractParam np (L.length + d) 0) = some absDs := by
      rw [← List.map_take]
      have hgo : ∀ (xs ys : List (DExpr Hd)),
          xs.mapM (DExpr.abstractParam np (g + d) 0) = some ys →
          (xs.map (thinDExpr g L d)).mapM (DExpr.abstractParam np (L.length + d) 0) = some ys := by
        intro xs; induction xs with
        | nil => intro ys h; simpa using h
        | cons x xs ih =>
          intro ys h
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨y, hy, ys', hys', rfl⟩ := h
          have h1 := thinDExpr_abstractParam np g L d 0 x y hy
          rw [Nat.add_zero] at h1
          have h2 := ih ys' hys'
          simp only [List.map_cons, List.mapM_cons, bind, pure, h1, h2, Option.bind_some]
      exact hgo _ _ habs
    rw [thinDExpr_privApp, List.map_drop]
    exact .allocate (thinDExpr_containerHit_of hhit) habs' hne hsib hsort
  | app hno _ _ ihf iha =>
    intro d hcb; subst hcb
    refine .app ?_ (ihf rfl) (iha rfl)
    rintro ⟨hd, ls, args', ci, hhit'⟩
    obtain ⟨args, hhit⟩ := thinDExpr_containerHit_inv (e := .app _ _) hhit'
    exact hno ⟨hd, ls, args, ci, hhit⟩
  | pi _ _ ihA ihB =>
    intro d hcb; subst hcb
    exact .pi (ihA rfl) (ihB (d := d + 1) (by omega))
  | lam _ _ ihA ihB =>
    intro d hcb; subst hcb
    exact .lam (ihA rfl) (ihB (d := d + 1) (by omega))
  | letE _ _ _ ihA ihv ihB =>
    intro d hcb; subst hcb
    exact .letE (ihA rfl) (ihv rfl) (ihB (d := d + 1) (by omega))
  | proj _ ih =>
    intro d hcb; subst hcb
    exact .proj (ih rfl)
  | @leaf cb e σ hleaf =>
    intro d hcb; subst hcb
    cases e with
    | bound i =>
      simp only [thinDExpr]
      split
      · exact .leaf trivial
      · split
        · cases L.findIdx? (fun x => x.val == g - 1 - (i - d)) <;> exact .leaf trivial
        · exact .leaf trivial
    | sort _ | natLit _ | strLit _ | const _ _ => exact .leaf trivial
    | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ => cases hleaf

private def liftFreeN {n : Nat} : ∀ (d : Nat), (Nat → Option (Var n)) → (Nat → Option (Var (n + d)))
  | 0, φ => φ
  | d + 1, φ => liftFree (liftFreeN d φ)

private theorem abstractPrefix_bound : ∀ (xs : List Nat) (d' i : Nat),
    abstractPrefix xs d' (.bound i : OpenTerm) = .bound i
  | [], _, _ => rfl
  | _ :: xs, d', i => by simp [abstractPrefix, abstractPrefix_bound xs, OpenTermH.abstractAt, OpenTermH.mapVars]

private theorem abstractPrefix_free : ∀ (xs : List Nat), xs.Nodup → ∀ (d' : Nat) (j : Nat) (hj : j < xs.length),
    abstractPrefix xs d' (.free (xs[j]'hj) : OpenTerm) = .bound (d' + (xs.length - 1 - j))
  | [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | x :: xs, hndX, d', 0, _ => by
    rw [List.nodup_cons] at hndX
    have hnot : ∀ (ys : List Nat), x ∉ ys → abstractPrefix ys d' (.free x : OpenTerm) = .free x := by
      intro ys; induction ys with
      | nil => intro _; rfl
      | cons y ys ihy =>
        intro hn
        have hne : x ≠ y := fun h => hn (h ▸ List.mem_cons_self)
        simp [abstractPrefix, ihy (fun h => hn (List.mem_cons_of_mem y h)), OpenTermH.abstractAt, OpenTermH.mapVars, hne]
    simp [abstractPrefix, hnot xs hndX.1, OpenTermH.abstractAt, OpenTermH.mapVars]
  | _ :: xs, hndX, d', j + 1, hj => by
    rw [List.nodup_cons] at hndX
    have hj' : j < xs.length := Nat.lt_of_succ_lt_succ hj
    have ih' := abstractPrefix_free xs hndX.2 d' j hj'
    simp only [abstractPrefix, List.getElem_cons_succ, List.length_cons, ih',
      OpenTermH.abstractAt, OpenTermH.mapVars]
    congr 1; omega

private theorem abstractPrefix_app : ∀ (xs : List Nat) (d' : Nat) (f a : OpenTerm),
    abstractPrefix xs d' (.app f a) = .app (abstractPrefix xs d' f) (abstractPrefix xs d' a)
  | [], _, _, _ => rfl
  | _ :: xs, d', f, a => by simp [abstractPrefix, abstractPrefix_app xs, OpenTermH.abstractAt, OpenTermH.mapVars]

private theorem abstractPrefix_lam : ∀ (xs : List Nat) (d' : Nat) (t b : OpenTerm),
    abstractPrefix xs d' (.lam t b) = .lam (abstractPrefix xs d' t) (abstractPrefix xs (d' + 1) b)
  | [], _, _, _ => rfl
  | _ :: xs, d', t, b => by
    simp only [abstractPrefix, abstractPrefix_lam xs, OpenTermH.abstractAt, OpenTermH.mapVars]
    congr 2; rw [show d' + xs.length + 1 = d' + 1 + xs.length by omega]

private theorem abstractPrefix_pi : ∀ (xs : List Nat) (d' : Nat) (t b : OpenTerm),
    abstractPrefix xs d' (.pi t b) = .pi (abstractPrefix xs d' t) (abstractPrefix xs (d' + 1) b)
  | [], _, _, _ => rfl
  | _ :: xs, d', t, b => by
    simp only [abstractPrefix, abstractPrefix_pi xs, OpenTermH.abstractAt, OpenTermH.mapVars]
    congr 2; rw [show d' + xs.length + 1 = d' + 1 + xs.length by omega]

private theorem abstractPrefix_letE : ∀ (xs : List Nat) (d' : Nat) (t v b : OpenTerm),
    abstractPrefix xs d' (.letE t v b) =
      .letE (abstractPrefix xs d' t) (abstractPrefix xs d' v) (abstractPrefix xs (d' + 1) b)
  | [], _, _, _, _ => rfl
  | _ :: xs, d', t, v, b => by
    simp only [abstractPrefix, abstractPrefix_letE xs, OpenTermH.abstractAt, OpenTermH.mapVars]
    congr 2; rw [show d' + xs.length + 1 = d' + 1 + xs.length by omega]

private theorem abstractPrefix_proj : ∀ (xs : List Nat) (d' : Nat) (o : SessionHead) (i : Nat) (s : OpenTerm),
    abstractPrefix xs d' (.proj o i s) = .proj o i (abstractPrefix xs d' s)
  | [], _, _, _, _ => rfl
  | _ :: xs, d', o, i, s => by simp [abstractPrefix, abstractPrefix_proj xs, OpenTermH.abstractAt, OpenTermH.mapVars]

private theorem abstractPrefix_sort : ∀ (xs : List Nat) (d' : Nat) (l : ULevel),
    abstractPrefix xs d' (.sort l : OpenTerm) = .sort l
  | [], _, _ => rfl
  | _ :: xs, d', l => by simp [abstractPrefix, abstractPrefix_sort xs, OpenTermH.abstractAt, OpenTermH.mapVars]

private theorem abstractPrefix_const : ∀ (xs : List Nat) (d' : Nat) (hd : SessionHead) (us : List ULevel),
    abstractPrefix xs d' (.const hd us : OpenTerm) = .const hd us
  | [], _, _, _ => rfl
  | _ :: xs, d', hd, us => by simp [abstractPrefix, abstractPrefix_const xs, OpenTermH.abstractAt, OpenTermH.mapVars]

private theorem abstractPrefix_natLit : ∀ (xs : List Nat) (d' k : Nat),
    abstractPrefix xs d' (.natLit k : OpenTerm) = .natLit k
  | [], _, _ => rfl
  | _ :: xs, d', k => by simp [abstractPrefix, abstractPrefix_natLit xs, OpenTermH.abstractAt, OpenTermH.mapVars]

private theorem abstractPrefix_strLit : ∀ (xs : List Nat) (d' : Nat) (s : String),
    abstractPrefix xs d' (.strLit s : OpenTerm) = .strLit s
  | [], _, _ => rfl
  | _ :: xs, d', s => by simp [abstractPrefix, abstractPrefix_strLit xs, OpenTermH.abstractAt, OpenTermH.mapVars]

private theorem findIdx_fin_of_mono {g : Nat} (L : List (Fin g))
    (hLmono : ∀ i j : Fin L.length, i < j → L[i] < L[j]) (idx : Fin L.length) :
    L.findIdx? (fun x => x.val == (L[idx]).val) = some idx.val := by
  have hLnd : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hEq
    by_contra hne
    have hvalNe : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hvalNe with hlt | hgt
    · exact Nat.ne_of_lt (hLmono i j hlt) (congrArg Fin.val hEq)
    · exact Nat.ne_of_lt (hLmono j i hgt) (congrArg Fin.val hEq.symm)
  have hgo : ∀ (l : List (Fin g)) (k : Nat) (hk : k < l.length),
      l.Nodup → l.findIdx? (fun x => x.val == (l[k]'hk).val) = some k := by
    intro l; induction l with
    | nil => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
    | cons a l ih =>
      intro k hk hndL; rw [List.nodup_cons] at hndL
      cases k with
      | zero => simp [List.findIdx?, List.findIdx?.go]
      | succ k =>
        have hne : a ≠ l[k]'(Nat.lt_of_succ_lt_succ hk) := fun h => hndL.1 (h ▸ List.getElem_mem _)
        have hneVal : (a.val == (l[k]'(Nat.lt_of_succ_lt_succ hk)).val) = false := by
          simp only [beq_eq_false_iff_ne]; intro h; exact hne (Fin.ext h)
        have ih' := ih k (Nat.lt_of_succ_lt_succ hk) hndL.2
        have hstep : ∀ (p : Fin g → Bool) (xs : List (Fin g)) (n : Nat),
            List.findIdx?.go p xs (n + 1) = (List.findIdx?.go p xs n).map (· + 1) := by
          intro p xs; induction xs with
          | nil => intro _; rfl
          | cons x xs ihx =>
            intro n; simp only [List.findIdx?.go]; cases p x <;> simp [ihx]
        simp only [List.findIdx?, List.findIdx?.go, List.getElem_cons_succ, hneVal]
        rw [hstep, ← List.findIdx?, ih']; rfl
  exact hgo L idx.val idx.isLt hLnd

private theorem reads_thin_of_localMapT_free {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    (priv : Nat → Name) (Pids Fids : List Nat) (g : Nat) (hg : g ≤ Fids.length)
    (hndPF : (Pids ++ Fids.take g).Nodup)
    (L : List (Fin g)) (hLmono : ∀ i j : Fin L.length, i < j → L[i] < L[j])
    (d : Nat) {m : Nat} {Ξ : LocalContext ζ ps.length (Pids.length + L.length + d) m}
    (x : Nat) (eD : DExpr SessionHead) (e : Expr ζ ps.length (Pids.length + L.length + d))
    (htoC : OpenTerm.toClosedDExpr (abstractPrefix (Pids ++ Fids.take g) d (.free x)) = some eD)
    (hr : Reads E R ρ ps hnd Ξ (liftFreeN d (localMapT (Pids ++ L.map fun i => Fids[i.val]'(by have := i.isLt; omega)) (Pids.length + L.length)))
      (OpenTerm.close priv (.free x)) e) :
    Reads E R ρ ps hnd Ξ (fun _ => none) (dexprToTerm priv (thinDExpr g L d eD)) e := by
  let ids := L.map fun i => Fids[i.val]'(by have := i.isLt; omega)
  have hlift_free : ∀ (k : Nat) (φ : Nat → Option (Var (Pids.length + L.length))) (x : Nat)
      (v : Var (Pids.length + L.length + k)),
      liftFreeN k φ x = some v →
      ∃ w : Var (Pids.length + L.length), φ x = some w ∧ v.val = w.val := by
    intro k; induction k with
    | zero => intro φ x v h; exact ⟨v, h, rfl⟩
    | succ k ih =>
      intro φ x v h
      change liftFree (liftFreeN k φ) x = some v at h
      simp only [liftFree, Option.map_eq_some_iff] at h
      obtain ⟨v', hv', rfl⟩ := h
      obtain ⟨w, hw, hval⟩ := ih φ x v' hv'
      exact ⟨w, hw, hval⟩
  have hfindL := findIdx_fin_of_mono L hLmono
  cases hr with | @free _ _ _ _ _ v hφ =>
  obtain ⟨w, hw, hwVal⟩ := hlift_free d _ x v hφ
  change localMapT (Pids ++ ids) (Pids.length + L.length) x = some w at hw
  simp only [localMapT] at hw
  cases hidx : (Pids ++ ids).idxOf? x with
  | none => simp [hidx] at hw
  | some pos =>
    simp only [hidx] at hw
    split at hw
    · rename_i hpos
      injection hw with hwEq
      have hwPos : w.val = pos := congrArg Fin.val hwEq.symm
      have hposLen : pos < (Pids ++ ids).length := by simp [ids]; exact hpos
      have hxGet : (Pids ++ ids)[pos]'hposLen = x := (List.idxOf?_eq_some_iff.mp hidx).2.1
      have hlenPF : (Pids ++ Fids.take g).length = Pids.length + g := by
        simp [List.length_take, Nat.min_eq_left hg]
      by_cases hltP : pos < Pids.length
      · have hxEq : x = (Pids ++ Fids.take g)[pos]'(by rw [hlenPF]; omega) := by
          rw [← hxGet, List.getElem_append_left hltP, List.getElem_append_left hltP]
        rw [hxEq, abstractPrefix_free _ hndPF d pos (by rw [hlenPF]; omega)] at htoC
        simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at htoC; subst htoC
        have hnot1 : ¬ d + ((Pids ++ Fids.take g).length - 1 - pos) < d := by omega
        have hnot2 : ¬ d + ((Pids ++ Fids.take g).length - 1 - pos) < d + g := by rw [hlenPF]; omega
        simp only [thinDExpr, hnot1, hnot2, ↓reduceIte, dexprToTerm]
        have hltB : d + L.length + (d + ((Pids ++ Fids.take g).length - 1 - pos) - (d + g)) <
            Pids.length + L.length + d := by rw [hlenPF]; omega
        have hvEq : (⟨Pids.length + L.length + d - 1 -
            (d + L.length + (d + ((Pids ++ Fids.take g).length - 1 - pos) - (d + g))), by omega⟩ :
            Var (Pids.length + L.length + d)) = v := Fin.ext (by dsimp only; rw [hwVal, hwPos, hlenPF]; omega)
        rw [← hvEq]; exact .bound hltB
      · have hidxLLt : pos - Pids.length < L.length := by omega
        let idxL : Fin L.length := ⟨pos - Pids.length, hidxLLt⟩
        have hLvalLt : (L[pos - Pids.length]'hidxLLt).val < g := (L[pos - Pids.length]'hidxLLt).isLt
        have hxEq : x = (Pids ++ Fids.take g)[Pids.length + (L[pos - Pids.length]'hidxLLt).val]'(by rw [hlenPF]; omega) := by
          rw [← hxGet, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp only [ids, List.getElem_map, List.getElem_take, Nat.add_sub_cancel_left]
        rw [hxEq, abstractPrefix_free _ hndPF d (Pids.length + (L[pos - Pids.length]'hidxLLt).val) (by rw [hlenPF]; omega)] at htoC
        simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at htoC; subst htoC
        have h1 : ¬ d + ((Pids ++ Fids.take g).length - 1 - (Pids.length + (L[pos - Pids.length]'hidxLLt).val)) < d := by omega
        have h2 : d + ((Pids ++ Fids.take g).length - 1 - (Pids.length + (L[pos - Pids.length]'hidxLLt).val)) < d + g := by
          rw [hlenPF]; omega
        have hval : g - 1 - (d + ((Pids ++ Fids.take g).length - 1 - (Pids.length + (L[pos - Pids.length]'hidxLLt).val)) - d) =
            (L[idxL]).val := by
          change _ = (L[pos - Pids.length]'hidxLLt).val
          rw [hlenPF]; omega
        simp only [thinDExpr, h1, h2, ↓reduceIte, hval, hfindL idxL, dexprToTerm]
        have hltB : d + (L.length - 1 - idxL.val) < Pids.length + L.length + d := by omega
        have hvEq : (⟨Pids.length + L.length + d - 1 - (d + (L.length - 1 - idxL.val)), by omega⟩ :
            Var (Pids.length + L.length + d)) = v := Fin.ext (by rw [hwVal, hwPos]; simp [idxL]; omega)
        rw [← hvEq]; exact .bound hltB
    · cases hw

private theorem reads_thin_of_localMapT {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup}
    (priv : Nat → Name) (Pids Fids : List Nat) (g : Nat) (hg : g ≤ Fids.length)
    (hndPF : (Pids ++ Fids.take g).Nodup)
    (L : List (Fin g)) (hLmono : ∀ i j : Fin L.length, i < j → L[i] < L[j]) :
    let ids := L.map fun i => Fids[i.val]'(by have := i.isLt; omega)
    ∀ (d : Nat) {m : Nat} {Ξ : LocalContext ζ ps.length (Pids.length + L.length + d) m}
      (t : OpenTerm) (eD : DExpr SessionHead) (e : Expr ζ ps.length (Pids.length + L.length + d)),
      t.ClosedAt d →
      OpenTerm.toClosedDExpr (abstractPrefix (Pids ++ Fids.take g) d t) = some eD →
      Reads E R ρ ps hnd Ξ (liftFreeN d (localMapT (Pids ++ ids) (Pids.length + L.length)))
        (OpenTerm.close priv t) e →
      Reads E R ρ ps hnd Ξ (fun _ => none) (dexprToTerm priv (thinDExpr g L d eD)) e := by
  intro ids d m Ξ t eD e hcl htoC hr
  induction t generalizing d m Ξ eD e with
  | bound i =>
    simp only [OpenTermH.ClosedAt] at hcl
    rw [abstractPrefix_bound] at htoC; simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at htoC; subst htoC
    simp only [thinDExpr, hcl, ↓reduceIte, dexprToTerm]
    cases hr with | bound hi => exact .bound hi
  | free x =>
    exact reads_thin_of_localMapT_free priv Pids Fids g hg hndPF L hLmono d x eD e htoC hr
  | sort l =>
    rw [abstractPrefix_sort] at htoC; simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at htoC; subst htoC
    simp only [thinDExpr, dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close]; rw [ULevel.ofRaw_toRaw]
    cases hr with | sort hu => exact .sort hu
  | const hd us =>
    rw [abstractPrefix_const] at htoC; simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at htoC; subst htoC
    have hus : (us.map ULevel.toRaw).map ULevel.ofRaw = us := by
      rw [List.map_map]; exact List.map_id'' ULevel.ofRaw_toRaw us
    simp only [thinDExpr, dexprToTerm, OpenTerm.ofDExpr, OpenTerm.close]; rw [hus]
    cases hd <;> (cases hr with | const hls hhd => exact .const hls hhd)
  | natLit k =>
    rw [abstractPrefix_natLit] at htoC; simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at htoC; subst htoC
    cases hr with | natLit hl => exact .natLit hl
  | strLit s =>
    rw [abstractPrefix_strLit] at htoC; simp only [OpenTerm.toClosedDExpr, Option.some.injEq] at htoC; subst htoC
    cases hr with | strLit hl => exact .strLit hl
  | app f a ihf iha =>
    rw [abstractPrefix_app] at htoC
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htoC
    obtain ⟨fD, hfD, aD, haD, rfl⟩ := htoC
    cases hr with | app hrf hra =>
    exact .app (ihf d fD _ hcl.1 hfD hrf) (iha d aD _ hcl.2 haD hra)
  | lam ty b iht ihb =>
    rw [abstractPrefix_lam] at htoC
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htoC
    obtain ⟨tyD, htyD, bD, hbD, rfl⟩ := htoC
    cases hr with | lam hrt hrb =>
    have hliftNone : liftFree (n := Pids.length + L.length + d) (fun _ => none) = (fun _ => none) := rfl
    exact .lam (iht d tyD _ hcl.1 htyD hrt) (by rw [hliftNone]; exact ihb (d + 1) bD _ hcl.2 hbD hrb)
  | pi ty b iht ihb =>
    rw [abstractPrefix_pi] at htoC
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htoC
    obtain ⟨tyD, htyD, bD, hbD, rfl⟩ := htoC
    cases hr with | pi hrt hrb =>
    have hliftNone : liftFree (n := Pids.length + L.length + d) (fun _ => none) = (fun _ => none) := rfl
    exact .pi (iht d tyD _ hcl.1 htyD hrt) (by rw [hliftNone]; exact ihb (d + 1) bD _ hcl.2 hbD hrb)
  | letE ty v b iht ihv ihb =>
    rw [abstractPrefix_letE] at htoC
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htoC
    obtain ⟨tyD, htyD, vD, hvD, bD, hbD, rfl⟩ := htoC
    cases hr with | letE hrt hrv hrb =>
    have hliftNone : liftFree (n := Pids.length + L.length + d) (fun _ => none) = (fun _ => none) := rfl
    exact .letE (iht d tyD _ hcl.1 htyD hrt) (ihv d vD _ hcl.2.1 hvD hrv)
      (by rw [hliftNone]; exact ihb (d + 1) bD _ hcl.2.2 hbD hrb)
  | proj o i s ihs =>
    rw [abstractPrefix_proj] at htoC
    simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at htoC
    obtain ⟨sD, hsD, rfl⟩ := htoC
    cases hr with | proj hco hdec huniq hlt hf hrs hst hok htp =>
    cases o with
    | name n => exact .proj hco hdec huniq hlt hf (ihs d sD _ hcl hsD hrs) hst hok htp
    | priv a => exact .proj hco hdec huniq hlt hf (ihs d sD _ hcl hsD hrs) hst hok htp

private def openPiBodyOpt (x : OpenTerm) : Nat → Option OpenTerm
  | 0 => some x
  | n + 1 => x.piBodyAt n

/-- Helper: `peelPis b.params` of `bindRaw false ps (bindRaw false fs ret)` gives the closed `DExpr`
of `abstractPrefix (ps.map Prod.fst) 0 (bindRaw false fs ret)`, whose `g`-th pi domain is
`abstractPrefix (ps.map Prod.fst ++ (fs.take g).map Prod.fst) 0 (fs[g]).2`. -/
private theorem peelPis_bindRaw_domain {t : OpenTerm} {ps fs : List OpenBinderT} {ret : OpenTerm}
    (hbind : t = OpenTermH.bindRaw false ps (OpenTermH.bindRaw false fs ret))
    {rD bodyD : DExpr SessionHead}
    (hclose : OpenTerm.toClosedDExpr t = some rD)
    (hpeel : DExpr.peelPis ps.length rD = some bodyD) :
    ∀ (k : Nat) (hk : k ≤ fs.length),
      ∃ tailD : DExpr SessionHead,
        DExpr.peelPis k bodyD = some tailD ∧
        (∀ (g : Nat) (hg : g < k),
          ∃ domD : DExpr SessionHead,
            OpenTerm.toClosedDExpr (abstractPrefix (ps.map Prod.fst ++ (fs.take g).map Prod.fst) 0 (fs[g]'(by omega)).2) =
              some domD ∧
            (∀ (e' : DExpr SessionHead), DExpr.peelPis g bodyD = some e' → ∃ b', e' = .pi domD b')) := by
  have hpeelStep : ∀ (n : Nat) (x : OpenTerm) (xD yD : DExpr SessionHead),
      OpenTerm.toClosedDExpr x = some xD → DExpr.peelPis n xD = some yD →
      (∀ i < n, ∃ dom, x.piDomainAt i = some dom) →
      ∃ b, openPiBodyOpt x n = some b ∧
        OpenTerm.toClosedDExpr b = some yD ∧
        ∀ i < n, ∀ dom, x.piDomainAt i = some dom →
          ∃ e' domD b', DExpr.peelPis i xD = some e' ∧ e' = .pi domD b' ∧
            OpenTerm.toClosedDExpr dom = some domD := by
    intro n; induction n with
    | zero =>
      intro x xD yD hx hp _
      simp only [DExpr.peelPis, Option.some.injEq] at hp; subst hp
      exact ⟨x, rfl, hx, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro x xD yD hx hp hdoms
      obtain ⟨d0, hd0⟩ := hdoms 0 (Nat.zero_lt_succ _)
      cases x with
      | pi d b =>
        simp only [OpenTermH.piDomainAt, Option.some.injEq] at hd0; subst hd0
        simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
        obtain ⟨dD, hdD, bD, hbD, rfl⟩ := hx
        simp only [DExpr.peelPis] at hp
        have ⟨tail, htail, hclTail, hprev⟩ := ih b bD yD hbD hp (fun i hi => hdoms (i + 1) (Nat.succ_lt_succ hi))
        refine ⟨tail, ?_, hclTail, ?_⟩
        · cases n <;> exact htail
        · intro i hi dom hdom
          cases i with
          | zero =>
            simp only [OpenTermH.piDomainAt, Option.some.injEq] at hdom; subst hdom
            exact ⟨.pi dD bD, dD, bD, rfl, rfl, hdD⟩
          | succ i =>
            obtain ⟨e', domD, b', hpe, heq, hcld⟩ := hprev i (Nat.lt_of_succ_lt_succ hi) dom hdom
            exact ⟨e', domD, b', hpe, heq, hcld⟩
      | _ => simp [OpenTermH.piDomainAt] at hd0
  have hpeelAdd : ∀ (a b : Nat) (x y z : DExpr SessionHead),
      DExpr.peelPis a x = some y → DExpr.peelPis b y = some z → DExpr.peelPis (a + b) x = some z := by
    intro a; induction a with
    | zero => intro b x y z h1 h2; simp only [DExpr.peelPis, Option.some.injEq] at h1; subst h1; simpa using h2
    | succ a ih =>
      intro b x y z h1 h2; cases x with
      | pi _ xb =>
        simp only [DExpr.peelPis] at h1
        have := ih b xb y z h1 h2
        simpa [show a + 1 + b = (a + b) + 1 by omega, DExpr.peelPis] using this
      | _ => simp [DExpr.peelPis] at h1
  have hpeelExists : ∀ (a : Nat) (x : OpenTerm) (xD : DExpr SessionHead),
      OpenTerm.toClosedDExpr x = some xD →
      (∀ i < a, ∃ dom, x.piDomainAt i = some dom) →
      ∃ yD, DExpr.peelPis a xD = some yD := by
    intro a; induction a with
    | zero => intro _ xD _ _; exact ⟨xD, rfl⟩
    | succ a ih =>
      intro x xD hx hdoms
      obtain ⟨d0, hd0⟩ := hdoms 0 (Nat.zero_lt_succ _)
      cases x with
      | pi d b =>
        simp only [OpenTerm.toClosedDExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hx
        obtain ⟨_, _, bD, hbD, rfl⟩ := hx
        exact ih b bD hbD (fun i hi => hdoms (i + 1) (Nat.succ_lt_succ hi))
      | _ => simp [OpenTermH.piDomainAt] at hd0
  have hallDoms : ∀ i < ps.length + fs.length, ∃ dom, t.piDomainAt i = some dom := by
    intro i hi
    rw [hbind, ← openTerm_bindRaw_append, openTerm_bindRaw_piDomainAt (ps ++ fs) ret i (by simp; omega)]
    exact ⟨_, rfl⟩
  have ⟨bodyT, hbodyT, hclBody, hdomsP⟩ := hpeelStep ps.length t rD bodyD hclose hpeel
    (fun i hi => hallDoms i (by omega))
  intro k hk
  have hkDoms : ∀ i < k, ∃ dom, bodyT.piDomainAt i = some dom := by
    intro i hi
    have hshift : ∀ (n : Nat) (x b : OpenTerm),
        openPiBodyOpt x n = some b →
        b.piDomainAt i = x.piDomainAt (n + i) := by
      intro n; induction n with
      | zero => intro x b h; injection h with hx; subst hx; simp
      | succ n ih =>
        intro x b h; cases x with
        | pi _ x' =>
          cases n with
          | zero =>
            simp only [openPiBodyOpt, OpenTermH.piBodyAt, Option.some.injEq] at h; subst h
            rw [show 1 + i = i + 1 by omega]; rfl
          | succ n' =>
            have := ih x' b h
            simpa [OpenTermH.piDomainAt, show n' + 1 + 1 + i = (n' + 1 + i) + 1 by omega] using this
        | _ => simp [openPiBodyOpt, OpenTermH.piBodyAt] at h
    rw [hshift ps.length t bodyT hbodyT]
    exact hallDoms (ps.length + i) (by omega)
  obtain ⟨tailD, htailD⟩ := hpeelExists k bodyT bodyD hclBody hkDoms
  have ⟨_, _, _, hdomsK⟩ := hpeelStep k bodyT bodyD tailD hclBody htailD hkDoms
  refine ⟨tailD, htailD, ?_⟩
  intro g hg
  have hshift : ∀ (n : Nat) (x b : OpenTerm),
      openPiBodyOpt x n = some b →
      b.piDomainAt g = x.piDomainAt (n + g) := by
    intro n; induction n with
    | zero => intro x b h; injection h with hx; subst hx; simp
    | succ n ih =>
      intro x b h; cases x with
      | pi _ x' =>
        cases n with
        | zero =>
          simp only [openPiBodyOpt, OpenTermH.piBodyAt, Option.some.injEq] at h; subst h
          rw [show 1 + g = g + 1 by omega]; rfl
        | succ n' =>
          have := ih x' b h
          simpa [OpenTermH.piDomainAt, show n' + 1 + 1 + g = (n' + 1 + g) + 1 by omega] using this
      | _ => simp [openPiBodyOpt, OpenTermH.piBodyAt] at h
  have hdomT : t.piDomainAt (ps.length + g) =
      some (abstractPrefix (ps.map Prod.fst ++ (fs.take g).map Prod.fst) 0 (fs[g]'(by omega)).2) := by
    rw [hbind, ← openTerm_bindRaw_append, openTerm_bindRaw_piDomainAt (ps ++ fs) ret (ps.length + g) (by simp; omega)]
    have htake : ((ps ++ fs).take (ps.length + g)).map Prod.fst = ps.map Prod.fst ++ (fs.take g).map Prod.fst := by
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.map_append]
    have hget : (ps ++ fs)[ps.length + g]'(by simp; omega) = fs[g]'(by omega) := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    rw [htake, hget]
  have hdomB : bodyT.piDomainAt g =
      some (abstractPrefix (ps.map Prod.fst ++ (fs.take g).map Prod.fst) 0 (fs[g]'(by omega)).2) := by
    rw [hshift ps.length t bodyT hbodyT, hdomT]
  obtain ⟨e0, domD, b0, hpe0, heq0, hcld0⟩ := hdomsK g hg _ hdomB
  refine ⟨domD, hcld0, fun e' hpe' => ?_⟩
  rw [hpe0] at hpe'; injection hpe' with he'; subst he'; exact ⟨b0, heq0⟩

/-- Peeling `g` pi binders off `ReplaceBodyAt ... 0 bodyPub σ bodyExp τ` gives `ReplaceBodyAt ... g`
on the `g`-th pi domains whenever `peelPis g` yields `.pi domPub _` and `.pi domExp _`. -/
private theorem replaceBodyAt_peelPi_domain {Hd Pl : Type}
    {containers : Hd → Option (Leap.SessionTheory.ContainerAt Hd Pl)}
    {primary : List Hd} {privAt : Nat → Hd} {litSupport : Bool → Hd → Prop}
    {np : Nat} {lsB : List RawUniv} :
    ∀ (k : Nat) {cb : Nat} {e out : DExpr Hd} {σ τ : Leap.SessionTheory.RunState Hd Pl},
      ReplaceBodyAt containers primary privAt litSupport np lsB cb e σ out τ →
      ∀ {e' out' : DExpr Hd},
        DExpr.peelPis k e = some e' → DExpr.peelPis k out = some out' →
        ∃ σ' τ', σ.1 <+: σ'.1 ∧ τ'.1 <+: τ.1 ∧
          ReplaceBodyAt containers primary privAt litSupport np lsB (cb + k) e' σ' out' τ'
  | 0, cb, e, out, σ, τ, hrb, e', out', h1, h2 => by
    simp only [DExpr.peelPis, Option.some.injEq] at h1 h2; subst h1; subst h2
    exact ⟨σ, τ, List.prefix_refl _, List.prefix_refl _, by simpa using hrb⟩
  | k + 1, cb, e, out, σ, τ, hrb, e', out', h1, h2 => by
    cases e with
    | pi A B =>
      simp only [DExpr.peelPis] at h1
      cases hrb with
      | existing hhit _ _ _ => simp [ContainerHit, DExpr.spine] at hhit
      | allocate hhit _ _ _ _ => simp [ContainerHit, DExpr.spine] at hhit
      | leaf hleaf => cases hleaf
      | @pi _ _ _ A' B' _ σ₁ _ hA hB =>
        simp only [DExpr.peelPis] at h2
        obtain ⟨σ', τ', hpre1, hpre2, hrb'⟩ := replaceBodyAt_peelPi_domain k hB h1 h2
        obtain ⟨Δ, hΔ, _, _⟩ := ReplaceBodyAt.delta_spec hA
        have hpre0 : σ.1 <+: σ₁.1 := ⟨Δ, hΔ.symm⟩
        exact ⟨σ', τ', hpre0.trans hpre1, hpre2, by simpa [show cb + 1 + k = cb + (k + 1) by omega] using hrb'⟩
    | _ => simp [DExpr.peelPis] at h1

/-- Helper: `teleOfFn` entry lookup via `Ctx.get`. -/
private theorem ctx_get_teleOfFn {ζ : Sigs} {ℓ a : Nat} :
    ∀ (n : Nat) (f : (i : Fin n) → Expr ζ ℓ (a + i.val))
      (Γ₀ : Ctx ζ ℓ 0 a) (i : Fin n),
      (Γ₀ ++ teleOfFn n f).get ⟨a + i.val, by omega⟩ =
        (f i).rename (fun w => ⟨w.val, by have := w.isLt; omega⟩)
  | 0, _, _, i => i.elim0
  | n + 1, f, Γ₀, i => by
    change ((Γ₀ ++ teleOfFn n (fun j => f j.castSucc)).snoc (f (Fin.last n))).get ⟨a + i.val, by omega⟩ = _
    cases i using Fin.lastCases with
    | last =>
      have hlast : (⟨a + (Fin.last n).val, by simp⟩ : Var (a + (n + 1))) = Fin.last (a + n) := Fin.ext (by simp)
      rw [hlast, Ctx.get_last]
      simp only [Expr.wk, Expr.wkFrom]; congr 1; funext u; ext; simp [Ren.wkFrom, u.isLt]
    | cast j =>
      have hcast : (⟨a + j.castSucc.val, by omega⟩ : Var (a + (n + 1))) =
          (⟨a + j.val, by omega⟩ : Var (a + n)).castSucc := Fin.ext (by simp)
      rw [hcast, ctx_get_snoc_castSucc, ctx_get_teleOfFn n (fun j => f j.castSucc) Γ₀ j]
      simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]; congr 1; funext u; ext
      have hu : u.val < a + n := by have := u.isLt; have := j.isLt; omega
      simp [Ren.comp, Ren.wkFrom, hu]

/-- A prefix of a telescope built from a function uses the same entries at the smaller indices. -/
theorem teleTake_teleOfFn {ζ : Sigs} {ℓ a : Nat} :
    ∀ {n : Nat} (f : (i : Fin n) → Expr ζ ℓ (a + i.val)) (k : Nat) (hk : k ≤ n),
      teleTake (teleOfFn n f) k hk = teleOfFn k (fun j => f ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
  | _, _, 0, _ => by rw [teleTake_zero]; rfl
  | n, f, k + 1, hk => by
    rw [teleTake_succ (teleOfFn n f) ⟨k, hk⟩, teleTake_teleOfFn f k (Nat.le_of_succ_le hk)]
    change (teleOfFn k _).snoc _ = (teleOfFn k _).snoc _
    congr 1; exact teleAt_teleOfFn f ⟨k, hk⟩

private theorem ctx_get_teleTake_of_teleOfFn {ζ : Sigs} {ℓ a n : Nat}
    (f : (i : Fin n) → Expr ζ ℓ (a + i.val)) (Γ₀ : Ctx ζ ℓ 0 a)
    (k : Nat) (hk : k ≤ n) (i : Fin k) :
    (Γ₀ ++ teleTake (teleOfFn n f) k hk).get ⟨a + i.val, by omega⟩ =
      (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩).rename (fun w => ⟨w.val, by have := w.isLt; have := i.isLt; dsimp only at *; omega⟩) := by
  rw [teleTake_teleOfFn f k hk, ctx_get_teleOfFn]

private theorem supportThin_injective {np g : Nat} (L : List (Fin g)) (k : Nat) (hk : k ≤ L.length)
    (hmono : ∀ (i₁ i₂ : Fin L.length), i₁ < i₂ → (L.get i₁).val < (L.get i₂).val) :
    Function.Injective (supportThin (np := np) L k hk) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  by_cases ha : a.val < np <;> by_cases hb : b.val < np
  · simp only [supportThin, ha, hb, ↓reduceDIte] at hv; exact Fin.ext hv
  · simp only [supportThin, ha, hb, ↓reduceDIte] at hv; omega
  · simp only [supportThin, ha, hb, ↓reduceDIte] at hv; omega
  · simp only [supportThin, ha, hb, ↓reduceDIte] at hv
    have hLt : (L[a.val - np]'(by have := a.isLt; omega)).val =
        (L[b.val - np]'(by have := b.isLt; omega)).val := by omega
    have hIdxEq : a.val - np = b.val - np := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h1 | h2
      · exact Nat.ne_of_lt (hmono ⟨a.val - np, by have := a.isLt; omega⟩
          ⟨b.val - np, by have := b.isLt; omega⟩ h1) hLt
      · exact Nat.ne_of_lt (hmono ⟨b.val - np, by have := b.isLt; omega⟩
          ⟨a.val - np, by have := a.isLt; omega⟩ h2) hLt.symm
    exact Fin.ext (by omega)

/-- A support inclusion is a well-typed substitution into the prefix ending just before
the selected field. The commuting thinning equations identify its earlier dependencies. -/
theorem support_inc_ren_substWF {ζ' : Sigs} {E' : Env ζ'} {ℓ np nf : Nat}
    (ls : (g : Fin nf) → List (Fin g.val))
    (inc : ∀ g (i : Fin (ls g).length),
      Fin (np + (ls (Fin.castLE g.isLt.le ((ls g).get i))).length) → Fin (np + i.val))
    (mono : ∀ g, StrictMono (ls g).get)
    (comm : ∀ g i v, (supportThin (np := np) (ls g) i.val i.isLt.le (inc g i v)).val =
      (supportThin (np := np) (ls (Fin.castLE g.isLt.le ((ls g).get i))) _ le_rfl v).val)
    (Γ₀ : Ctx ζ' ℓ 0 np)
    (domFn : (y : Fin nf) →
      Expr ζ' ℓ (np + (ls y).length))
    (g : Fin nf)
    (k : Nat) (hk : k < (ls g).length)
    (hΓK : E'[Γ₀ ++ teleTake (teleOfFn (ls g).length fun i =>
      (domFn (Fin.castLE g.isLt.le ((ls g).get i))).subst
        (Ren.toSubst (inc g i))) k (Nat.le_of_lt hk)] ⊢ ok) :
    let L := ls g
    let i : Fin L.length := ⟨k, hk⟩
    let x := Fin.castLE g.isLt.le (L.get i)
    E'[Γ₀ ++ teleTake (teleOfFn L.length fun j =>
      (domFn (Fin.castLE g.isLt.le (L.get j))).subst (Ren.toSubst (inc g j))) k (Nat.le_of_lt hk)] ⊢
      Ren.toSubst (inc g i) ⊣
      (Γ₀ ++ teleOfFn (ls x).length fun j =>
        (domFn (Fin.castLE x.isLt.le ((ls x).get j))).subst (Ren.toSubst (inc x j))) := by
  intro L i x w
  have hkL : k < L.length := hk
  let incI := inc g i
  have hinc_lt : ∀ (w : Var (np + (ls x).length)),
      (incI w).val < np + k := fun w => (incI w).isLt
  have hinc_val : ∀ w,
      (supportThin (np := np) L k (Nat.le_of_lt hk) (incI w)).val =
        (supportThin (np := np) (ls x) _ le_rfl w).val :=
    fun w => comm g i w
  have hvar := hΓK.var (incI w)
  have htyEq : (Γ₀ ++ teleTake (teleOfFn L.length fun j =>
      (domFn (Fin.castLE g.isLt.le (L.get j))).subst (Ren.toSubst (inc g j))) k (Nat.le_of_lt hk)).get (incI w) =
      ((Γ₀ ++ teleOfFn (ls x).length fun j =>
        (domFn (Fin.castLE x.isLt.le ((ls x).get j))).subst
          (Ren.toSubst (inc x j))).get w).subst (Ren.toSubst incI) := by
    rw [expr_subst_toSubst]
    by_cases hwP : w.val < np
    · have hincW : (incI w).val = w.val := by
        have hv := hinc_val w
        simp only [supportThin, hwP, ↓reduceDIte] at hv
        by_cases h1 : (incI w).val < np
        · simp only [h1, ↓reduceDIte] at hv; exact hv
        · simp only [h1, ↓reduceDIte] at hv; omega
      have hinc1 : incI w = (⟨w.val, hwP⟩ : Var np).castLE (Nat.le_add_right np k) := Fin.ext hincW
      have hw1 : w = (⟨w.val, hwP⟩ : Var np).castLE (Nat.le_add_right np _) := Fin.ext rfl
      conv_lhs => rw [hinc1]
      conv_rhs => rw [hw1]
      rw [ctx_get_append_left, ctx_get_append_left, Expr.rename_rename]
      congr 1; funext u; apply Fin.ext
      have huLt : u.val < np := u.isLt
      have hvu := hinc_val ⟨u.val, by omega⟩
      simp only [supportThin, huLt, ↓reduceDIte] at hvu
      by_cases h1 : (incI ⟨u.val, by omega⟩).val < np
      · simp only [h1, ↓reduceDIte] at hvu; exact hvu.symm
      · simp only [h1, ↓reduceDIte] at hvu; omega
    · have hincGe : ¬ (incI w).val < np := by
        intro hlt; have hv := hinc_val w; simp only [supportThin, hlt, hwP, ↓reduceDIte] at hv; omega
      let tX : Fin (ls x).length := ⟨w.val - np, by have := w.isLt; omega⟩
      let tG : Fin k := ⟨(incI w).val - np, by have := hinc_lt w; omega⟩
      have hvG : incI w = ⟨np + tG.val, by dsimp [tG]; have := hinc_lt w; omega⟩ := Fin.ext (by simp [tG]; omega)
      have hvX : w = ⟨np + tX.val, by dsimp [tX]; have := w.isLt; omega⟩ := Fin.ext (by simp [tX]; omega)
      have hEqField : (L[tG.val]'(by have := tG.isLt; omega)).val =
          ((ls x)[tX.val]'tX.isLt).val := by
        have hv := hinc_val w
        simp only [supportThin, hincGe, hwP, ↓reduceDIte] at hv
        have : (L[(incI w).val - np]'(by have := hinc_lt w; omega)).val =
            ((ls x)[w.val - np]'(by have := w.isLt; omega)).val := by omega
        exact this
      have hFieldFin : Fin.castLE g.isLt.le (L.get ⟨tG.val, by have := tG.isLt; omega⟩) =
          Fin.castLE x.isLt.le ((ls x).get tX) :=
        Fin.ext (hEqField)
      conv_lhs => rw [hvG]
      conv_rhs => rw [hvX]
      rw [ctx_get_teleTake_of_teleOfFn _ Γ₀ k (Nat.le_of_lt hk) tG, ctx_get_teleOfFn _ _ Γ₀ tX]
      simp only [expr_subst_toSubst, Expr.rename_rename]
      have hthinInj := supportThin_injective (np := np) L k (Nat.le_of_lt hk)
        (fun _ _ h => mono g h)
      have hgo : ∀ (y₁ y₂ : Fin nf)
          (hy : y₁ = y₂)
          (ρ₁ : Ren (np + (ls y₁).length) (np + k))
          (ρ₂ : Ren (np + (ls y₂).length) (np + k)),
          (∀ u, (supportThin (np := np) L k (Nat.le_of_lt hk) (ρ₁ u)).val =
            (supportThin (np := np) L k (Nat.le_of_lt hk) (ρ₂ (hy ▸ u))).val) →
          (domFn y₁).rename ρ₁ = (domFn y₂).rename ρ₂ := by
        intro y₁ y₂ hy ρ₁ ρ₂ hρ; subst hy; congr 1; funext u; exact hthinInj (Fin.ext (hρ u))
      apply hgo _ _ hFieldFin
      intro u
      have h1 := comm g ⟨tG.val, by omega⟩ u
      have h2 := comm x tX (hFieldFin ▸ u)
      have h3 := comm g i
        (⟨(inc x tX (hFieldFin ▸ u)).val, by
          change (inc x tX (hFieldFin ▸ u)).val < np + (ls x).length
          have htXLt : tX.val < (ls x).length := tX.isLt
          have hlt := (inc x tX (hFieldFin ▸ u)).isLt
          omega⟩)
      have hstep1 : (supportThin (np := np) L k (Nat.le_of_lt hk)
          ⟨(inc g ⟨tG.val, by omega⟩ u).val, by have hlt := (inc g ⟨tG.val, by omega⟩ u).isLt; dsimp only at hlt; omega⟩).val =
          (supportThin (np := np) L tG.val (by omega) (inc g ⟨tG.val, by omega⟩ u)).val := by
        by_cases hu : (inc g ⟨tG.val, by omega⟩ u).val < np <;> simp [supportThin, hu]
      have hstep2 : (supportThin (np := np) (ls x)
          (ls x).length le_rfl
          ⟨(inc x tX (hFieldFin ▸ u)).val, by have := (inc x tX (hFieldFin ▸ u)).isLt; omega⟩).val =
          (supportThin (np := np) (ls x) tX.val tX.isLt.le
            (inc x tX (hFieldFin ▸ u))).val := by
        by_cases hu : (inc x tX (hFieldFin ▸ u)).val < np <;> simp [supportThin, hu]
      have hcastThin : ∀ (y₁ y₂ : Fin nf)
          (hy : y₁ = y₂) (u : Var _),
          (supportThin (np := np) (ls y₁) _ le_rfl u).val =
          (supportThin (np := np) (ls y₂) _ le_rfl (hy ▸ u)).val := by
        intro y₁ y₂ hy u; subst hy; rfl
      calc (supportThin (np := np) L k (Nat.le_of_lt hk) _).val
          = (supportThin (np := np) L tG.val _ (inc g ⟨tG.val, by omega⟩ u)).val := hstep1
        _ = (supportThin (np := np) (ls (Fin.castLE g.isLt.le (L.get ⟨tG.val, by omega⟩))) _ le_rfl u).val := h1
        _ = (supportThin (np := np) (ls (Fin.castLE x.isLt.le ((ls x).get tX))) _ le_rfl (hFieldFin ▸ u)).val := hcastThin _ _ hFieldFin u
        _ = (supportThin (np := np) (ls x) tX.val _ (inc x tX (hFieldFin ▸ u))).val := h2.symm
        _ = (supportThin (np := np) (ls x) _ le_rfl _).val := hstep2.symm
        _ = (supportThin (np := np) L k (Nat.le_of_lt hk) (inc g i _)).val := h3.symm
  rwa [htyEq] at hvar

private theorem support_castThinReads {ζ' : Sigs} {E' : Env ζ'} {pre' : punitEnv.as ⟶ E'.as}
    {ρ' : Roles E' pre'} {ps : List Name} {hnd : ps.Nodup}
    {priv : Nat → Name} {Pids Fids : List Nat} {np g : Nat}
    (hPidsLen : Pids.length = np) (hgF : g ≤ Fids.length)
    (hndF : (Pids ++ Fids.take g).Nodup)
    (L : List (Fin g)) (hLmono : ∀ (i₁ i₂ : Fin L.length), i₁ < i₂ → (L.get i₁).val < (L.get i₂).val)
    (Γ' : Ctx ζ' ps.length 0 (np + L.length))
    (t : OpenTerm) (eD : DExpr SessionHead) (e : Expr ζ' ps.length (np + L.length))
    (hcl : t.ClosedAt 0)
    (htoC : OpenTerm.toClosedDExpr (abstractPrefix (Pids ++ Fids.take g) 0 t) = some eD)
    (hr : Reads E' .all ρ' ps hnd (LocalContext.ofCtx Γ')
      (localMapT (Pids ++ L.map (fun i => Fids[i.val]'(by have := i.isLt; omega))) (np + L.length))
      (OpenTerm.close priv t) e) :
    Reads E' .all ρ' ps hnd (LocalContext.ofCtx Γ')
      (fun _ => none) (dexprToTerm priv (thinDExpr g L 0 eD)) e := by
  have hlen0 : Pids.length + L.length + 0 = np + L.length := by omega
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Γ₁ : Ctx ζ' ps.length 0 n₁) (e₁ : Expr ζ' ps.length n₁)
      (φ : Nat → Option (Var n₁)),
      Reads E' .all ρ' ps hnd (LocalContext.ofCtx Γ₁) φ (OpenTerm.close priv t) e₁ →
      Reads E' .all ρ' ps hnd (LocalContext.ofCtx (Γ₁.castEnd hn))
        (fun x => (φ x).map (Fin.cast hn)) (OpenTerm.close priv t) (e₁.rename (Fin.cast hn)) := by
    intro _ _ hn _ _ φ h; subst hn
    have h1 : (fun x => (φ x).map (Fin.cast rfl)) = φ := by funext x; cases φ x <;> rfl
    rw [h1, show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]; exact h
  have hr' := hcast hlen0.symm Γ' e _ hr
  have hφEq : (fun x => (localMapT (Pids ++ L.map (fun i => Fids[i.val]'(by have := i.isLt; omega)))
        (np + L.length) x).map (Fin.cast hlen0.symm)) =
      liftFreeN 0 (localMapT (Pids ++ L.map (fun i => Fids[i.val]'(by have := i.isLt; omega)))
        (Pids.length + L.length)) := by
    funext x; simp only [liftFreeN, localMapT]
    cases (Pids ++ L.map _).idxOf? x with
    | none => rfl
    | some pos =>
      by_cases h1 : pos < np + L.length
      · have h2 : pos < Pids.length + L.length := by omega
        simp only [h1, h2, ↓reduceDIte, Option.map_some]; rfl
      · have h2 : ¬ pos < Pids.length + L.length := by omega
        simp only [h1, h2, ↓reduceDIte, Option.map_none]
  rw [hφEq] at hr'
  have hres := reads_thin_of_localMapT (E := E') (R := .all) (ρ := ρ') (ps := ps)
    (hnd := hnd) priv Pids Fids g hgF hndF L hLmono 0
    t eD (e.rename (Fin.cast hlen0.symm)) hcl htoC hr'
  have huncast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Γ₁ : Ctx ζ' ps.length 0 n₁) (e₁ : Expr ζ' ps.length n₁) (u : Term),
      Reads E' .all ρ' ps hnd (LocalContext.ofCtx (Γ₁.castEnd hn))
        (fun _ => none) u (e₁.rename (Fin.cast hn)) →
      Reads E' .all ρ' ps hnd (LocalContext.ofCtx Γ₁) (fun _ => none) u e₁ := by
    intro _ _ hn _ _ _ h; subst hn
    rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id] at h; exact h
  exact huncast hlen0.symm Γ' e _ hres

private theorem support_restore_dom_empty (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin ((b.types[s]).ctors.length))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hΓpFull : bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++
      supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢ ok)
    (hCtxFull : CtxEquiv bev.fe.pubEnv
      (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev
        (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g))
      (bev.fe.paramsUp b.types.length ++
        supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g))
    (hCtxRestEq : restoreMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) =
      bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev
        (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g))
    (rPub : DExpr SessionHead) (domPubD : DExpr SessionHead)
    (hsSeeds : s.val < syn.seeds.length) (hcSeeds : c.val < (syn.seeds[s.val]'hsSeeds).length)
    (hclosePub' : (syn.pubRoot s c).toOpen.toClosedDExpr = some rPub)
    (hpeelPub : DExpr.peelPis b.params rPub = some ((syn.seeds[s.val]'hsSeeds)[c.val]'hcSeeds))
    (hpiDomPubD : ∀ e', DExpr.peelPis g.val ((syn.seeds[s.val]'hsSeeds)[c.val]'hcSeeds) = some e' →
      ∃ b1, e' = .pi domPubD b1)
    (hrdP_thin : Reads bev.fe.pubEnv .all
      (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (bev.fe.paramsUp b.types.length ++
        supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g))
      (fun _ => none) (dexprToTerm bev.priv (thinDExpr g.val (supportFinsT (syn.pubFields s c) g.val) 0 domPubD))
      (bev.support s c hq g).domW)
    (hreg : syn.registry = []) :
    bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++
      supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      restoreMap P b syn bev (bev.support s c hq g).dom ≡
      (bev.support s c hq g).domW : .sort (bev.support s c hq g).uW := by
  let p := b.types.length
  let r := syn.registry.length
  let j : Fin (memberCountT b syn.registry) := Fin.castAdd r s
  let cExp : Fin (ctorsOfT syn.outss j.val) := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let sv := bev.support s c hq
  let inc := bev.inc s c hq
  let L := supportFinsT (syn.pubFields s c) g.val
  have hPubLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hPubRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hExpOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
  have hP_len : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPsLenPub : (syn.pubParams s c).length = bev.fe.np := by
    have := congrArg List.length hPubLay.1; simp [hP_len, ← bev.np_eq] at this; exact this
  have hPsLenExp : (syn.ctorParams j cExp).length = bev.fe.np := by
    have := congrArg List.length hExpOpen.1; simp [hP_len, ← bev.np_eq] at this; exact this
  have hFsLenExp : (syn.fields j cExp).length = ev.nf := (bev.dims_ctor j cExp).symm
  have hFsLenPub : (syn.pubFields s c).length = (bev.pubCtor s c).nf := (bev.dims_pub s c).symm
  have hnfEq : (bev.pubCtor s c).nf = ev.nf := bev.nf_eq s c
  have hPidsLen : (syn.P.map Prod.fst).length = bev.fe.np := by simp [hP_len, bev.np_eq]
  have ⟨⟨xE, domE, hgetE, hrdE_raw⟩, _⟩ := bev.restrictedReads s c hq g
  have hgLtExp : g.val < (syn.fields j cExp).length := by rw [hFsLenExp]; exact g.isLt
  have hdomE_eq : domE = ((syn.fields j cExp)[g.val]'hgLtExp).2 := by
    rw [List.getElem?_eq_getElem hgLtExp] at hgetE; exact (Prod.mk.inj (Option.some.inj hgetE)).2.symm
  subst hdomE_eq
  have hexpIdsEq : (L.filterMap fun i => ((syn.fields j cExp)[i.val]?).map Prod.fst) =
      L.map (fun i => ((syn.fields j cExp).map Prod.fst)[i.val]'(by have := i.isLt; simp; omega)) := by
    clear hrdE_raw hgetE
    induction L with
    | nil => rfl
    | cons a l ihl =>
      simp [List.getElem?_eq_getElem (show a.val < (syn.fields j cExp).length by have := a.isLt; omega), ihl]
  have hndExpG : (syn.P.map Prod.fst ++ ((syn.fields j cExp).map Prod.fst).take g.val).Nodup :=
    hExpOpen.2.2.2.2.1.sublist (List.Sublist.append (List.Sublist.refl _) (List.take_sublist g.val _))
  have hClExp : ((syn.fields j cExp)[g.val]'(by omega)).2.ClosedAt 0 :=
    hExpOpen.2.2.2.2.2.2.1 _ (List.getElem_mem _)
  have hexpRoot := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp).1 hreg
  have hrootEq : syn.expandedRoot j cExp = (syn.pubRoot s c).toOpen := by
    have hs' : (b.types[j.val]?).bind (·.ctors[cExp.val]?) = some ((b.types[s]).ctors[c]) := by
      simp [j, cExp, Fin.castAdd]
    rw [hs'] at hexpRoot
    rw [hPubRoot]; exact (Option.some.inj hexpRoot).symm
  have hcloseExp : OpenTerm.toClosedDExpr (syn.expandedRoot j cExp) = some rPub := by
    rw [hrootEq]; exact hclosePub'
  have hpeelPub' : DExpr.peelPis (syn.pubParams s c).length rPub = some ((syn.seeds[s.val]'hsSeeds)[c.val]'hcSeeds) := by
    simpa [hPsLenPub, bev.np_eq] using hpeelPub
  have hpeelExp' : DExpr.peelPis (syn.ctorParams j cExp).length rPub =
      some ((syn.seeds[s.val]'hsSeeds)[c.val]'hcSeeds) := by
    simpa [hPsLenExp, bev.np_eq] using hpeelPub
  obtain ⟨_, _, hExpDomSpec⟩ := peelPis_bindRaw_domain hExpOpen.2.1 hcloseExp hpeelExp' (g.val + 1) (by omega)
  obtain ⟨domExpD, hclDomExpD, hpiDomExpD⟩ := hExpDomSpec g.val (Nat.lt_succ_self _)
  obtain ⟨e', hpe', _⟩ := peelPis_bindRaw_domain hPubLay.2.1 hclosePub' hpeelPub' g.val (by omega)
  obtain ⟨b1, hb1⟩ := hpiDomPubD e' hpe'
  obtain ⟨b2, hb2⟩ := hpiDomExpD e' hpe'
  rw [hb1] at hb2; injection hb2 with hdomEq _
  subst hdomEq
  have hclDomExpD' : OpenTerm.toClosedDExpr (abstractPrefix (syn.P.map Prod.fst ++ ((syn.fields j cExp).map Prod.fst).take g.val) 0
      ((syn.fields j cExp)[g.val]'(by omega)).2) = some domPubD := by
    simpa [hExpOpen.1, List.map_take] using hclDomExpD
  have hrdE_thin := support_castThinReads hPidsLen (by simp; omega) hndExpG L
    (supportFinsT_strictMono (syn.pubFields s c) g.val) (bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc g)
    _ domPubD (sv g).dom hClExp hclDomExpD' (by rw [← hexpIdsEq]; exact hrdE_raw.1)
  have hres := restore_reads_equiv_gen P b syn bev hlay
    (Ξ_exp := LocalContext.ofCtx (bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc g))
    (Ξ_pub := LocalContext.ofCtx (bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc g))
    (by rw [localTele_ofCtx_toCtx]; exact hΓpFull)
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx, hCtxRestEq]; exact hCtxFull)
    (fun v => Or.inl (by rw [localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]; rfl))
    hrdE_thin hrdP_thin
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact (bev.supported s c hq g).domW_typed)
  simpa [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] using hres

private theorem support_restore_dom_nonempty (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin ((b.types[s]).ctors.length))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hΓpFull : bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++
      supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢ ok)
    (hΓeFull : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢ ok)
    (hCtxFull : CtxEquiv bev.fe.pubEnv
      (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev
        (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g))
      (bev.fe.paramsUp b.types.length ++
        supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g))
    (hCtxRestEq : restoreMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) =
      bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev
        (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g))
    (rPub : DExpr SessionHead) (domPubD : DExpr SessionHead)
    (hsSeeds : s.val < syn.seeds.length) (hcSeeds : c.val < (syn.seeds[s.val]'hsSeeds).length)
    (hclosePub' : (syn.pubRoot s c).toOpen.toClosedDExpr = some rPub)
    (hpeelPub : DExpr.peelPis b.params rPub = some ((syn.seeds[s.val]'hsSeeds)[c.val]'hcSeeds))
    (hpiDomPubD : ∀ e', DExpr.peelPis g.val ((syn.seeds[s.val]'hsSeeds)[c.val]'hcSeeds) = some e' →
      ∃ b1, e' = .pi domPubD b1)
    (hrdP_thin : Reads bev.fe.pubEnv .all
      (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (bev.fe.paramsUp b.types.length ++
        supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g))
      (fun _ => none) (dexprToTerm bev.priv (thinDExpr g.val (supportFinsT (syn.pubFields s c) g.val) 0 domPubD))
      (bev.support s c hq g).domW)
    (hreg : syn.registry ≠ []) :
    bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++
      supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      restoreMap P b syn bev (bev.support s c hq g).dom ≡
      (bev.support s c hq g).domW : .sort (bev.support s c hq g).uW := by
  let p := b.types.length
  let r := syn.registry.length
  let j : Fin (memberCountT b syn.registry) := Fin.castAdd r s
  let cExp : Fin (ctorsOfT syn.outss j.val) := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let sv := bev.support s c hq
  let inc := bev.inc s c hq
  let L := supportFinsT (syn.pubFields s c) g.val
  have hPubLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hExpOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
  have hP_len : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPsLenPub : (syn.pubParams s c).length = bev.fe.np := by
    have := congrArg List.length hPubLay.1; simp [hP_len, ← bev.np_eq] at this; exact this
  have hPsLenExp : (syn.ctorParams j cExp).length = bev.fe.np := by
    have := congrArg List.length hExpOpen.1; simp [hP_len, ← bev.np_eq] at this; exact this
  have hFsLenExp : (syn.fields j cExp).length = ev.nf := (bev.dims_ctor j cExp).symm
  have hFsLenPub : (syn.pubFields s c).length = (bev.pubCtor s c).nf := (bev.dims_pub s c).symm
  have hnfEq : (bev.pubCtor s c).nf = ev.nf := bev.nf_eq s c
  have hPidsLen : (syn.P.map Prod.fst).length = bev.fe.np := by simp [hP_len, bev.np_eq]
  have ⟨⟨xE, domE, hgetE, hrdE_raw⟩, _⟩ := bev.restrictedReads s c hq g
  have hgLtExp : g.val < (syn.fields j cExp).length := by rw [hFsLenExp]; exact g.isLt
  have hdomE_eq : domE = ((syn.fields j cExp)[g.val]'hgLtExp).2 := by
    rw [List.getElem?_eq_getElem hgLtExp] at hgetE; exact (Prod.mk.inj (Option.some.inj hgetE)).2.symm
  subst hdomE_eq
  have hexpIdsEq : (L.filterMap fun i => ((syn.fields j cExp)[i.val]?).map Prod.fst) =
      L.map (fun i => ((syn.fields j cExp).map Prod.fst)[i.val]'(by have := i.isLt; simp; omega)) := by
    clear hrdE_raw hgetE
    induction L with
    | nil => rfl
    | cons a l ihl =>
      simp [List.getElem?_eq_getElem (show a.val < (syn.fields j cExp).length by have := a.isLt; omega), ihl]
  have hndExpG : (syn.P.map Prod.fst ++ ((syn.fields j cExp).map Prod.fst).take g.val).Nodup :=
    hExpOpen.2.2.2.2.1.sublist (List.Sublist.append (List.Sublist.refl _) (List.take_sublist g.val _))
  have hClExp : ((syn.fields j cExp)[g.val]'(by omega)).2.ClosedAt 0 :=
    hExpOpen.2.2.2.2.2.2.1 _ (List.getElem_mem _)
  have hpeelPub' : DExpr.peelPis (syn.pubParams s c).length rPub = some ((syn.seeds[s.val]'hsSeeds)[c.val]'hcSeeds) := by
    simpa [hPsLenPub, bev.np_eq] using hpeelPub
  have hqueue := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqSpec := (ReplaceQueueAt.full_spec hqueue).2.2.1
  obtain ⟨hoOut, σc, τc, hσc, hτc, hct⟩ := hqSpec s.val hsSeeds
  have hcOut : c.val < (syn.outss[s.val]'hoOut).length := by
    rw [(ReplaceCtorsAt.delta_spec hct).1]; exact hcSeeds
  obtain ⟨σb, τb, _, _, h3b, hrb⟩ := ReplaceCtorsAt.getElem hct hcSeeds hcOut
  have hτb : τb.1 <+: syn.registry := List.IsPrefix.trans h3b hτc
  have ⟨rExp, bodyExp, hcloseExp, hpeelExp, houtSome⟩ :=
    (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp).2 hreg
  have hbodyExpEq : bodyExp = (syn.outss[s.val]'hoOut)[c.val]'hcOut := by
    simp only [j, cExp, Fin.castAdd, Fin.cast, Fin.val_castLE] at houtSome
    rw [List.getElem?_eq_getElem hoOut, Option.bind_some, List.getElem?_eq_getElem hcOut] at houtSome
    exact (Option.some.inj houtSome).symm
  subst hbodyExpEq
  have hpeelExp' : DExpr.peelPis (syn.ctorParams j cExp).length rExp =
      some ((syn.outss[s.val]'hoOut)[c.val]'hcOut) := by
    simpa [hPsLenExp, bev.np_eq] using hpeelExp
  obtain ⟨_, _, hExpDomSpec⟩ := peelPis_bindRaw_domain hExpOpen.2.1 hcloseExp hpeelExp' (g.val + 1) (by omega)
  obtain ⟨domExpD, hclDomExpD, hpiDomExpD⟩ := hExpDomSpec g.val (Nat.lt_succ_self _)
  obtain ⟨ePubG, hpePubG, _⟩ := peelPis_bindRaw_domain hPubLay.2.1 hclosePub' hpeelPub' g.val (by omega)
  obtain ⟨eExpG, hpeExpG, _⟩ := peelPis_bindRaw_domain hExpOpen.2.1 hcloseExp hpeelExp' g.val (by omega)
  obtain ⟨bPubG, hbPubG⟩ := hpiDomPubD ePubG hpePubG
  obtain ⟨bExpG, hbExpG⟩ := hpiDomExpD eExpG hpeExpG
  obtain ⟨σg, τg, _, hτgPre, hrbG⟩ := replaceBodyAt_peelPi_domain g.val hrb hpePubG hpeExpG
  rw [hbPubG, hbExpG] at hrbG
  have hrbDom : ∃ τdom, σg.1 <+: syn.registry ∧ τdom.1 <+: syn.registry ∧
      ReplaceBodyAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
        sessionLitSupport b.params (syn.universes.map .param) (g.val + 0) domPubD σg domExpD τdom := by
    generalize h1 : DExpr.pi domPubD bPubG = e1 at hrbG
    generalize h2 : DExpr.pi domExpD bExpG = e2 at hrbG
    cases hrbG with
    | existing hhit _ _ _ => subst h1; simp [ContainerHit, DExpr.spine] at hhit
    | allocate hhit _ _ _ _ => subst h1; simp [ContainerHit, DExpr.spine] at hhit
    | leaf hleaf => subst h1; cases hleaf
    | app _ _ _ => cases h1
    | lam _ _ => cases h1
    | letE _ _ _ => cases h1
    | proj _ => cases h1
    | @pi _ _ _ _ _ _ τdom _ hA hB =>
      cases h1; cases h2
      obtain ⟨ΔB, hΔB, _, _⟩ := ReplaceBodyAt.delta_spec hB
      have hτdomPre : τdom.1 <+: τg.1 := ⟨ΔB, hΔB.symm⟩
      have hσgReg : σg.1 <+: syn.registry := by
        obtain ⟨ΔA, hΔA, _, _⟩ := ReplaceBodyAt.delta_spec hA
        have hApre : σg.1 <+: τdom.1 := ⟨ΔA, hΔA.symm⟩
        exact (hApre.trans hτdomPre).trans (hτgPre.trans hτb)
      exact ⟨τdom, hσgReg, hτdomPre.trans (hτgPre.trans hτb), by simpa using hA⟩
  obtain ⟨τdom, hσgReg, hτdomReg, hrbDom⟩ := hrbDom
  have hrbThin := replaceBodyAt_thin (g := g.val) (L := L) hrbDom (d := 0) rfl
  have hclDomExpD' : OpenTerm.toClosedDExpr (abstractPrefix (syn.P.map Prod.fst ++ ((syn.fields j cExp).map Prod.fst).take g.val) 0
      ((syn.fields j cExp)[g.val]'(by omega)).2) = some domExpD := by
    simpa [hExpOpen.1, List.map_take] using hclDomExpD
  have hrdE_thin := support_castThinReads hPidsLen (by simp; omega) hndExpG L
    (supportFinsT_strictMono (syn.pubFields s c) g.val) (bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc g)
    _ domExpD (sv g).dom hClExp hclDomExpD' (by rw [← hexpIdsEq]; exact hrdE_raw.1)
  have hparamWF : bev.fe.pubEnv[bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc g] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣ bev.fe.paramsUp p := by
    intro q
    have hv := hΓpFull.var (q.castLE (Nat.le_add_right bev.fe.np L.length))
    rw [ctx_get_append_left] at hv
    have hty : ((bev.fe.paramsUp p).get q).rename (Fin.castLE (Nat.le_add_right bev.fe.np L.length)) =
        ((bev.fe.paramsUp p).get q).subst (fun q' : Fin bev.fe.np => .var ⟨q'.val, by omega⟩) := by
      rw [Expr.subst_vars]; rfl
    rwa [hty] at hv
  have hres := replaceBody_restore_defeq P b syn bev hlay (cb := L.length)
    (by simpa using hrbThin) hσgReg hτdomReg
    (Ξ_exp := LocalContext.ofCtx (bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc g))
    (Ξ_pub := LocalContext.ofCtx (bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc g))
    (x' := (sv g).dom) (x := (sv g).domW)
    (T_exp := .sort (ev.u g)) (T_pub := .sort (sv g).uW)
    (by rw [localTele_ofCtx_toCtx]; exact hΓeFull)
    (by rw [localTele_ofCtx_toCtx]; exact hΓpFull)
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx, hCtxRestEq]; exact hCtxFull)
    (fun v => Or.inl (by rw [localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]; rfl))
    (Nat.le_add_right bev.fe.np L.length)
    (fun q => by rw [localTele_ofCtx_letSubst]; rfl)
    (by rw [localTele_ofCtx_toCtx]; exact hparamWF)
    hrdE_thin hrdP_thin
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact (bev.supported s c hq g).dom_typed)
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact (bev.supported s c hq g).domW_typed)
  simpa [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] using hres

private theorem support_restore_dom_step (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin ((b.types[s]).ctors.length))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hΓpFull : bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++
      supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢ ok)
    (hΓeFull : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢ ok)
    (hCtxFull : CtxEquiv bev.fe.pubEnv
      (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev
        (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g))
      (bev.fe.paramsUp b.types.length ++
        supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g)) :
    bev.fe.pubEnv[bev.fe.paramsUp b.types.length ++
      supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      restoreMap P b syn bev (bev.support s c hq g).dom ≡
      (bev.support s c hq g).domW : .sort (bev.support s c hq g).uW := by
  let p := b.types.length
  let r := syn.registry.length
  let ℓ₀ := syn.universes.length
  let j : Fin (memberCountT b syn.registry) := Fin.castAdd r s
  let cExp : Fin (ctorsOfT syn.outss j.val) := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let sv := bev.support s c hq
  let inc := bev.inc s c hq
  let pubEv := bev.pubCtor s c
  let L := supportFinsT (syn.pubFields s c) g.val
  have hPubLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hPubRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hP_len : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPsLenPub : (syn.pubParams s c).length = bev.fe.np := by
    have := congrArg List.length hPubLay.1; simp [hP_len, ← bev.np_eq] at this; exact this
  have hFsLenPub : (syn.pubFields s c).length = pubEv.nf := (bev.dims_pub s c).symm
  have hnfEq : pubEv.nf = ev.nf := bev.nf_eq s c
  have hparamsRest : restoreMapCtx P b syn bev (bev.fe.paramsUp (p + r)) = bev.fe.paramsUp p := by
    simp only [restoreMapCtx, FormerEv.paramsUp]
    exact axMapCtx_of_prefix (famAxPrefix P.ζ ℓ₀ p) (restoreTerm P b syn bev) bev.fe.params
  have hCtxRestEq : restoreMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc g) =
      bev.fe.paramsUp p ++ restoreMapCtx P b syn bev (supportTele bev.fe sv inc g) := by
    rw [restoreMapCtx, axMapCtx_append, ← restoreMapCtx, ← restoreMapCtx, hparamsRest]
  have ⟨_, ⟨xP, domP, hgetP, hrdP_raw⟩⟩ := bev.restrictedReads s c hq g
  have hgLtPub : g.val < (syn.pubFields s c).length := by rw [hFsLenPub, hnfEq]; exact g.isLt
  have hdomP_eq : domP = ((syn.pubFields s c)[g.val]'hgLtPub).2 := by
    rw [List.getElem?_eq_getElem hgLtPub] at hgetP; exact (Prod.mk.inj (Option.some.inj hgetP)).2.symm
  subst hdomP_eq
  have hpubIdsEq : (L.filterMap fun i => ((syn.pubFields s c)[i.val]?).map Prod.fst) =
      L.map (fun i => ((syn.pubFields s c).map Prod.fst)[i.val]'(by have := i.isLt; simp; omega)) := by
    clear hrdP_raw hgetP
    induction L with
    | nil => rfl
    | cons a l ihl =>
      simp [List.getElem?_eq_getElem (show a.val < (syn.pubFields s c).length by have := a.isLt; omega), ihl]
  have hndPubG : (syn.P.map Prod.fst ++ ((syn.pubFields s c).map Prod.fst).take g.val).Nodup :=
    hPubLay.2.2.2.1.sublist (List.Sublist.append (List.Sublist.refl _) (List.take_sublist g.val _))
  have hClPub : ((syn.pubFields s c)[g.val]'(by omega)).2.ClosedAt 0 :=
    hPubLay.2.2.2.2.2.1 _ (List.getElem_mem _)
  have hLmono := supportFinsT_strictMono (syn.pubFields s c) g.val
  have hPidsLen : (syn.P.map Prod.fst).length = bev.fe.np := by simp [hP_len, bev.np_eq]
  have hseeds := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsSeeds : s.val < syn.seeds.length := by rw [← hseeds.length_eq]; exact s.isLt
  have hseedsRel := List.forall₂_iff_get.mp hseeds |>.2 s.val s.isLt hsSeeds
  simp only [List.get_eq_getElem] at hseedsRel
  have hcSeeds : c.val < (syn.seeds[s.val]'hsSeeds).length := by rw [← hseedsRel.length_eq]; exact c.isLt
  have hseedEq := List.forall₂_iff_get.mp hseedsRel |>.2 c.val c.isLt hcSeeds
  simp only [List.get_eq_getElem, Option.bind_eq_some_iff] at hseedEq
  obtain ⟨rPub, hclosePub, hpeelPub⟩ := hseedEq
  have hclosePub' : (syn.pubRoot s c).toOpen.toClosedDExpr = some rPub := by
    simpa [hPubRoot] using hclosePub
  have hpeelPub' : DExpr.peelPis (syn.pubParams s c).length rPub = some ((syn.seeds[s.val]'hsSeeds)[c.val]'hcSeeds) := by
    simpa [hPsLenPub, bev.np_eq] using hpeelPub
  obtain ⟨_, _, hPubDomSpec⟩ := peelPis_bindRaw_domain hPubLay.2.1 hclosePub' hpeelPub' (g.val + 1) (by omega)
  obtain ⟨domPubD, hclDomPubD, hpiDomPubD⟩ := hPubDomSpec g.val (Nat.lt_succ_self _)
  have hclDomPubD' : OpenTerm.toClosedDExpr (abstractPrefix (syn.P.map Prod.fst ++ ((syn.pubFields s c).map Prod.fst).take g.val) 0
      ((syn.pubFields s c)[g.val]'(by omega)).2) = some domPubD := by
    simpa [hPubLay.1, List.map_take] using hclDomPubD
  have hrdP_thin := support_castThinReads hPidsLen (by simp; omega) hndPubG L hLmono
    (bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc g)
    _ domPubD (sv g).domW hClPub hclDomPubD' (by rw [← hpubIdsEq]; exact hrdP_raw.1)
  by_cases hreg : syn.registry = []
  · exact support_restore_dom_empty P b syn bev hlay s c hq g hΓpFull hCtxFull hCtxRestEq
      rPub domPubD hsSeeds hcSeeds hclosePub' hpeelPub hpiDomPubD hrdP_thin hreg
  · exact support_restore_dom_nonempty P b syn bev hlay s c hq g hΓpFull hΓeFull hCtxFull hCtxRestEq
      rPub domPubD hsSeeds hcSeeds hclosePub' hpeelPub hpiDomPubD hrdP_thin hreg

/-- **Support-restricted S2 (`support_restore_ctxEquiv`):** for a qualifying primary member `s`,
constructor `c`, and every field `g`, the support telescopes `restoreMapCtx (supportTele g)` and
`supportTeleW g` are context-equivalent in `fe.pubEnv`, and `restoreMap (sv g).dom ≡ (sv g).domW`! -/
theorem support_restore_ctxEquiv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin ((b.types[s]).ctors.length))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s) :
    let p := b.types.length
    let r := syn.registry.length
    let ev := bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))
    let sv := bev.support s c hq
    let inc := bev.inc s c hq
    ∀ (g : Fin ev.nf),
      (bev.fe.pubEnv[bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc g] ⊢ ok) ∧
      (bev.fe.expEnv[bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc g] ⊢ ok) ∧
      CtxEquiv bev.fe.pubEnv
        (bev.fe.paramsUp p ++ restoreMapCtx P b syn bev (supportTele bev.fe sv inc g))
        (bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc g) ∧
      (bev.fe.pubEnv[bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc g] ⊢
        restoreMap P b syn bev (sv g).dom ≡ (sv g).domW : .sort (sv g).uW) := by
  intro p r ev sv inc
  have hΓpParams : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ ok := paramsUp_pub_wf bev.fe
  have hΓeParams : bev.fe.expEnv[bev.fe.paramsUp (p + r)] ⊢ ok := paramsUp_exp_wf bev.fe
  intro g
  suffices hstrong : ∀ (gn : Nat) (hg : gn < ev.nf),
      let g : Fin ev.nf := ⟨gn, hg⟩
      (bev.fe.pubEnv[bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc g] ⊢ ok) ∧
      (bev.fe.expEnv[bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc g] ⊢ ok) ∧
      CtxEquiv bev.fe.pubEnv
        (bev.fe.paramsUp p ++ restoreMapCtx P b syn bev (supportTele bev.fe sv inc g))
        (bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc g) ∧
      (bev.fe.pubEnv[bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc g] ⊢
        restoreMap P b syn bev (sv g).dom ≡ (sv g).domW : .sort (sv g).uW) by
    exact hstrong g.val g.isLt
  intro gn
  induction gn using Nat.strong_induction_on with
  | ind gn ih =>
    intro hg
    let g : Fin ev.nf := ⟨gn, hg⟩
    let L := supportFinsT (syn.pubFields s c) g.val
    have hStep : ∀ (k : Nat) (hk : k ≤ L.length),
        (bev.fe.pubEnv[bev.fe.paramsUp p ++ teleTake (supportTeleW bev.fe sv inc g) k hk] ⊢ ok) ∧
        (bev.fe.expEnv[bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) k hk] ⊢ ok) ∧
        CtxEquiv bev.fe.pubEnv
          (bev.fe.paramsUp p ++ restoreMapCtx P b syn bev (teleTake (supportTele bev.fe sv inc g) k hk))
          (bev.fe.paramsUp p ++ teleTake (supportTeleW bev.fe sv inc g) k hk) := by
      intro k; induction k with
      | zero =>
        intro hk
        refine ⟨by rw [teleTake_zero, Tele.append_nil]; exact hΓpParams,
          by rw [teleTake_zero, Tele.append_nil]; exact hΓeParams, ?_⟩
        rw [teleTake_zero, teleTake_zero]; exact ctxEquiv_refl hΓpParams
      | succ k ihk =>
        intro hk
        have ⟨hΓpK, hΓeK, hCtxK⟩ := ihk (Nat.le_of_succ_le hk)
        let i : Fin L.length := ⟨k, hk⟩
        let x : Fin ev.nf := supportField bev.fe g (L.get i)
        have hxLt : x.val < gn := (L.get i).isLt
        have ⟨_, _, _, hEqX⟩ := ih x.val hxLt x.isLt
        let incI := inc g i
        have hSubW : bev.fe.pubEnv[bev.fe.paramsUp p ++ teleTake (supportTeleW bev.fe sv inc g) k (Nat.le_of_succ_le hk)] ⊢
            Ren.toSubst incI ⊣ (bev.fe.paramsUp p ++ supportTeleW bev.fe sv inc x) :=
          support_inc_ren_substWF (fun y => supportFinsT (syn.pubFields s c) y.val) inc
            (fun y _ _ h => supportFinsT_strictMono (syn.pubFields s c) y.val _ _ h)
            (bev.inc_eq s c hq) (bev.fe.paramsUp p) (fun y => (sv y).domW) g k hk hΓpK
        have hSubE : bev.fe.expEnv[bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) k (Nat.le_of_succ_le hk)] ⊢
            Ren.toSubst incI ⊣ (bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc x) :=
          support_inc_ren_substWF (fun y => supportFinsT (syn.pubFields s c) y.val) inc
            (fun y _ _ h => supportFinsT_strictMono (syn.pubFields s c) y.val _ _ h)
            (bev.inc_eq s c hq) (bev.fe.paramsUp (p + r)) (fun y => (sv y).dom) g k hk hΓeK
        have hdomW_k := (bev.supported s c hq x).domW_typed.substitution hSubW
        have hdomE_k := (bev.supported s c hq x).dom_typed.substitution hSubE
        have hEq_k := hEqX.substitution hSubW
        have hatW : teleAt (supportTeleW bev.fe sv inc g) i = (sv x).domW.subst (Ren.toSubst incI) :=
          teleAt_teleOfFn _ i
        have hatE : teleAt (supportTele bev.fe sv inc g) i = (sv x).dom.subst (Ren.toSubst incI) :=
          teleAt_teleOfFn _ i
        rw [teleTake_succ (supportTeleW bev.fe sv inc g) i, Tele.append_snoc, hatW]
        rw [teleTake_succ (supportTele bev.fe sv inc g) i, Tele.append_snoc, hatE]
        refine ⟨hΓpK.snoc ⟨_, hdomW_k⟩, hΓeK.snoc ⟨_, hdomE_k⟩, ?_⟩
        change CtxEquiv bev.fe.pubEnv
          ((bev.fe.paramsUp p ++ restoreMapCtx P b syn bev (teleTake (supportTele bev.fe sv inc g) k (Nat.le_of_succ_le hk))).snoc
            (restoreMap P b syn bev ((sv x).dom.subst (Ren.toSubst incI))))
          ((bev.fe.paramsUp p ++ teleTake (supportTeleW bev.fe sv inc g) k (Nat.le_of_succ_le hk)).snoc
            ((sv x).domW.subst (Ren.toSubst incI)))
        have hEq_k' : bev.fe.pubEnv[bev.fe.paramsUp p ++ restoreMapCtx P b syn bev (teleTake (supportTele bev.fe sv inc g) k (Nat.le_of_succ_le hk))] ⊢
            restoreMap P b syn bev ((sv x).dom.subst (Ren.toSubst incI)) ≡
            (sv x).domW.subst (Ren.toSubst incI) : .sort (sv x).uW := by
          have hrestSubst : restoreMap P b syn bev ((sv x).dom.subst (Ren.toSubst incI)) =
              (restoreMap P b syn bev (sv x).dom).subst (Ren.toSubst incI) := by
            rw [restoreMap, ← axMap_subst]; rfl
          rw [hrestSubst]
          exact ctxEquiv_toLeft hCtxK hEq_k
        exact .snoc hCtxK (.single ⟨(sv x).uW, hEq_k'⟩)
    have ⟨hΓpFull, hΓeFull, hCtxFull⟩ := hStep L.length le_rfl
    rw [teleTake_full] at hΓpFull hΓeFull
    rw [teleTake_full, teleTake_full] at hCtxFull
    exact ⟨hΓpFull, hΓeFull, hCtxFull, support_restore_dom_step P b syn bev hlay s c hq g hΓpFull hΓeFull hCtxFull⟩

end SupportRestore

/-! ### Section 3: `reads_unrename`, `SupportConvT`, and `WrittenCtorTeleT` -/

section WrittenCtorTele

private theorem ren_lift_inj {m n : Nat} {ρ : Ren m n} (hinj : Function.Injective ρ) :
    Function.Injective (Ren.lift ρ) := by
  intro a b hab
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => rfl
    | cast b =>
      simp only [Ren.lift_last, Ren.lift_castSucc] at hab
      exact absurd hab.symm (Fin.ne_of_lt (Fin.castSucc_lt_last _))
  | cast a =>
    cases b using Fin.lastCases with
    | last =>
      simp only [Ren.lift_last, Ren.lift_castSucc] at hab
      exact absurd hab (Fin.ne_of_lt (Fin.castSucc_lt_last _))
    | cast b =>
      simp only [Ren.lift_castSucc] at hab
      exact congrArg Fin.castSucc (hinj (Fin.castSucc_injective _ hab))

private theorem expr_rename_inj {ζ : Sigs} {ℓ m n : Nat} {ρ : Ren m n} (hinj : Function.Injective ρ) :
    ∀ {e₁ e₂ : Expr ζ ℓ m}, e₁.rename ρ = e₂.rename ρ → e₁ = e₂ := by
  intro e₁; induction e₁ generalizing n with
  | var u =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.var, Expr.rename.var] at h
    exact congrArg Expr.var (hinj (Expr.var.inj h))
  | sort _ =>
    intro e₂ h; cases e₂ <;> (dsimp only [Expr.rename] at h; cases h); rfl
  | const _ _ =>
    intro e₂ h; cases e₂ <;> (dsimp only [Expr.rename] at h; cases h); rfl
  | app _ _ ih1 ih2 =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.app, Expr.rename.app] at h
    injection h with _ h1 h2; exact congrArg₂ Expr.app (ih1 hinj h1) (ih2 hinj h2)
  | lam _ _ ih1 ih2 =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.lam, Expr.rename.lam] at h
    injection h with _ h1 h2; exact congrArg₂ Expr.lam (ih1 hinj h1) (ih2 (ren_lift_inj hinj) h2)
  | forallE _ _ ih1 ih2 =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.forallE, Expr.rename.forallE] at h
    injection h with _ h1 h2; exact congrArg₂ Expr.forallE (ih1 hinj h1) (ih2 (ren_lift_inj hinj) h2)
  | letE _ _ _ ih1 ih2 ih3 =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.letE, Expr.rename.letE] at h
    injection h with _ h1 h2 h3
    rw [ih1 hinj h1, ih2 hinj h2, ih3 (ren_lift_inj hinj) h3]
  | ind _ _ _ _ _ ihp ihi =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.ind, Expr.rename.ind, Expr.ind.injEq] at h
    obtain ⟨rfl, hη, hs, hls, hps, his⟩ := h
    cases hη; cases hs; cases hls
    congr 1
    · exact funext fun p => ihp p hinj (congrFun (eq_of_heq hps) p)
    · exact funext fun i => ihi i hinj (congrFun (eq_of_heq his) i)
  | ctor _ _ _ _ _ _ _ ihp ihf ihr =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.ctor, Expr.rename.ctor, Expr.ctor.injEq] at h
    obtain ⟨rfl, hη, hs, hc, hls, hps, hfs, hrs⟩ := h
    cases hη; cases hs; cases hc; cases hls
    congr 1
    · exact funext fun p => ihp p hinj (congrFun (eq_of_heq hps) p)
    · exact funext fun f => ihf f hinj (congrFun (eq_of_heq hfs) f)
    · exact funext fun r => ihr r hinj (congrFun (eq_of_heq hrs) r)
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihM =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.recr, Expr.rename.recr, Expr.recr.injEq] at h
    obtain ⟨rfl, hη, hs, hls, hv, hps, hms, hmins, his, hmaj⟩ := h
    cases hη; cases hs; cases hls; cases hv
    congr 1
    · exact funext fun p => ihp p hinj (congrFun (eq_of_heq hps) p)
    · exact funext fun t => ihm t hinj (congrFun (eq_of_heq hms) t)
    · exact funext fun t => funext fun c => ihmin t c hinj (congrFun (congrFun (eq_of_heq hmins) t) c)
    · exact funext fun i => ihi i hinj (congrFun (eq_of_heq his) i)
    · exact ihM hinj hmaj
  | quot _ _ _ _ iha ihr =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.quot, Expr.rename.quot, Expr.quot.injEq] at h
    obtain ⟨rfl, rfl, ha, hr⟩ := h
    exact congrArg₂ (Expr.quot _ _) (iha hinj ha) (ihr hinj hr)
  | quotMk _ _ _ _ _ iha ihr ihx =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.quotMk, Expr.rename.quotMk, Expr.quotMk.injEq] at h
    obtain ⟨rfl, rfl, ha, hr, hx⟩ := h
    rw [iha hinj ha, ihr hinj hr, ihx hinj hx]
  | quotLift _ _ _ _ _ _ _ _ _ iha ihr ihb ihf ihh ihq =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.quotLift, Expr.rename.quotLift, Expr.quotLift.injEq] at h
    obtain ⟨rfl, rfl, rfl, ha, hr, hb, hf, hh, hq⟩ := h
    rw [iha hinj ha, ihr hinj hr, ihb hinj hb, ihf hinj hf, ihh hinj hh, ihq hinj hq]
  | quotInd _ _ _ _ _ _ _ iha ihr ihb ihh ihq =>
    intro e₂ h; cases e₂ <;> try (dsimp only [Expr.rename] at h; cases h)
    rw [Expr.rename.quotInd, Expr.rename.quotInd, Expr.quotInd.injEq] at h
    obtain ⟨rfl, rfl, ha, hr, hb, hh, hq⟩ := h
    rw [iha hinj ha, ihr hinj hr, ihb hinj hb, ihh hinj hh, ihq hinj hq]

private theorem expr_rename_eq_wkClosed {ζ : Sigs} {ℓ m n : Nat} {ρ : Ren m n} (hinj : Function.Injective ρ)
    {e : Expr ζ ℓ m} {t : Expr ζ ℓ 0} (h : e.rename ρ = t.wkClosed) : e = t.wkClosed := by
  apply expr_rename_inj hinj
  rw [h, Expr.wkClosed_eq_rename, Expr.wkClosed_eq_rename, Expr.rename_rename]
  congr 1; funext v; exact v.elim0

/-- Reflecting `Reads` backwards along an injective renaming `incl` for any typed `e₁`! -/
private theorem reads_unrename {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps : List Name} {hnd : ps.Nodup} (hE : EnvWF E) :
    ∀ {t : Term} {d n₁ m₁ n₂ m₂ : Nat} {incl : Ren n₁ n₂}
      {Ξ₁ : LocalContext ζ ps.length n₁ m₁} {Ξ₂ : LocalContext ζ ps.length n₂ m₂}
      {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)}
      {e₁ : Expr ζ ps.length n₁} {T₁ : Expr ζ ps.length m₁},
      Function.Injective incl →
      d ≤ n₁ →
      (E[Ξ₁.toCtx] ⊢ ok) →
      (E[Ξ₁.toCtx] ⊢ e₁.subst Ξ₁.letSubst : T₁) →
      t.toOpen.ClosedAt d →
      (∀ i < d, ∀ (h1 : i < n₁) (h2 : i < n₂), incl ⟨n₁ - 1 - i, by omega⟩ = ⟨n₂ - 1 - i, by omega⟩) →
      (∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ → incl v₁ = v₂) →
      (∀ x v₁ v₂, φ₂ x = some v₂ → incl v₁ = v₂ → φ₁ x = some v₁) →
      Reads E .all ρ ps hnd Ξ₂ φ₂ t (e₁.rename incl) →
      Reads E .all ρ ps hnd Ξ₁ φ₁ t e₁ := by
  have hbd_lift : ∀ {d n₁ n₂ : Nat} {incl : Ren n₁ n₂},
      (∀ i < d, ∀ (h1 : i < n₁) (h2 : i < n₂), incl ⟨n₁ - 1 - i, by omega⟩ = ⟨n₂ - 1 - i, by omega⟩) →
      ∀ i < d + 1, ∀ (h1 : i < n₁ + 1) (h2 : i < n₂ + 1),
        Ren.lift incl ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
    intro d n₁ n₂ incl hbd i hi h1 h2
    cases i with
    | zero =>
      have ha : (⟨n₁ + 1 - 1 - 0, by omega⟩ : Var (n₁ + 1)) = Fin.last n₁ := Fin.ext (by simp)
      have hb : (⟨n₂ + 1 - 1 - 0, by omega⟩ : Var (n₂ + 1)) = Fin.last n₂ := Fin.ext (by simp)
      rw [ha, hb, Ren.lift_last]
    | succ i =>
      have ha : (⟨n₁ + 1 - 1 - (i + 1), by omega⟩ : Var (n₁ + 1)) = (⟨n₁ - 1 - i, by omega⟩ : Var n₁).castSucc :=
        Fin.ext (by simp; omega)
      have hb : (⟨n₂ + 1 - 1 - (i + 1), by omega⟩ : Var (n₂ + 1)) = (⟨n₂ - 1 - i, by omega⟩ : Var n₂).castSucc :=
        Fin.ext (by simp; omega)
      rw [ha, hb, Ren.lift_castSucc, hbd i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)]
  have hφ_lift1 : ∀ {n₁ n₂ : Nat} {incl : Ren n₁ n₂} {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)},
      (∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ → incl v₁ = v₂) →
      ∀ x v₁ v₂, liftFree φ₁ x = some v₁ → liftFree φ₂ x = some v₂ → Ren.lift incl v₁ = v₂ := by
    intro n₁ n₂ incl φ₁ φ₂ hφ x v₁ v₂ h1 h2
    simp only [liftFree, Option.map_eq_some_iff] at h1 h2
    obtain ⟨w₁, hw₁, rfl⟩ := h1; obtain ⟨w₂, hw₂, rfl⟩ := h2
    rw [Ren.lift_castSucc, hφ x w₁ w₂ hw₁ hw₂]
  have hφ_lift2 : ∀ {n₁ n₂ : Nat} {incl : Ren n₁ n₂} {φ₁ : Nat → Option (Var n₁)} {φ₂ : Nat → Option (Var n₂)},
      (∀ x v₁ v₂, φ₂ x = some v₂ → incl v₁ = v₂ → φ₁ x = some v₁) →
      ∀ x v₁ v₂, liftFree φ₂ x = some v₂ → Ren.lift incl v₁ = v₂ → liftFree φ₁ x = some v₁ := by
    intro n₁ n₂ incl φ₁ φ₂ hφ x v₁ v₂ h2 heq
    simp only [liftFree, Option.map_eq_some_iff] at h2 ⊢
    obtain ⟨w₂, hw₂, rfl⟩ := h2
    cases v₁ using Fin.lastCases with
    | last =>
      simp only [Ren.lift_last] at heq
      exact absurd heq.symm (Fin.ne_of_lt (Fin.castSucc_lt_last w₂))
    | cast w₁ =>
      simp only [Ren.lift_castSucc] at heq
      exact ⟨w₁, hφ x w₁ w₂ hw₂ (Fin.castSucc_injective _ heq), rfl⟩
  intro t
  induction t with
  | bound i =>
    intro d n₁ m₁ n₂ m₂ incl Ξ₁ Ξ₂ φ₁ φ₂ e₁ T₁ hinj hd _ _ hcl hbd _ _ hr
    generalize hEq : e₁.rename incl = e₂ at hr
    cases hr with | bound hi2 =>
    cases e₁ with
    | var v₁ =>
      have hi1 : i < n₁ := Nat.lt_of_lt_of_le hcl hd
      have hv : incl v₁ = ⟨n₂ - 1 - i, by omega⟩ := Expr.var.inj hEq
      have hvEq : v₁ = ⟨n₁ - 1 - i, by omega⟩ := hinj (hv.trans (hbd i hcl hi1 hi2).symm)
      subst hvEq; exact .bound hi1
    | _ => dsimp only [Expr.rename] at hEq; cases hEq
  | free x =>
    intro d n₁ m₁ n₂ m₂ incl Ξ₁ Ξ₂ φ₁ φ₂ e₁ T₁ _ _ _ _ _ _ _ hφ2 hr
    generalize hEq : e₁.rename incl = e₂ at hr
    cases hr with | @free _ _ _ _ _ v₂ h2 =>
    cases e₁ with
    | var v₁ => exact .free (hφ2 x v₁ v₂ h2 (Expr.var.inj hEq))
    | _ => dsimp only [Expr.rename] at hEq; cases hEq
  | sort l =>
    intro _ _ _ _ _ _ _ _ _ _ e₁ _ _ _ _ _ _ _ _ _ hr
    generalize hEq : e₁.rename _ = e₂ at hr
    cases hr with | sort hu =>
    cases e₁ with
    | sort u => cases hEq; exact .sort hu
    | _ => dsimp only [Expr.rename] at hEq; cases hEq
  | const c us =>
    intro _ _ _ _ _ _ _ _ _ _ e₁ _ hinj _ _ _ _ _ _ _ hr
    generalize hEq : e₁.rename _ = e₂ at hr
    cases hr with | @const _ _ _ _ _ _ ls t₀ hls hhd =>
    have he₁ : e₁ = t₀.wkClosed := expr_rename_eq_wkClosed hinj hEq
    subst he₁; exact .const hls hhd
  | natLit k =>
    intro _ _ _ _ _ _ _ _ _ _ e₁ _ hinj _ _ _ _ _ _ _ hr
    generalize hEq : e₁.rename _ = e₂ at hr
    cases hr with | @natLit _ _ _ _ _ t₀ hl =>
    have he₁ : e₁ = t₀.wkClosed := expr_rename_eq_wkClosed hinj hEq
    subst he₁; exact .natLit hl
  | strLit s =>
    intro _ _ _ _ _ _ _ _ _ _ e₁ _ hinj _ _ _ _ _ _ _ hr
    generalize hEq : e₁.rename _ = e₂ at hr
    cases hr with | @strLit _ _ _ _ _ t₀ hl =>
    have he₁ : e₁ = t₀.wkClosed := expr_rename_eq_wkClosed hinj hEq
    subst he₁; exact .strLit hl
  | app f a ihf iha =>
    intro d n₁ m₁ n₂ m₂ incl Ξ₁ Ξ₂ φ₁ φ₂ e₁ T₁ hinj hd hΓ hty hcl hbd hφ1 hφ2 hr
    generalize hEq : e₁.rename incl = e₂ at hr
    cases hr with | app hrf hra =>
    cases e₁ with
    | app f₁ a₁ =>
      rw [Expr.rename.app, Expr.app.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨_, _, hfTy, haTy, _⟩ := hty.app_inv
      exact .app (ihf hinj hd hΓ hfTy hcl.1 hbd hφ1 hφ2 hrf)
        (iha hinj hd hΓ haTy hcl.2 hbd hφ1 hφ2 hra)
    | _ => dsimp only [Expr.rename] at hEq; cases hEq
  | lam ty b iht ihb =>
    intro d n₁ m₁ n₂ m₂ incl Ξ₁ Ξ₂ φ₁ φ₂ e₁ T₁ hinj hd hΓ hty hcl hbd hφ1 hφ2 hr
    generalize hEq : e₁.rename incl = e₂ at hr
    cases hr with | lam hrt hrb =>
    cases e₁ with
    | lam ty₁ b₁ =>
      rw [Expr.rename.lam, Expr.lam.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨B₀, hbTy, hEq'⟩ := Defeq.lam_inv hty hΓ
      have ⟨_, hPiTy⟩ := hEq'.right
      have ⟨⟨uD, htSort⟩, _⟩ := Defeq.forallE_inv hPiTy
      have hΓ' : E[(Ξ₁.snocVar ty₁).toCtx] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      exact .lam (iht hinj hd hΓ htSort hcl.1 hbd hφ1 hφ2 hrt)
        (ihb (ren_lift_inj hinj) (Nat.succ_le_succ hd) hΓ' hbTy hcl.2 (hbd_lift hbd)
          (hφ_lift1 hφ1) (hφ_lift2 hφ2) hrb)
    | _ => dsimp only [Expr.rename] at hEq; cases hEq
  | pi ty b iht ihb =>
    intro d n₁ m₁ n₂ m₂ incl Ξ₁ Ξ₂ φ₁ φ₂ e₁ T₁ hinj hd hΓ hty hcl hbd hφ1 hφ2 hr
    generalize hEq : e₁.rename incl = e₂ at hr
    cases hr with | pi hrt hrb =>
    cases e₁ with
    | forallE ty₁ b₁ =>
      rw [Expr.rename.forallE, Expr.forallE.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have ⟨⟨uD, htSort⟩, ⟨uB, hbSort⟩⟩ := Defeq.forallE_inv hty
      have hΓ' : E[(Ξ₁.snocVar ty₁).toCtx] ⊢ ok := hΓ.snoc ⟨uD, htSort⟩
      exact .pi (iht hinj hd hΓ htSort hcl.1 hbd hφ1 hφ2 hrt)
        (ihb (ren_lift_inj hinj) (Nat.succ_le_succ hd) hΓ' hbSort hcl.2 (hbd_lift hbd)
          (hφ_lift1 hφ1) (hφ_lift2 hφ2) hrb)
    | _ => dsimp only [Expr.rename] at hEq; cases hEq
  | letE ty v b iht ihv ihb =>
    intro d n₁ m₁ n₂ m₂ incl Ξ₁ Ξ₂ φ₁ φ₂ e₁ T₁ hinj hd hΓ hty hcl hbd hφ1 hφ2 hr
    generalize hEq : e₁.rename incl = e₂ at hr
    cases hr with | letE hrt hrv hrb =>
    cases e₁ with
    | letE ty₁ v₁ b₁ =>
      rw [Expr.rename.letE, Expr.letE.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      obtain ⟨r, ⟨uT, htSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hty hΓ
      have hbSub : E[(Ξ₁.snocLet ty₁ v₁).toCtx] ⊢ b₁.subst (Ξ₁.snocLet ty₁ v₁).letSubst : r := by
        simpa [LocalContext.toCtx, LocalContext.letSubst, subst_lift_inst] using hbInst
      exact .letE (iht hinj hd hΓ htSort hcl.1 hbd hφ1 hφ2 hrt)
        (ihv hinj hd hΓ hvTy hcl.2.1 hbd hφ1 hφ2 hrv)
        (ihb (ren_lift_inj hinj) (Nat.succ_le_succ hd) hΓ hbSub hcl.2.2 (hbd_lift hbd)
          (hφ_lift1 hφ1) (hφ_lift2 hφ2) hrb)
    | _ => dsimp only [Expr.rename] at hEq; cases hEq
  | proj owner idx s ihs =>
    intro d n₁ m₁ n₂ m₂ incl Ξ₁ Ξ₂ φ₁ φ₂ e₁ T₁ hinj hd hΓ hty hcl hbd hφ1 hφ2 hr
    generalize hEq : e₁.rename incl = e₂ at hr
    cases hr with
    | @proj ι η _ _ _ _ _ _ _ s₂ sSort c hi ls v ps₂ fieldIdx d_dec hco hdec huniq hlt hfi hrs _ hok hgp =>
      cases e₁ with
      | recr η' s' ls' v' ps₁ ms₁ mins₁ is₁ s₁ =>
        rw [Expr.rename.recr] at hEq
        simp only [canonicalProjTerm, derivedProjTerm, Expr.recr.injEq] at hEq
        obtain ⟨rfl, hη, hs, hls, hv, hps, hms, hmins, his, hs1⟩ := hEq
        cases hη; cases hs; cases hls; cases hv
        have hpsEq : (fun p => (ps₁ p).rename incl) = ps₂ := eq_of_heq hps
        have hcpEq : Expr.recr η' (.inl sSort) ls' v ps₁ ms₁ mins₁ is₁ s₁ =
            canonicalProjTerm E η' (Head.here.map pre.sigs) sSort c hi ls' v ps₁ fieldIdx s₁ := by
          apply expr_rename_inj hinj
          rw [canonicalProjTerm_rename, hpsEq, hs1, Expr.rename.recr]
          simp only [canonicalProjTerm, derivedProjTerm]
          congr 1
          · exact eq_of_heq hms
          · exact eq_of_heq hmins
          · funext i; exact hi.elim i
        rw [hcpEq] at hty ⊢
        rw [canonicalProjTerm_subst] at hty
        obtain ⟨_, hs₁Ty⟩ := canonicalProjTerm_typing_inv hE hty
        have hrs₁ := ihs hinj hd hΓ hs₁Ty hcl hbd hφ1 hφ2 (hs1 ▸ hrs)
        exact .proj hco hdec huniq hlt hfi hrs₁ hs₁Ty hok hgp
      | _ => dsimp only [Expr.rename, canonicalProjTerm, derivedProjTerm] at hEq; cases hEq

end WrittenCtorTele

/-! ### Section 4: Collapse on `supportTele`, `supportCollapseSubst_wf`, and `supportCollapse_rename_eq_collapse` -/

section SupportCollapse

/-- Ordinary support indices of `g` before position `m` in `L = supportFinsT (syn.pubFields s c) g.val`. -/
def supportOrdBefore (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) : List (Fin (supportFinsT (syn.pubFields s c) g.val).length) :=
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let L := supportFinsT (syn.pubFields s c) g.val
  (List.finRange L.length).filter fun i =>
    i.val < m && !(ev.isRec (supportField bev.fe g (L.get i)))

theorem supportOrdBefore_zero (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    supportOrdBefore P b syn bev s c g 0 = [] := by
  simp [supportOrdBefore]

theorem supportOrdBefore_succ (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (i : Fin (supportFinsT (syn.pubFields s c) g.val).length) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let L := supportFinsT (syn.pubFields s c) g.val
    (supportOrdBefore P b syn bev s c g (i.val + 1)).length =
      (supportOrdBefore P b syn bev s c g i.val).length +
        if ev.isRec (supportField bev.fe g (L.get i)) then 0 else 1 := by
  intro ev L
  unfold supportOrdBefore
  have haux : ∀ {α : Type} (l : List α) (p q : α → Bool) (a : α),
      l.Nodup → a ∈ l → (∀ x, x ≠ a → p x = q x) → q a = false →
      (l.filter p).length = (l.filter q).length + if p a then 1 else 0 := by
    intro α l p q a hnd hmem hneq hqa
    induction l with
    | nil => cases hmem
    | cons x xs ih =>
      obtain ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hfilt : xs.filter p = xs.filter q :=
          List.filter_congr fun y hy => hneq y (fun h => hxnot (h ▸ hy))
        simp only [List.filter_cons, hfilt, hqa]
        cases p a <;> simp
      · have hne : x ≠ a := fun h => hxnot (h ▸ hmem')
        have hpq : p x = q x := hneq x hne
        simp only [List.filter_cons, hpq]
        have := ih hnd' hmem'
        cases q x <;> simp <;> omega
  have h1 := haux (List.finRange L.length)
    (fun x => x.val < i.val + 1 && !(ev.isRec (supportField bev.fe g (L.get x))))
    (fun x => x.val < i.val && !(ev.isRec (supportField bev.fe g (L.get x))))
    i (List.nodup_finRange _) (List.mem_finRange i)
    (fun x hx => by
      have hne : x.val ≠ i.val := fun h => hx (Fin.ext h)
      have hiff : x.val < i.val + 1 ↔ x.val < i.val := by omega
      simp [hiff])
    (by simp)
  rw [h1]
  have hlt : i.val < i.val + 1 := Nat.lt_succ_self _
  cases hrec : ev.isRec (supportField bev.fe g (L.get i)) <;> simp [hlt, ev, L]

/-- Notice `ev.isRec g_i` matches `st_i.exit` because of `st_i.exit_ren`. -/
theorem support_isRec_iff_exit_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    match (bev.supported s c hq g).exit with
    | .ordinary _ _ => ev.isRec g = false
    | .recursive _ _ _ _ _ _ => ev.isRec g = true := by
  intro ev
  have hren := (bev.supported s c hq g).exit_ren
  cases h1 : (bev.supported s c hq g).exit with
  | ordinary _ _ =>
    rw [h1] at hren
    cases h2 : ev.exit g with
    | ordinary _ _ => simp [CtorEv.isRec, h2]
    | recursive _ _ _ _ _ _ => rw [h2] at hren; exact False.elim hren
  | recursive _ _ _ _ _ _ =>
    rw [h1] at hren
    cases h2 : ev.exit g with
    | ordinary _ _ => rw [h2] at hren; exact False.elim hren
    | recursive _ _ _ _ _ _ => simp [CtorEv.isRec, h2]

/-- Collapse substitution from `fe.paramsUp (p + r) ++ teleTake (supportTele g) m` into `supportOrdCtx g m`. -/
def supportCollapseSubst (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    (m : Nat) → (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length) →
    Subst P.ζ syn.universes.length (bev.fe.np + m)
      (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length)
  | 0, _ => fun v => .var ⟨v.val, by have := v.isLt; simp [supportOrdBefore_zero] at *⟩
  | m + 1, hm =>
    let L := supportFinsT (syn.pubFields s c) g.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g (L.get i)
    let st := bev.supported s c hq gi
    let incI := bev.inc s c hq g i
    let prev := supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm)
    match hExit : st.exit with
    | .ordinary _ _ =>
      have hord : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec gi = false := by
        have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
      have hlen : (supportOrdBefore P b syn bev s c g (m + 1)).length =
          (supportOrdBefore P b syn bev s c g m).length + 1 := by
        have hs := supportOrdBefore_succ P b syn bev s c g i
        dsimp only at hs; rw [hord] at hs; simpa [i] using hs
      fun v =>
        if hv : v.val < bev.fe.np + m then
          (prev ⟨v.val, hv⟩).rename (Fin.castLE (by rw [hlen]; omega))
        else
          .var ⟨bev.fe.np + (supportOrdBefore P b syn bev s c g m).length, by rw [hlen]; omega⟩
    | .recursive arity Δ _ _ _ _ =>
      have hrec : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec gi = true := by
        have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
      have hlen : (supportOrdBefore P b syn bev s c g (m + 1)).length =
          (supportOrdBefore P b syn bev s c g m).length := by
        have hs := supportOrdBefore_succ P b syn bev s c g i
        dsimp only at hs; rw [hrec] at hs; simpa [i] using hs
      let Δ' := Ctx.substN prev arity (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) (Ctx.substN (Ren.toSubst incI) arity Δ))
      fun v =>
        if hv : v.val < bev.fe.np + m then
          (prev ⟨v.val, hv⟩).rename (Fin.cast (by rw [hlen]))
        else
          (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) bev.fe.level)).rename (Fin.cast (by rw [hlen]))

/-- Collapsed context over the first `m` entries of `supportTele` of `g`, keeping only ordinary members. -/
def supportOrdCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    (m : Nat) → (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length) →
    Ctx P.ζ syn.universes.length 0 (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length)
  | 0, _ =>
    bev.fe.params.castEnd (by simp [supportOrdBefore_zero])
  | m + 1, hm =>
    let L := supportFinsT (syn.pubFields s c) g.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g (L.get i)
    let st := bev.supported s c hq gi
    let incI := bev.inc s c hq g i
    let prev := supportOrdCtx P b syn bev s c hq g m (Nat.le_of_succ_le hm)
    match hExit : st.exit with
    | .ordinary O _ =>
      have hord : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec gi = false := by
        have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
      have hlen : (supportOrdBefore P b syn bev s c g (m + 1)).length =
          (supportOrdBefore P b syn bev s c g m).length + 1 := by
        have hs := supportOrdBefore_succ P b syn bev s c g i
        dsimp only at hs; rw [hord] at hs; simpa [i] using hs
      let σm := supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm)
      let O' := (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (O.subst (Ren.toSubst incI))).subst σm
      (prev.snoc O').castEnd (by rw [hlen]; omega)
    | .recursive _ _ _ _ _ _ =>
      have hrec : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec gi = true := by
        have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
      have hlen : (supportOrdBefore P b syn bev s c g (m + 1)).length =
          (supportOrdBefore P b syn bev s c g m).length := by
        have hs := supportOrdBefore_succ P b syn bev s c g i
        dsimp only at hs; rw [hrec] at hs; simpa [i] using hs
      prev.castEnd (by rw [hlen])

private theorem supportOrdCtx_succ_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) g.val).length)
    (hrec : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec
      (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩)) = true) :
    supportOrdCtx P b syn bev s c hq g (m + 1) hm =
      (supportOrdCtx P b syn bev s c hq g m (Nat.le_of_succ_le hm)).castEnd (by
        have hs := supportOrdBefore_succ P b syn bev s c g ⟨m, hm⟩
        dsimp only at hs; rw [hrec] at hs; exact congrArg (bev.fe.np + ·) hs.symm) := by
  conv_lhs => unfold supportOrdCtx
  dsimp only
  split
  · rename_i O hconv hEx
    have h := support_isRec_iff_exit_rec P b syn bev s c hq (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩))
    rw [hEx] at h; dsimp only at h; rw [hrec] at h; cases h
  · rfl

private theorem supportOrdCtx_succ_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) g.val).length)
    (hord : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec
      (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩)) = false)
    {O hconv}
    (hEx : (bev.supported s c hq (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩))).exit =
      .ordinary O hconv) :
    supportOrdCtx P b syn bev s c hq g (m + 1) hm =
      ((supportOrdCtx P b syn bev s c hq g m (Nat.le_of_succ_le hm)).snoc
        ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
          (O.subst (Ren.toSubst (bev.inc s c hq g ⟨m, hm⟩)))).subst
          (supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm)))).castEnd (by
        have hs := supportOrdBefore_succ P b syn bev s c g ⟨m, hm⟩
        dsimp only at hs; rw [hord] at hs; exact congrArg (bev.fe.np + ·) hs.symm) := by
  conv_lhs => unfold supportOrdCtx
  dsimp only
  split
  · rename_i O' hconv' hEx'
    rw [hEx] at hEx'; cases hEx'; rfl
  · rename_i _ _ _ _ _ _ hEx'
    rw [hEx] at hEx'; cases hEx'

/-- Helper: `inc g i` is a well-typed renaming substitution from `fe.paramsUp (p + r) ++ supportTele g_i`
into `fe.paramsUp (p + r) ++ teleTake (supportTele g) i`. -/
theorem support_inc_substWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (i : Fin (supportFinsT (syn.pubFields s c) g.val).length) :
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let gi := supportField bev.fe g (L.get i)
    let sv := bev.support s c hq
    let inc := bev.inc s c hq
    bev.fe.expEnv[bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) i.val i.isLt.le] ⊢
      Ren.toSubst (inc g i) ⊣ bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc gi := by
  intro p r L gi sv inc
  have hΓfull := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
  have hΓ : bev.fe.expEnv[bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) i.val i.isLt.le] ⊢ ok := by
    have htele := (teleWF_append_inv0 (ctxWF_to_teleWF hΓfull)).2
    exact (teleWF_teleTake htele i.val i.isLt.le).appendCtxWF (paramsUp_exp_wf bev.fe)
  exact support_inc_ren_substWF (fun y => supportFinsT (syn.pubFields s c) y.val) inc
    (fun y _ _ h => supportFinsT_strictMono (syn.pubFields s c) y.val _ _ h)
    (bev.inc_eq s c hq) (bev.fe.paramsUp (p + r)) (fun y => (sv y).dom) g i.val i.isLt hΓ

private theorem supportCollapseSubst_wf_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) g.val).length)
    (hΓm : P.E[supportOrdCtx P b syn bev s c hq g m (Nat.le_of_lt hm)] ⊢ ok)
    (hσm : P.E[supportOrdCtx P b syn bev s c hq g m (Nat.le_of_lt hm)] ⊢
      supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_lt hm) ⊣
        axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
          (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) m (Nat.le_of_lt hm)))
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c)
        (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩)).val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c)
        (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩)).val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) → Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + (supportFinsT (syn.pubFields s c)
        (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩)).val).length + arity)}
    (hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq)
          (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩))) Δ)
    (hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq)
          (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩))] ⊢
      (bev.support s c hq (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩))).dom ≡
      Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u
        (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩))))
    (hExit : (bev.supported s c hq
      (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩))).exit =
      .recursive arity Δ t κ hΔ hconv) :
    let p := b.types.length
    let r := syn.registry.length
    let sv := bev.support s c hq
    let inc := bev.inc s c hq
    let L := supportFinsT (syn.pubFields s c) g.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g (L.get i)
    let incI := inc g i
    let prev := supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_lt hm)
    let Γm := supportOrdCtx P b syn bev s c hq g m (Nat.le_of_lt hm)
    let Γ_exp := bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m (Nat.le_of_lt hm)
    have hrec : (bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))).isRec gi = true := by
      have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
    have hlen : (supportOrdBefore P b syn bev s c g (m + 1)).length =
        (supportOrdBefore P b syn bev s c g m).length := by
      have hs := supportOrdBefore_succ P b syn bev s c g i
      dsimp only at hs; rw [hrec] at hs; simpa [i] using hs
    have hEqLen : bev.fe.np + (supportOrdBefore P b syn bev s c g m).length =
        bev.fe.np + (supportOrdBefore P b syn bev s c g (m + 1)).length := by rw [hlen]
    (P.E[Γm.castEnd hEqLen] ⊢ ok) ∧
    (P.E[Γm.castEnd hEqLen] ⊢
      (fun v : Var (bev.fe.np + (m + 1)) =>
        if hv : v.val < bev.fe.np + m then
          (prev ⟨v.val, hv⟩).rename (Fin.cast hEqLen)
        else
          ((Ctx.substN prev arity (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
            (Ctx.substN (Ren.toSubst incI) arity Δ))).lam
            (Metalean.Checker.Value.PUnit.unit (punitHead P) bev.fe.level)).rename (Fin.cast hEqLen)) ⊣
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Γ_exp).snoc
        (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((sv gi).dom.subst (Ren.toSubst incI)))) := by
  intro p r sv inc L i gi incI prev Γm Γ_exp hrec hlen hEqLen
  refine ⟨ctxWF_castEnd hEqLen hΓm, ?_⟩
  have hIncSub := support_inc_substWF P b syn bev hlay s c hq g i
  have hC2 : ∀ {e₁ e₂ ty}, bev.fe.expEnv[Γ_exp] ⊢ e₁ ≡ e₂ : ty →
      P.E[Γm] ⊢ (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e₁).subst prev ≡
        (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e₂).subst prev :
        (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ty).subst prev := fun h =>
    (axInst_sound (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele h)).substitution hσm
  let Δ_inc := Ctx.substN (Ren.toSubst incI) arity Δ
  let κ_inc : Fin (bev.fe.nidx t) → Expr (famAxSigs P.ζ syn.universes.length (p + r)) syn.universes.length (bev.fe.np + m + arity) :=
    fun w => (κ w).subst ((Ren.toSubst incI).liftN arity)
  let Δ' := Ctx.substN prev arity (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ_inc)
  have hΔ_inc : TeleWF bev.fe.expEnv (fun _ => True) Γ_exp Δ_inc :=
    teleWFR_substN hIncSub hΔ
  have hΔ_src : TeleWF P.E (fun _ => True)
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Γ_exp)
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ_inc) :=
    axInst_teleWF (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele_teleWF hΔ_inc)
  have hΔ_tele : TeleWF P.E (fun _ => True) Γm Δ' :=
    teleWFR_substN hσm hΔ_src
  have hUnitLam : P.E[Γm] ⊢ Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) bev.fe.level) :
      Δ'.pi (Metalean.Checker.Value.PUnit.type (punitHead P) bev.fe.level) :=
    ctx_lam_typed_R hΔ_tele (Metalean.Checker.Value.PUnit.type_typed (punitHead_block P) bev.fe.level)
      (Metalean.Checker.Value.PUnit.unit_typed (punitHead_block P) bev.fe.level)
  have hincParam : ∀ q : Fin bev.fe.np, (incI (q.castLE (Nat.le_add_right _ _))).val = q.val := by
    intro q
    have hq' := bev.inc_eq s c hq g i (q.castLE (Nat.le_add_right _ _))
    by_cases hlt : (incI (q.castLE (Nat.le_add_right _ _))).val < bev.fe.np
    · have hlt' : (bev.inc s c hq g i (q.castLE (Nat.le_add_right _ _))).val < bev.fe.np := hlt
      simp only [supportThin, hlt', q.isLt, ↓reduceDIte, Fin.val_castLE] at hq'; exact hq'
    · have hlt' : ¬ ((bev.inc s c hq g i (q.castLE (Nat.le_add_right _ _))).val < bev.fe.np) := hlt
      simp only [supportThin, hlt', q.isLt, ↓reduceDIte, Fin.val_castLE] at hq'; omega
  have hconv_inc : bev.fe.expEnv[Γ_exp] ⊢
      (sv gi).dom.subst (Ren.toSubst incI) ≡
      Δ_inc.pi ((famAxConst P.ζ syn.universes.length (p + r) t).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ_inc)) :
      .sort ((bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))).u gi) := by
    have hsub := hconv.substitution hIncSub
    rw [Ctx.pi_subst, Expr.subst_apps] at hsub
    have hhd : (famAxConst P.ζ syn.universes.length (p + r) t).subst ((Ren.toSubst incI).liftN arity) =
        famAxConst P.ζ syn.universes.length (p + r) t := rfl
    have hargs : (fun w => (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ w).subst
          ((Ren.toSubst incI).liftN arity)) =
        Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ_inc := by
      funext w; cases w using Fin.addCases with
      | left q =>
        simp only [Fin.append_left, paramVars]
        rw [Expr.subst_var]
        have hqCast : (Fin.castLE (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) q :
              Var (bev.fe.np + (supportFinsT (syn.pubFields s c) gi.val).length + arity)) =
            (q.castLE (Nat.le_add_right _ _)).castAdd arity := Fin.ext rfl
        rw [hqCast, subst_liftN_castAdd_rename]
        simp only [Ren.toSubst, Expr.rename.var]
        exact congrArg Expr.var (Fin.ext (by simp [hincParam q]))
      | right k => simp only [Fin.append_right, κ_inc]
    rw [hhd, hargs] at hsub; exact hsub
  have hΓexp_wf : bev.fe.teleEnv[Γ_exp] ⊢ ok := by
    have hΓfull := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
    have htele := (teleWF_append_inv0 (ctxWF_to_teleWF hΓfull)).2
    exact bev.fe.exp_to_tele_ctxWF ((teleWF_teleTake htele m (Nat.le_of_lt hm)).appendCtxWF (paramsUp_exp_wf bev.fe))
  have hΓexpΔ_wf : bev.fe.teleEnv[Γ_exp ++ Δ_inc] ⊢ ok :=
    (bev.fe.exp_to_tele_teleWF hΔ_inc).appendCtxWF hΓexp_wf
  have ⟨_, hBody⟩ := pi_body_sort (bev.fe.exp_to_tele hconv_inc.right)
  have ⟨hArgs_exp, _⟩ := famAx_apps_inv P.wf bev.fe hΓexpΔ_wf t
    (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ_inc hBody
  have hσ_lift : P.E[Γm ++ Δ'] ⊢ prev.liftN arity ⊣
      axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) (Γ_exp ++ Δ_inc) := by
    rw [axMapCtx_append]; exact SubstEqR.liftN hΔ_src hσm
  have hArgs_col : P.E[Γm ++ Δ'] ⊢
      (fun w => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ_inc w)).subst
        (prev.liftN arity)) ⊣
      (bev.fe.params ++ bev.fe.indices t) := by
    intro w
    have hw := (axInst_sound (formerCollapseInst P bev.fe) (hArgs_exp w)).substitution hσ_lift
    have hctx_get : axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length (p + r))).get w) =
        (bev.fe.params ++ bev.fe.indices t).get w := by
      rw [Ctx.get_map, axMap_of_prefix]
      exact (Expr.functor syn.universes.length _).map_id_apply P.ζ _
    dsimp only [formerCollapseInst_term, Env.Prefix.refl] at hw
    rw [← axMap_subst] at hw
    change P.E[Γm ++ Δ'] ⊢
      ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (Fin.append (paramVars bev.fe.np _) κ_inc w)).subst (prev.liftN arity)) :
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length (p + r))).get w)).subst
          (fun v => axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (Fin.append (paramVars bev.fe.np _) κ_inc v))).subst
        (prev.liftN arity)) at hw
    rw [hctx_get] at hw
    simpa [Expr.subst_subst] using hw
  have harg_wf : TeleWF P.E (fun _ => True) .nil (bev.fe.params ++ bev.fe.indices t) :=
    bev.fe.params_wf.append (by simpa using bev.fe.indices_wf t)
  have hbeta : P.E[Γm ++ Δ'] ⊢
      ((collapseTerm P bev.fe t Level.param).wkClosed).apps
        (fun w => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ_inc w)).subst
          (prev.liftN arity)) ≡
      Metalean.Checker.Value.PUnit.type (punitHead P) bev.fe.level : .sort bev.fe.level := by
    have hb := ctx_lam_wkClosed_apps_beta_R
      (E := P.E) (K := .all) (Γ := Γm ++ Δ')
      (Δ := bev.fe.params ++ bev.fe.indices t)
      (body := Metalean.Checker.Value.PUnit.type (punitHead P) bev.fe.level)
      (ret := .sort bev.fe.level)
      (xs := fun w => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ_inc w)).subst
        (prev.liftN arity))
      harg_wf .sortDF (Metalean.Checker.Value.PUnit.type_typed (punitHead_block P) bev.fe.level) hArgs_col
    simpa [collapseTerm, Ctx.instL_param, Level.inst_id,
      Metalean.Checker.Value.PUnit.type_subst] using hb
  have hpiEq : TypeEqR P.E .all Γm
      (Δ'.pi (Metalean.Checker.Value.PUnit.type (punitHead P) bev.fe.level))
      ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((sv gi).dom.subst (Ren.toSubst incI))).subst prev) := by
    have h1 : TypeEqR P.E .all Γm
        (Δ'.pi (Metalean.Checker.Value.PUnit.type (punitHead P) bev.fe.level))
        (Δ'.pi (((collapseTerm P bev.fe t Level.param).wkClosed).apps
          (fun w => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
            (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ_inc w)).subst
            (prev.liftN arity)))) :=
      typeEqR_pi_body hΔ_tele (.single ⟨bev.fe.level, hbeta.symm⟩)
    have h2 := (hC2 hconv_inc).symm
    have hshape : (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
          (Δ_inc.pi ((famAxConst P.ζ syn.universes.length (p + r) t).apps
            (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ_inc)))).subst prev =
        Δ'.pi (((collapseTerm P bev.fe t Level.param).wkClosed).apps
          (fun w => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
            (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ_inc w)).subst
            (prev.liftN arity))) := by
      rw [axMap_pi, Ctx.pi_subst]; congr 1
      rw [axMap_apps, Expr.subst_apps]; congr 1
      unfold famAxConst; rw [axMap_const_fam, Expr.wkClosed_subst]
    rw [hshape] at h2
    exact typeEqR_trans h1 (.single ⟨_, h2⟩)
  have hUnitTy : P.E[Γm] ⊢ Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) bev.fe.level) :
      (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((sv gi).dom.subst (Ren.toSubst incI))).subst prev :=
    typeEqR_retype hpiEq hUnitLam
  have hσext : P.E[Γm] ⊢
      Subst.extend prev (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) bev.fe.level)) ⊣
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Γ_exp).snoc
          (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((sv gi).dom.subst (Ren.toSubst incI))) :=
    SubstEqR.extend hUnitTy hσm
  let hEq : bev.fe.np + (supportOrdBefore P b syn bev s c g m).length =
      bev.fe.np + (supportOrdBefore P b syn bev s c g (m + 1)).length := by rw [hlen]
  have hcast := substWF_castEnd_right hEq hσext
  have hfun : (fun v => (Subst.extend prev
        (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) bev.fe.level)) v).rename
        (Fin.cast hEq)) =
      fun v : Var (bev.fe.np + (m + 1)) =>
        if hv : v.val < bev.fe.np + m then
          (prev ⟨v.val, hv⟩).rename (Fin.cast hEq)
        else
          (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) bev.fe.level)).rename (Fin.cast hEq) := by
    funext v
    cases v using Fin.lastCases with
    | last =>
      have hnot : ¬ ((Fin.last (bev.fe.np + m)).val < bev.fe.np + m) := by simp
      simp only [Subst.extend_last, hnot, ↓reduceDIte]
    | cast v =>
      have hlt : v.castSucc.val < bev.fe.np + m := v.isLt
      simp only [Subst.extend_castSucc, hlt, ↓reduceDIte]; rfl
  rwa [hfun] at hcast

/-- **Support C1 (`supportCollapseSubst_wf`):** simultaneously proves
`P.E[supportOrdCtx g m] ⊢ ok` and `P.E[supportOrdCtx g m] ⊢ supportCollapseSubst g m ⊣ axMapCtx .refl (collapseTerm P fe) (fe.paramsUp ++ teleTake (supportTele g) m)`. -/
theorem supportCollapseSubst_wf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    let p := b.types.length
    let r := syn.registry.length
    let sv := bev.support s c hq
    let inc := bev.inc s c hq
    ∀ (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length),
      (P.E[supportOrdCtx P b syn bev s c hq g m hm] ⊢ ok) ∧
      (P.E[supportOrdCtx P b syn bev s c hq g m hm] ⊢
        supportCollapseSubst P b syn bev s c hq g m hm ⊣
          axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
            (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m hm)) := by
  intro p r sv inc m
  induction m with
  | zero =>
    intro hm
    have h0 : bev.fe.np + (supportOrdBefore P b syn bev s c g 0).length = bev.fe.np := by
      simp [supportOrdBefore_zero]
    have hΓ₀ : P.E[bev.fe.params] ⊢ ok := by simpa [Tele.nil_append] using bev.fe.params_wf.appendCtxWF .nil
    have hctx : axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
        (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) 0 hm) = bev.fe.params := by
      rw [teleTake_zero, Tele.append_nil, FormerEv.paramsUp, axMapCtx_of_prefix]
      exact (Ctx.functor syn.universes.length 0 bev.fe.np).map_id_apply P.ζ bev.fe.params
    refine ⟨ctxWF_castEnd h0.symm hΓ₀, ?_⟩
    rw [hctx]
    have hid : P.E[bev.fe.params] ⊢ Subst.id ⊣ bev.fe.params := SubstWF.id hΓ₀
    have hcast := substWF_castEnd_right h0.symm hid
    simpa [supportCollapseSubst, supportOrdCtx, Subst.id, Fin.cast] using hcast
  | succ m ihm =>
    intro hm
    let L := supportFinsT (syn.pubFields s c) g.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g (L.get i)
    let st := bev.supported s c hq gi
    let incI := inc g i
    let prev := supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm)
    let Γm := supportOrdCtx P b syn bev s c hq g m (Nat.le_of_succ_le hm)
    let Γ_exp := bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m (Nat.le_of_succ_le hm)
    have ⟨hΓm, hσm⟩ := ihm (Nat.le_of_succ_le hm)
    have hIncSub := support_inc_substWF P b syn bev hlay s c hq g i
    have hC2 : ∀ {e₁ e₂ t}, bev.fe.expEnv[Γ_exp] ⊢ e₁ ≡ e₂ : t →
        P.E[Γm] ⊢ (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e₁).subst prev ≡
          (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e₂).subst prev :
          (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) t).subst prev := fun h =>
      (axInst_sound (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele h)).substitution hσm
    have hAtEq : teleAt (supportTele bev.fe sv inc g) i = (sv gi).dom.subst (Ren.toSubst incI) :=
      teleAt_teleOfFn _ i
    have hΓ_src : axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
        (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) (m + 1) hm) =
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Γ_exp).snoc
          (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((sv gi).dom.subst (Ren.toSubst incI))) := by
      have hts := teleTake_succ (supportTele bev.fe sv inc g) i
      change teleTake (supportTele bev.fe sv inc g) (m + 1) hm =
        (teleTake (supportTele bev.fe sv inc g) m (Nat.le_of_succ_le hm)).snoc
          (teleAt (supportTele bev.fe sv inc g) i) at hts
      rw [hts, hAtEq, Tele.append_snoc]; rfl
    rw [hΓ_src]
    unfold supportOrdCtx supportCollapseSubst; dsimp only
    split
    · -- Ordinary exit
      rename_i O hconv hExit
      have hord : (bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))).isRec gi = false := by
        have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
      have hlen : (supportOrdBefore P b syn bev s c g (m + 1)).length =
          (supportOrdBefore P b syn bev s c g m).length + 1 := by
        have hs := supportOrdBefore_succ P b syn bev s c g i
        dsimp only at hs; rw [hord] at hs; simpa [i] using hs
      have hOeq : P.E[Γm] ⊢
          (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (O.subst (Ren.toSubst incI))).subst prev ≡
          (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((sv gi).dom.subst (Ren.toSubst incI))).subst prev :
          .sort ((bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))).u gi) := by
        have h := (hC2 (hconv.substitution hIncSub)).symm
        change P.E[Γm] ⊢ _ ≡ _ : (Expr.sort _).subst prev at h
        rw [Expr.subst_sort] at h
        exact h
      let O' := (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (O.subst (Ren.toSubst incI))).subst prev
      have hΓ' : P.E[Γm.snoc O'] ⊢ ok := hΓm.snoc ⟨_, hOeq.left⟩
      refine ⟨ctxWF_castEnd (by rw [hlen]; omega) hΓ', ?_⟩
      have hσwk : P.E[Γm.snoc O'] ⊢ (fun v => (prev v).wk) ⊣
          axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Γ_exp :=
        substWF_wk_right hσm
      have hvar : P.E[Γm.snoc O'] ⊢ Expr.var (Fin.last _) :
          ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((sv gi).dom.subst (Ren.toSubst incI))).subst prev).wk := by
        have hv := hΓ'.var (Fin.last _)
        rw [Ctx.get_last] at hv
        exact Defeq.defeqDF (hOeq.wk O') hv
      have hsubEq : (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((sv gi).dom.subst (Ren.toSubst incI))).subst
            (fun v => (prev v).wk) =
          ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((sv gi).dom.subst (Ren.toSubst incI))).subst prev).wk := by
        simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
      have hσext : P.E[Γm.snoc O'] ⊢ Subst.extend (fun v => (prev v).wk) (.var (Fin.last _)) ⊣
          (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Γ_exp).snoc
            (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((sv gi).dom.subst (Ren.toSubst incI))) :=
        SubstEqR.extend (by rwa [hsubEq]) hσwk
      let hEq : bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + 1 =
          bev.fe.np + (supportOrdBefore P b syn bev s c g (m + 1)).length := by rw [hlen]; omega
      have hcast := substWF_castEnd_right hEq hσext
      have hfun : (fun v => (Subst.extend (fun w => (prev w).wk) (.var (Fin.last _)) v).rename (Fin.cast hEq)) =
          fun v : Var (bev.fe.np + (m + 1)) =>
            if hv : v.val < bev.fe.np + m then
              (prev ⟨v.val, hv⟩).rename (Fin.castLE (by rw [hlen]; omega))
            else
              .var ⟨bev.fe.np + (supportOrdBefore P b syn bev s c g m).length, by rw [hlen]; omega⟩ := by
        funext v
        cases v using Fin.lastCases with
        | last =>
          have hnot : ¬ ((Fin.last (bev.fe.np + m)).val < bev.fe.np + m) := by simp
          simp only [Subst.extend_last, hnot, ↓reduceDIte]; rfl
        | cast v =>
          have hlt : v.castSucc.val < bev.fe.np + m := v.isLt
          simp only [Subst.extend_castSucc, hlt, ↓reduceDIte, Expr.wk, Expr.wkFrom, Expr.rename_rename]
          congr 1; funext w; apply Fin.ext; simp [Ren.comp, Ren.wkFrom]
      rwa [hfun] at hcast
    · -- Recursive exit
      rename_i arity Δ t κ hΔ hconv hExit
      exact supportCollapseSubst_wf_rec P b syn bev hlay s c hq g m hm hΓm hσm hΔ hconv hExit

end SupportCollapse


/-! ### Section 5: `supportOrdEmb`, `supportCollapse_rename_eq_collapse`, `blockOf_supportConvT`, `blockOf_writtenCtorTeleT` -/

section SupportConvAndWritten

private theorem list_filter_or_eq_append {α : Type} (l : List α) (f g : α → Bool)
    (hpw : l.Pairwise fun x y => g x = true → f y = false)
    (hdisj : ∀ x ∈ l, ¬ (f x = true ∧ g x = true)) :
    l.filter (fun x => f x || g x) = l.filter f ++ l.filter g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    have hdisj' : ∀ y ∈ xs, ¬ (f y = true ∧ g y = true) := fun y hy => hdisj y (List.mem_cons_of_mem x hy)
    have hih := ih htail hdisj'
    cases hfx : f x with
    | true =>
      have hgx : g x = false := by
        cases hgx' : g x with
        | false => rfl
        | true => exact absurd ⟨hfx, hgx'⟩ (hdisj x List.mem_cons_self)
      simp [hfx, hgx, hih]
    | false =>
      cases hgx : g x with
      | true =>
        have hnil : xs.filter f = [] :=
          List.filter_eq_nil_iff.mpr fun y hy => by simp [hhead y hy hgx]
        simp [hfx, hgx, hih, hnil]
      | false =>
        simp [hfx, hgx, hih]

private theorem finRange_pairwise_lt (n : Nat) :
    (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [hij]

private theorem supportOrdBefore_append_succ (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (i : Fin (supportFinsT (syn.pubFields s c) g.val).length) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let L := supportFinsT (syn.pubFields s c) g.val
    supportOrdBefore P b syn bev s c g (i.val + 1) =
      supportOrdBefore P b syn bev s c g i.val ++
        if ev.isRec (supportField bev.fe g (L.get i)) = false then [i] else [] := by
  intro ev L
  unfold supportOrdBefore
  let f : Fin L.length → Bool := fun x => x.val < i.val && !(ev.isRec (supportField bev.fe g (L.get x)))
  let q : Fin L.length → Bool := fun x => x.val == i.val && !(ev.isRec (supportField bev.fe g (L.get x)))
  have hfg : (fun x : Fin L.length => x.val < i.val + 1 && !(ev.isRec (supportField bev.fe g (L.get x)))) =
      fun x => f x || q x := by
    funext x
    by_cases hlt : x.val < i.val
    · have h1 : x.val < i.val + 1 := by omega
      have hne : (x.val == i.val) = false := beq_false_of_ne (by omega)
      simp only [f, q, hlt, h1, hne, decide_true, Bool.true_and, Bool.false_and, Bool.or_false]
    · by_cases heq : x.val = i.val
      · have h1 : x.val < i.val + 1 := by omega
        have heqb : (x.val == i.val) = true := beq_iff_eq.mpr heq
        simp only [f, q, hlt, h1, heqb, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or]
      · have h1 : ¬ (x.val < i.val + 1) := by omega
        have hne : (x.val == i.val) = false := beq_false_of_ne heq
        simp only [f, q, hlt, h1, hne, decide_false, Bool.false_and, Bool.or_false]
  dsimp only
  rw [hfg, list_filter_or_eq_append]
  · congr 1
    have hq_filt : ∀ (l : List (Fin L.length)), l.Nodup → i ∈ l →
        l.filter q = if ev.isRec (supportField bev.fe g (L.get i)) = false then [i] else [] := by
      intro l hnd hmem
      induction l with
      | nil => cases hmem
      | cons x xs ih =>
        obtain ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have hnil : xs.filter q = [] := List.filter_eq_nil_iff.mpr fun y hy => by
            have hne : y.val ≠ i.val := fun h => hxnot (Fin.ext h ▸ hy)
            simp [q, hne]
          simp only [List.filter_cons, hnil]
          cases hrec : ev.isRec (supportField bev.fe g (L.get i)) <;>
            (simp only [List.get_eq_getElem] at hrec; simp [q, hrec])
        · have hne : x.val ≠ i.val := fun h => hxnot (Fin.ext h ▸ hmem')
          have hqx : q x = false := by simp [q, hne]
          simp [hqx, ih hnd' hmem']
    exact hq_filt (List.finRange L.length) (List.nodup_finRange _) (List.mem_finRange i)
  · exact (finRange_pairwise_lt L.length).imp fun hlt hq => by
      have heq : _ = i.val := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hq).1
      simp only [f, Bool.and_eq_false_iff, decide_eq_false_iff_not]; left; omega
  · intro x _ ⟨hf, hq⟩
    have h1 : x.val < i.val := decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hf).1
    have h2 : x.val = i.val := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hq).1
    omega

theorem ordBefore_lt_of_lt {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    {g₁ g₂ : Fin ev.nf} (hlt : g₁.val < g₂.val) (hord : ev.isRec g₁ = false) :
    (ev.ordBefore g₁.val).length < (ev.ordBefore g₂.val).length := by
  have h1 : (ev.ordBefore g₁.val).length < (ev.ordBefore (g₁.val + 1)).length := by
    have hs := ev.ordBefore_succ g₁
    change (ev.ordBefore (g₁.val + 1)).length = (ev.ordBefore g₁.val).length + if ev.isRec g₁ then 0 else 1 at hs
    rw [hs, hord]; simp
  exact Nat.lt_of_lt_of_le h1 (ordBefore_mono ev hlt)

/-- Renaming embedding `supportOrdCtx g m` into `ordCtx g`. -/
def supportOrdEmb (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) :
    Ren (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length)
      (bev.fe.np + ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordBefore g.val).length) :=
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let L := supportFinsT (syn.pubFields s c) g.val
  fun v =>
    if hv : v.val < bev.fe.np then
      ⟨v.val, Nat.lt_of_lt_of_le hv (Nat.le_add_right _ _)⟩
    else
      let k := v.val - bev.fe.np
      have hk : k < (supportOrdBefore P b syn bev s c g m).length := by omega
      let i := (supportOrdBefore P b syn bev s c g m)[k]'hk
      let gi := supportField bev.fe g (L.get i)
      have hmem : i ∈ supportOrdBefore P b syn bev s c g m := List.getElem_mem hk
      have hord : ev.isRec gi = false := by
        have h := (List.mem_filter.mp hmem).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        exact h.2
      have hlt : (ev.ordBefore gi.val).length < (ev.ordBefore g.val).length :=
        ordBefore_lt_of_lt ev (L.get i).isLt hord
      ⟨bev.fe.np + (ev.ordBefore gi.val).length, Nat.add_lt_add_left hlt bev.fe.np⟩

private theorem collapseSubst_succ_eq_ord (P : Pred) {ℓ₀ p r : Nat}
    {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (hm : m + 1 ≤ ev.nf) (O hconv)
    (hEx : ev.exit ⟨m, hm⟩ = .ordinary O hconv)
    (hle : fe.np + (ev.ordBefore m).length ≤ fe.np + (ev.ordBefore (m + 1)).length)
    (hlt_last : fe.np + (ev.ordBefore m).length < fe.np + (ev.ordBefore (m + 1)).length) :
    collapseSubst P ev (m + 1) hm = fun v : Var (fe.np + (m + 1)) =>
      if hv : v.val < fe.np + m then
        (collapseSubst P ev m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩).rename (Fin.castLE hle)
      else .var ⟨fe.np + (ev.ordBefore m).length, hlt_last⟩ := by
  dsimp only [collapseSubst]; split
  · rfl
  · rename_i _ _ _ _ _ _ h'; rw [hEx] at h'; cases h'

private theorem collapseSubst_succ_eq_rec (P : Pred) {ℓ₀ p r : Nat}
    {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (hm : m + 1 ≤ ev.nf) (arity Δ t κ hΔ hconv)
    (hEx : ev.exit ⟨m, hm⟩ = .recursive arity Δ t κ hΔ hconv)
    (hEq : fe.np + (ev.ordBefore m).length = fe.np + (ev.ordBefore (m + 1)).length) :
    collapseSubst P ev (m + 1) hm = fun v : Var (fe.np + (m + 1)) =>
      let prev := collapseSubst P ev m (Nat.le_of_succ_le hm)
      let Δ' := Ctx.substN prev arity (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)
      if hv : v.val < fe.np + m then (prev ⟨v.val, hv⟩).rename (Fin.cast hEq)
      else (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)).rename (Fin.cast hEq) := by
  dsimp only [collapseSubst]; split
  · rename_i _ _ h'; rw [hEx] at h'; cases h'
  · rename_i _ _ _ _ _ _ h'; rw [hEx] at h'; cases h'; rfl

private theorem supportCollapseSubst_succ_eq_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m + 1 ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (O hconv)
    (hEx : (bev.supported s c hq (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩))).exit =
      .ordinary O hconv)
    (hle : bev.fe.np + (supportOrdBefore P b syn bev s c g m).length ≤
           bev.fe.np + (supportOrdBefore P b syn bev s c g (m + 1)).length)
    (hlt_last : bev.fe.np + (supportOrdBefore P b syn bev s c g m).length <
                bev.fe.np + (supportOrdBefore P b syn bev s c g (m + 1)).length) :
    supportCollapseSubst P b syn bev s c hq g (m + 1) hm = fun v : Var (bev.fe.np + (m + 1)) =>
      if hv : v.val < bev.fe.np + m then
        (supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩).rename (Fin.castLE hle)
      else .var ⟨bev.fe.np + (supportOrdBefore P b syn bev s c g m).length, hlt_last⟩ := by
  dsimp only [supportCollapseSubst]; split
  · rfl
  · rename_i _ _ _ _ _ _ h'; rw [hEx] at h'; cases h'

private theorem supportCollapseSubst_succ_eq_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m + 1 ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (arity Δ t κ hΔ hconv)
    (hEx : (bev.supported s c hq (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get ⟨m, hm⟩))).exit =
      .recursive arity Δ t κ hΔ hconv)
    (hEq : bev.fe.np + (supportOrdBefore P b syn bev s c g m).length =
           bev.fe.np + (supportOrdBefore P b syn bev s c g (m + 1)).length) :
    supportCollapseSubst P b syn bev s c hq g (m + 1) hm = fun v : Var (bev.fe.np + (m + 1)) =>
      let prev := supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm)
      let Δ' := Ctx.substN prev arity (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
        (Ctx.substN (Ren.toSubst (bev.inc s c hq g ⟨m, hm⟩)) arity Δ))
      if hv : v.val < bev.fe.np + m then (prev ⟨v.val, hv⟩).rename (Fin.cast hEq)
      else (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) bev.fe.level)).rename (Fin.cast hEq) := by
  dsimp only [supportCollapseSubst]; split
  · rename_i _ _ h'; rw [hEx] at h'; cases h'
  · rename_i _ _ _ _ _ _ h'; rw [hEx] at h'; cases h'; rfl

private theorem collapseSubst_prefix (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) :
    ∀ {m₁ m₂ : Nat} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ ev.nf) (v : Var (fe.np + m₁)),
      (collapseSubst P ev m₁ (Nat.le_trans hm₁₂ hm₂) v).rename
          (Fin.castLE (Nat.add_le_add_left (ordBefore_mono ev hm₁₂) fe.np)) =
        collapseSubst P ev m₂ hm₂ (v.castLE (Nat.add_le_add_left hm₁₂ fe.np)) := by
  intro m₁ m₂
  induction m₂ with
  | zero =>
    intro hm₁₂ hm₂ v
    have hm0 : m₁ = 0 := Nat.eq_zero_of_le_zero hm₁₂
    subst hm0
    exact Expr.rename_id _
  | succ m₂ ih =>
    intro hm₁₂ hm₂ v
    by_cases heq : m₁ = m₂ + 1
    · subst heq; exact Expr.rename_id _
    · have hle : m₁ ≤ m₂ := by omega
      have hprev := ih hle (Nat.le_of_succ_le hm₂) v
      have hlt : (v.castLE (Nat.add_le_add_left hm₁₂ fe.np)).val < fe.np + m₂ := by
        have := v.isLt; simp only [Fin.val_castLE]; omega
      cases hEx : ev.exit ⟨m₂, hm₂⟩ with
      | ordinary O hconv =>
        have hs := ev.ordBefore_succ ⟨m₂, hm₂⟩
        change (ev.ordBefore (m₂ + 1)).length = (ev.ordBefore m₂).length + if ev.isRec ⟨m₂, hm₂⟩ then 0 else 1 at hs
        have hord : ev.isRec ⟨m₂, hm₂⟩ = false := by simp [CtorEv.isRec, hEx]
        rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        rw [collapseSubst_succ_eq_ord P ev m₂ hm₂ O hconv hEx (by omega) (by omega)]
        simp only [hlt, ↓reduceDIte]
        rw [show (⟨(v.castLE (Nat.add_le_add_left hm₁₂ fe.np)).val, hlt⟩ : Var (fe.np + m₂)) =
            v.castLE (Nat.add_le_add_left hle fe.np) from Fin.ext rfl, ← hprev, Expr.rename_rename]; rfl
      | recursive arity Δ t κ hΔ hconv =>
        have hs := ev.ordBefore_succ ⟨m₂, hm₂⟩
        change (ev.ordBefore (m₂ + 1)).length = (ev.ordBefore m₂).length + if ev.isRec ⟨m₂, hm₂⟩ then 0 else 1 at hs
        have hrec : ev.isRec ⟨m₂, hm₂⟩ = true := by simp [CtorEv.isRec, hEx]
        rw [hrec] at hs; simp only [↓reduceIte, Nat.add_zero] at hs
        rw [collapseSubst_succ_eq_rec P ev m₂ hm₂ arity Δ t κ hΔ hconv hEx (by omega)]
        simp only [hlt, ↓reduceDIte]
        rw [show (⟨(v.castLE (Nat.add_le_add_left hm₁₂ fe.np)).val, hlt⟩ : Var (fe.np + m₂)) =
            v.castLE (Nat.add_le_add_left hle fe.np) from Fin.ext rfl, ← hprev, Expr.rename_rename]; rfl

private theorem collapseSubst_ordField_local (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) (g : Fin ev.nf) (hord : ev.isRec g = false)
    {m : Nat} (hgm : g.val < m) (hm : m ≤ ev.nf) :
    collapseSubst P ev m hm ⟨fe.np + g.val, by omega⟩ =
      .var ⟨fe.np + (ev.ordBefore g.val).length,
        Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by
          have hs := ev.ordBefore_succ g
          change (ev.ordBefore (g.val + 1)).length = (ev.ordBefore g.val).length + if ev.isRec g then 0 else 1 at hs
          rw [hs, hord]; simp) (ordBefore_mono ev hgm)) fe.np⟩ := by
  have h1 := collapseSubst_prefix P ev (m₁ := g.val + 1) (m₂ := m) hgm hm ⟨fe.np + g.val, by omega⟩
  have hstep : collapseSubst P ev (g.val + 1) (Nat.le_trans hgm hm) ⟨fe.np + g.val, by omega⟩ =
      .var ⟨fe.np + (ev.ordBefore g.val).length, by
        have hs := ev.ordBefore_succ g
        change (ev.ordBefore (g.val + 1)).length = (ev.ordBefore g.val).length + if ev.isRec g then 0 else 1 at hs
        rw [hs, hord]; simp⟩ := by
    have hs := ev.ordBefore_succ g
    change (ev.ordBefore (g.val + 1)).length = (ev.ordBefore g.val).length + if ev.isRec g then 0 else 1 at hs
    rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
    cases hEx : ev.exit ⟨g.val, Nat.le_trans hgm hm⟩ with
    | ordinary O hconv =>
      rw [collapseSubst_succ_eq_ord P ev g.val (Nat.le_trans hgm hm) O hconv hEx (by omega) (by omega)]
      have hnot : ¬ (fe.np + g.val < fe.np + g.val) := by omega
      simp only [hnot, ↓reduceDIte]
    | recursive arity Δ t κ hΔ hconv =>
      have hrec : ev.isRec g = true := by simp [CtorEv.isRec, hEx]
      rw [hord] at hrec; cases hrec
  have hcastEq : (⟨fe.np + g.val, by omega⟩ : Var (fe.np + m)) =
      Fin.castLE (Nat.add_le_add_left hgm fe.np) ⟨fe.np + g.val, by omega⟩ := Fin.ext rfl
  rw [hcastEq, ← h1, hstep]; rfl

private theorem collapseSubst_recField (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) (g : Fin ev.nf)
    {arity : Nat} {Δ : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + g.val) (fe.np + g.val + arity)}
    {t : Fin (p + r)} {κ : Fin (fe.nidx t) → Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + g.val + arity)}
    {hΔ hconv} (hEx : ev.exit g = .recursive arity Δ t κ hΔ hconv)
    {m : Nat} (hgm : g.val < m) (hm : m ≤ ev.nf) :
    collapseSubst P ev m hm ⟨fe.np + g.val, by omega⟩ =
      ((Ctx.substN (collapseSubst P ev g.val g.isLt.le) arity
          (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)).lam
        (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)).rename
        (Fin.castLE (Nat.add_le_add_left (ordBefore_mono ev (Nat.le_of_lt hgm)) fe.np)) := by
  have h1 := collapseSubst_prefix P ev (m₁ := g.val + 1) (m₂ := m) hgm hm ⟨fe.np + g.val, by omega⟩
  have hlen : (ev.ordBefore (g.val + 1)).length = (ev.ordBefore g.val).length := by
    have hs := ev.ordBefore_succ g
    change (ev.ordBefore (g.val + 1)).length = (ev.ordBefore g.val).length + if ev.isRec g then 0 else 1 at hs
    rw [hs]; simp [CtorEv.isRec, hEx]
  have hstep : collapseSubst P ev (g.val + 1) (Nat.le_trans hgm hm) ⟨fe.np + g.val, by omega⟩ =
      ((Ctx.substN (collapseSubst P ev g.val g.isLt.le) arity
          (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)).lam
        (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)).rename
        (Fin.cast (by omega)) := by
    rw [collapseSubst_succ_eq_rec P ev g.val (Nat.le_trans hgm hm) arity Δ t κ hΔ hconv hEx (by omega)]
    have hnot : ¬ (fe.np + g.val < fe.np + g.val) := by omega
    simp only [hnot, ↓reduceDIte]
  have hcastEq : (⟨fe.np + g.val, by omega⟩ : Var (fe.np + m)) =
      Fin.castLE (Nat.add_le_add_left hgm fe.np) ⟨fe.np + g.val, by omega⟩ := Fin.ext rfl
  rw [hcastEq, ← h1, hstep, Expr.rename_rename]; rfl

private theorem ctx_lam_rename {ζ : Sigs} {ℓ a b : Nat} :
    ∀ (k : Nat) (Δ : Ctx ζ ℓ a (a + k)) (body : Expr ζ ℓ (a + k)) (ρ : Ren a b),
      (Δ.lam body).rename ρ =
        (Ctx.substN (Ren.toSubst ρ) k Δ).lam (body.rename (ρ.liftN k)) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro body ρ; rfl
  | snoc k Δ' A ih =>
    intro body ρ
    change (Ctx.lam (.lam A body) Δ').rename ρ =
      Ctx.lam (.lam (A.subst ((Ren.toSubst ρ).liftN k)) (body.rename ((ρ.liftN k).lift))) (Ctx.substN (Ren.toSubst ρ) k Δ')
    rw [ih (.lam A body) ρ]
    congr 1
    rw [Expr.rename.lam, ← Expr.subst_vars]
    congr 1
    have hlift : (Ren.toSubst (ζ := ζ) (ℓ := ℓ) (ρ.liftN k)) = (Ren.toSubst (ζ := ζ) (ℓ := ℓ) ρ).liftN k := by
      clear Δ' A ih body
      induction k with
      | zero => rfl
      | succ m ihm =>
        change Ren.toSubst ((ρ.liftN m).lift) = ((Ren.toSubst ρ).liftN m).lift
        rw [← ihm]; funext v; cases v using Fin.lastCases with
        | last => simp [Ren.toSubst, Ren.lift, Subst.lift_last]
        | cast v => simp [Ren.toSubst, Ren.lift, Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.rename.var]
    exact congrArg (Expr.subst · A) hlift

private theorem ctx_substN_substN {ζ : Sigs} {ℓ a b c : Nat}
    (σ : Subst ζ ℓ a b) (τ : Subst ζ ℓ b c) :
    ∀ (k : Nat) (Δ : Ctx ζ ℓ a (a + k)),
      Ctx.substN τ k (Ctx.substN σ k Δ) = Ctx.substN (Subst.comp σ τ) k Δ := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ' A ih =>
    change (Ctx.substN τ k (Ctx.substN σ k Δ')).snoc ((A.subst (σ.liftN k)).subst (τ.liftN k)) =
      (Ctx.substN (Subst.comp σ τ) k Δ').snoc (A.subst ((Subst.comp σ τ).liftN k))
    rw [ih, Expr.subst_subst]
    congr 1
    have hcomp : Subst.comp (σ.liftN k) (τ.liftN k) = (Subst.comp σ τ).liftN k := by
      clear Δ' A ih
      induction k with
      | zero => rfl
      | succ m ihm =>
        change Subst.comp (σ.liftN m).lift (τ.liftN m).lift = ((Subst.comp σ τ).liftN m).lift
        rw [← ihm]
        funext v; cases v using Fin.lastCases with
        | last => simp only [Subst.comp, Subst.lift_last, Expr.subst_var]
        | cast v =>
          simp only [Subst.comp, Subst.lift_castSucc, Expr.wk, Expr.wkFrom, Expr.rename_subst, Expr.subst_rename]
          congr 1; funext u
          simp only [Subst.precomp, Subst.lift_castSucc, Ren.wkFrom, u.isLt, ↓reduceDIte]
          rfl
    rw [hcomp]

private theorem axMapCtx_substN {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ a b : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (σ : Subst (famAxSigs ζ₀ ℓ₀ k) ℓ a b) :
    ∀ (n : Nat) (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a (a + n)),
      axMapCtx pre target (Ctx.substN σ n Δ) =
        Ctx.substN (fun v => axMap pre target (σ v)) n (axMapCtx pre target Δ) := by
  intro n Δ
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc n Δ' A ih =>
    change (axMapCtx pre target (Ctx.substN σ n Δ')).snoc (axMap pre target (A.subst (σ.liftN n))) =
      (Ctx.substN (fun v => axMap pre target (σ v)) n (axMapCtx pre target Δ')).snoc
        ((axMap pre target A).subst (Subst.liftN (fun v => axMap pre target (σ v)) n))
    rw [ih, ← axMap_subst]
    congr 1
    have hlift : (fun v => axMap pre target (σ.liftN n v)) = Subst.liftN (fun v => axMap pre target (σ v)) n := by
      clear Δ' A ih
      induction n with
      | zero => rfl
      | succ m ihm =>
        funext v; cases v using Fin.lastCases with
        | last =>
          change axMap pre target ((σ.liftN m).lift (Fin.last _)) =
            (Subst.liftN (fun u => axMap pre target (σ u)) m).lift (Fin.last _)
          rw [Subst.lift_last, Subst.lift_last]; rfl
        | cast v =>
          change axMap pre target ((σ.liftN m).lift v.castSucc) =
            (Subst.liftN (fun u => axMap pre target (σ u)) m).lift v.castSucc
          rw [Subst.lift_castSucc, Subst.lift_castSucc, axMap_wk, ← ihm]
    rw [hlift]

private theorem punit_unit_rename {ζ : Sigs} {ℓ m n : Nat} (ηU : Head ζ (.inductive PUnit.sig))
    (u : Level ℓ) (ρ : Ren m n) :
    (Metalean.Checker.Value.PUnit.unit (n := m) ηU u).rename ρ =
      Metalean.Checker.Value.PUnit.unit (n := n) ηU u := by
  unfold Metalean.Checker.Value.PUnit.unit
  rw [Expr.rename.ctor]
  congr 1 <;> funext i <;> exact i.elim0

/-- Exact syntactic agreement of `supportCollapseSubst` renamed by `supportOrdEmb` with
`collapseSubst` precomposed with `supportThin`. -/
theorem supportCollapse_rename_eq_collapse (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let L := supportFinsT (syn.pubFields s c) g.val
    ∀ (m : Nat) (hm : m ≤ L.length) (v : Var (bev.fe.np + m)),
      (supportCollapseSubst P b syn bev s c hq g m hm v).rename
          (supportOrdEmb P b syn bev s c g m) =
        collapseSubst P ev g.val g.isLt.le (supportThin L m hm v) := by
  intro ev L m
  induction m with
  | zero =>
    intro hm v
    have hvp : v.val < bev.fe.np := by omega
    have hthin : supportThin (np := bev.fe.np) L 0 hm v = ⟨v.val, Nat.lt_of_lt_of_le hvp (Nat.le_add_right _ _)⟩ := by
      simp [supportThin, hvp]
    rw [hthin, collapseSubst_param P ev g.val g.isLt.le ⟨v.val, hvp⟩]
    simp only [supportCollapseSubst, Expr.rename.var, supportOrdEmb, hvp, ↓reduceDIte]
  | succ m ih =>
    intro hm v
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g (L.get i)
    let st := bev.supported s c hq gi
    let incI := bev.inc s c hq g i
    let prev := supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm)
    have hEmbPref : ∀ (w : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length))
        (hle : bev.fe.np + (supportOrdBefore P b syn bev s c g m).length ≤
               bev.fe.np + (supportOrdBefore P b syn bev s c g (m + 1)).length),
        supportOrdEmb P b syn bev s c g (m + 1) (w.castLE hle) =
          supportOrdEmb P b syn bev s c g m w := by
      intro w hle
      by_cases hwp : w.val < bev.fe.np
      · simp [supportOrdEmb, hwp]
      · simp only [supportOrdEmb, Fin.val_castLE, hwp, ↓reduceDIte]
        have happ := supportOrdBefore_append_succ P b syn bev s c g i
        have hk : w.val - bev.fe.np < (supportOrdBefore P b syn bev s c g m).length := by omega
        have hgetEq : (supportOrdBefore P b syn bev s c g (m + 1))[w.val - bev.fe.np]'(by omega) =
            (supportOrdBefore P b syn bev s c g m)[w.val - bev.fe.np]'hk := by
          dsimp only at happ
          simp only [show m + 1 = i.val + 1 from rfl, happ]
          exact List.getElem_append_left (by simpa [i] using hk)
        exact Fin.ext (by dsimp only; rw [hgetEq])
    by_cases hv : v.val < bev.fe.np + m
    · have hthinEq : supportThin (np := bev.fe.np) L (m + 1) hm v =
          supportThin (np := bev.fe.np) L m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩ := by
        by_cases hvp : v.val < bev.fe.np
        · simp [supportThin, hvp]
        · simp [supportThin, hvp]
      rw [hthinEq, ← ih (Nat.le_of_succ_le hm) ⟨v.val, hv⟩]
      cases hExit : (bev.supported s c hq gi).exit with
      | ordinary O hconv =>
        have hord : ev.isRec gi = false := by
          have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
        have hs := supportOrdBefore_succ P b syn bev s c g i
        dsimp only at hs; rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        rw [supportCollapseSubst_succ_eq_ord P b syn bev s c hq g m hm O hconv hExit (by dsimp [i] at hs; omega) (by dsimp [i] at hs; omega)]
        simp only [hv, ↓reduceDIte, Expr.rename_rename]
        congr 1; funext w; exact hEmbPref w _
      | recursive arity Δ t κ hΔ hconv =>
        have hrec : ev.isRec gi = true := by
          have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
        have hs := supportOrdBefore_succ P b syn bev s c g i
        dsimp only at hs; rw [hrec] at hs; simp only [↓reduceIte, Nat.add_zero] at hs
        rw [supportCollapseSubst_succ_eq_rec P b syn bev s c hq g m hm arity Δ t κ hΔ hconv hExit (by dsimp [i] at hs; omega)]
        simp only [hv, ↓reduceDIte, Expr.rename_rename]
        congr 1; funext w; exact hEmbPref w (by dsimp [i] at hs; omega)
    · have hvLast : v.val = bev.fe.np + m := by have := v.isLt; omega
      have hthinLast : supportThin (np := bev.fe.np) L (m + 1) hm v =
          ⟨bev.fe.np + gi.val, Nat.add_lt_add_left (L.get i).isLt bev.fe.np⟩ := by
        have hnotp : ¬ v.val < bev.fe.np := by omega
        simp only [supportThin, hnotp, ↓reduceDIte]
        apply Fin.ext; dsimp only
        have hsub : v.val - bev.fe.np = m := by omega
        simp [gi, supportField, L, i, hsub]
      rw [hthinLast]
      cases hExit : (bev.supported s c hq gi).exit with
      | ordinary O hconv =>
        have hord : ev.isRec gi = false := by
          have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
        have hs := supportOrdBefore_succ P b syn bev s c g i
        dsimp only at hs; rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        rw [supportCollapseSubst_succ_eq_ord P b syn bev s c hq g m hm O hconv hExit (by dsimp [i] at hs; omega) (by dsimp [i] at hs; omega)]
        rw [collapseSubst_ordField_local P ev gi hord (L.get i).isLt g.isLt.le]
        simp only [hv, ↓reduceDIte, Expr.rename.var]
        have hnotp : ¬ (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length < bev.fe.np) := by omega
        simp only [supportOrdEmb, hnotp, ↓reduceDIte]
        apply congrArg Expr.var; apply Fin.ext; dsimp only
        have happ := supportOrdBefore_append_succ P b syn bev s c g i
        dsimp only at happ
        have hord' : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec
            (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get i)) = false := hord
        rw [hord'] at happ; simp only [↓reduceIte] at happ
        have hgetLast : (supportOrdBefore P b syn bev s c g (m + 1))[(supportOrdBefore P b syn bev s c g m).length]'(by
            rw [show m + 1 = i.val + 1 from rfl, happ]; simp [i]) = i := by
          simp only [show m + 1 = i.val + 1 from rfl, happ]
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp [i]
        have hsub : bev.fe.np + (supportOrdBefore P b syn bev s c g m).length - bev.fe.np =
            (supportOrdBefore P b syn bev s c g m).length := Nat.add_sub_cancel_left _ _
        simp only [hsub, hgetLast]; rfl
      | recursive arity Δ t κ hΔ hconv =>
        have hrec : ev.isRec gi = true := by
          have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
        have hs := supportOrdBefore_succ P b syn bev s c g i
        dsimp only at hs; rw [hrec] at hs; simp only [↓reduceIte, Nat.add_zero] at hs
        rw [supportCollapseSubst_succ_eq_rec P b syn bev s c hq g m hm arity Δ t κ hΔ hconv hExit (by dsimp [i] at hs; omega)]
        have hren := st.exit_ren
        rw [hExit] at hren
        cases hEvEx : ev.exit gi with
        | ordinary _ _ => rw [hEvEx] at hren; exact False.elim hren
        | recursive arity' Δ' t' κ' hΔ' hconv' =>
          rw [hEvEx] at hren
          obtain ⟨rfl, htEq, hΔEq, _⟩ := hren
          have hΔEq' : Δ' = Ctx.substN (Ren.toSubst (supportThin (np := bev.fe.np)
              (supportFinsT (syn.pubFields s c) gi.val) _ (Nat.le_refl _))) arity Δ := (eq_of_heq hΔEq).symm
          rw [collapseSubst_recField P ev gi hEvEx (L.get i).isLt g.isLt.le, hΔEq']
          simp only [hv, ↓reduceDIte, ctx_lam_rename, punit_unit_rename,
            ctx_substN_substN, axMapCtx_substN]
          congr 1; congr 1
          funext u
          dsimp only [Subst.comp, Ren.toSubst]
          rw [show axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (Expr.var (incI u)) = Expr.var (incI u) from rfl,
            Expr.subst_var, expr_subst_toSubst, expr_subst_toSubst, Expr.rename_rename]
          rw [show axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (Expr.var _) = Expr.var _ from rfl,
            Expr.subst_var, expr_subst_toSubst]
          have hcompL : (prev (incI u)).rename (supportOrdEmb P b syn bev s c g m) =
              collapseSubst P ev g.val g.isLt.le (supportThin L m (Nat.le_of_succ_le hm) (incI u)) :=
            ih (Nat.le_of_succ_le hm) (incI u)
          have hcompEmb : (fun w => supportOrdEmb P b syn bev s c g (m + 1) (Fin.cast (by
              have hrec : ev.isRec gi = true := by
                have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
              have hs := supportOrdBefore_succ P b syn bev s c g i
              dsimp only at hs; rw [hrec] at hs; simpa [i] using hs.symm) w)) =
              supportOrdEmb P b syn bev s c g m := funext fun w => hEmbPref w (by dsimp [i] at hs; omega)
          rw [show (prev (incI u)).rename (Ren.comp (supportOrdEmb P b syn bev s c g (m + 1)) (Fin.cast _)) =
              (prev (incI u)).rename (supportOrdEmb P b syn bev s c g m) from congrArg (Expr.rename · _) hcompEmb]
          rw [hcompL]
          have hThinEq : supportThin (np := bev.fe.np) L m (Nat.le_of_succ_le hm) (incI u) =
              (supportThin (np := bev.fe.np) (supportFinsT (syn.pubFields s c) gi.val) _ (Nat.le_refl _) u).castLE
                (Nat.add_le_add_left (Nat.le_of_lt (L.get i).isLt) bev.fe.np) := by
            apply Fin.ext
            exact bev.inc_eq s c hq g i u
          rw [hThinEq]
          exact (collapseSubst_prefix P ev (Nat.le_of_lt (L.get i).isLt) g.isLt.le _).symm

end SupportConvAndWritten


/-! ### Section 5b: `clean_extMap_eq_supportCollapse`, `support_ordPhase`, `blockOf_supportConvT`, `blockOf_writtenCtorTeleT` -/

section SupportConvProof

/-- Clean-expression conversion on `supportTele`: for any expression `e` reading a clean term `t`
in `fe.expEnv[fe.paramsUp (p + r) ++ teleTake (supportTele g) m ++ Δ]`, `extMap e` substituted by
`ρ_exp` is definitionally equal in `E₁[Γ]` to
`((axMap .refl (collapseTerm P fe) e).subst ((supportCollapseSubst ... m).liftN k)).map (.step .refl)`
substituted by `σ_col`. -/
private theorem clean_extMap_eq_supportCollapse (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    {d k nΓ : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + m) (bev.fe.np + m + k)}
    {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 nΓ}
    {ρ_exp : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + m + k) nΓ}
    {σ_col : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k) nΓ}
    {φ₁ : Nat → Option (Var (bev.fe.np + m + k))}
    {φ₂ : Nat → Option (Var (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k))}
    {t : Term}
    {e T : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + m + k)}
    (hE₁ : EnvWF (P.E.snoc (.inductive (blockOf P b syn bev))))
    (hΓ : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ok)
    (hΔ_wf : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) m hm) Δ)
    (hρ_exp : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ρ_exp ⊣
      extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) m hm ++ Δ))
    (hσ_col : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ σ_col ⊣
      (supportOrdCtx P b syn bev s c hq g m hm ++
        Ctx.substN (supportCollapseSubst P b syn bev s c hq g m hm) k
          (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)).map (.step .refl))
    (hcol_bd : ∀ i < d,
      ∀ (h1 : i < bev.fe.np + m + k),
        ∃ (h2 : i < bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k),
          ((supportCollapseSubst P b syn bev s c hq g m hm).liftN k) ⟨bev.fe.np + m + k - 1 - i, by omega⟩ =
            .var ⟨bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k - 1 - i, by omega⟩)
    (hbd_eq : ∀ i < d,
      ∀ (h1 : i < bev.fe.np + m + k)
        (h2 : i < bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k),
        ρ_exp ⟨bev.fe.np + m + k - 1 - i, by omega⟩ =
          σ_col ⟨bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k - 1 - i, by omega⟩ ∨
        ∃ T_i, (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢
          ρ_exp ⟨bev.fe.np + m + k - 1 - i, by omega⟩ ≡
          σ_col ⟨bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k - 1 - i, by omega⟩ : T_i)
    (hcl : t.toOpen.ClosedAt d)
    (hfr_col : t.FreeOK fun x => ∀ v₁, φ₁ x = some v₁ →
      ∃ v₂, φ₂ x = some v₂ ∧
        ((supportCollapseSubst P b syn bev s c hq g m hm).liftN k) v₁ = .var v₂)
    (hφ_eq : ∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ →
      ρ_exp v₁ = σ_col v₂ ∨
      ∃ T_x, (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢ ρ_exp v₁ ≡ σ_col v₂ : T_x)
    (hav : t.AvoidsNames fun nm => ∃ j' : Fin (b.types.length + syn.registry.length),
      nm = expNamesFn b syn bev.priv j')
    (hrd : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) m hm ++ Δ)) φ₁ t e)
    (hty : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) m hm ++ Δ] ⊢ e : T) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    E₁[Γ] ⊢ (extMap P b syn bev e).subst ρ_exp ≡
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e).subst
          ((supportCollapseSubst P b syn bev s c hq g m hm).liftN k)).map (.step .refl)).subst σ_col :
      (extMap P b syn bev T).subst ρ_exp := by
  intro I E₁
  let p := b.types.length
  let r := syn.registry.length
  let sv := bev.support s c hq
  let inc := bev.inc s c hq
  let Γ₁ := bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m hm ++ Δ
  let Γ₂ := supportOrdCtx P b syn bev s c hq g m hm ++
    Ctx.substN (supportCollapseSubst P b syn bev s c hq g m hm) k
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)
  have havPriv : t.AvoidsNames fun nm => ∃ a : Fin r, nm = bev.priv a.val := by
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
    exact hmono (fun nm ⟨a, ha⟩ => ⟨Fin.natAdd p a, by dsimp only [expNamesFn]; rw [Fin.append_right]; exact ha⟩) hav
  have hrd₁ : Reads E₁ .all (blockRoles P b syn bev) syn.universes bev.universes_nodup
      (LocalContext.ofCtx (extMapCtx P b syn bev Γ₁)) φ₁ t (extMap P b syn bev e) := by
    have h1 := reads_extMap P b syn bev hlay havPriv hrd
    rwa [localTeleAxMap_ofCtx] at h1
  have hΓpref_wf : bev.fe.expEnv[bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m hm] ⊢ ok := by
    have hΓfull := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
    have htele := (teleWF_append_inv0 (ctxWF_to_teleWF hΓfull)).2
    exact (teleWF_teleTake htele m hm).appendCtxWF (paramsUp_exp_wf bev.fe)
  have hΓ₁_wf : bev.fe.expEnv[Γ₁] ⊢ ok := hΔ_wf.appendCtxWF hΓpref_wf
  have ⟨hord_wf, hsub_m⟩ := supportCollapseSubst_wf P b syn bev hlay s c hq g m hm
  have hΔ_ax : TeleWF P.E (fun _ => True)
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
        (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m hm))
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ) :=
    axInst_teleWF (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele_teleWF hΔ_wf)
  have hΔ_col : TeleWF P.E (fun _ => True) (supportOrdCtx P b syn bev s c hq g m hm)
      (Ctx.substN (supportCollapseSubst P b syn bev s c hq g m hm) k
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)) :=
    teleWFR_substN hsub_m hΔ_ax
  have hsub_lift : P.E[Γ₂] ⊢ (supportCollapseSubst P b syn bev s c hq g m hm).liftN k ⊣
      axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Γ₁ := by
    have h1 := SubstEqR.liftN hΔ_ax hsub_m
    rwa [axMapCtx_append]
  have hrd_pre : Reads P.E .all P.ρ syn.universes bev.universes_nodup (LocalContext.ofCtx Γ₂) φ₂ t
      ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e).subst
        ((supportCollapseSubst P b syn bev s c hq g m hm).liftN k)) :=
    reads_collapse_gen P (fe := bev.fe) (names := expNamesFn b syn bev.priv)
      (hinj := expNamesFn_inj bev.primNames_nodup bev.priv_inj (fun a => (bev.priv_fresh a).2))
      (hfresh := fun j' => by
        cases j' using Fin.addCases with
        | left s' => simp only [expNamesFn, Fin.append_left]
                     exact coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s'))
        | right a => simp only [expNamesFn, Fin.append_right]
                     exact coord_none_of_not_mem_rows P (bev.priv_fresh a.val).1)
      (Ξ₁ := LocalContext.ofCtx Γ₁) (Ξ₂ := LocalContext.ofCtx Γ₂)
      (σ := (supportCollapseSubst P b syn bev s c hq g m hm).liftN k)
      (τ := (supportCollapseSubst P b syn bev s c hq g m hm).liftN k)
      (φ₁ := φ₁) (φ₂ := φ₂) (e := e) (T := T)
      (by rw [localTele_ofCtx_toCtx]; exact hΓ₁_wf)
      (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact hsub_lift)
      (by intro v; rw [localTele_ofCtx_letSubst, localTele_ofCtx_letSubst]; exact (Expr.subst_id _).symm)
      hcol_bd
      (term_closedAt_of_toOpen hcl) hfr_col hav hrd
      (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty)
  have hrd₂ : Reads E₁ .all (blockRoles P b syn bev) syn.universes bev.universes_nodup
      (LocalContext.ofCtx (Γ₂.map (.step .refl))) φ₂ t
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e).subst
          ((supportCollapseSubst P b syn bev s c hq g m hm).liftN k)).map (.step .refl)) := by
    have h1 := Reads.map (blockRoles_extends P b syn bev) hrd_pre
    rwa [localTeleMap_ofCtx] at h1
  have hty₁ : E₁[Γ] ⊢ (extMap P b syn bev e).subst ρ_exp : (extMap P b syn bev T).subst ρ_exp :=
    ((extMap_defeq P b syn bev hlay hty).mono (fun _ _ _ => trivial)).substitution hρ_exp
  exact reads_unique_defeq_subst hE₁ hΓ
    (by rw [localTele_ofCtx_toCtx]; exact hρ_exp)
    (by rw [localTele_ofCtx_toCtx]; exact hσ_col)
    (by intro v; rw [localTele_ofCtx_letSubst]; rfl)
    (by intro v; rw [localTele_ofCtx_letSubst]; rfl)
    (term_closedAt_of_toOpen hcl) hbd_eq hφ_eq hrd₁ hrd₂ hty₁

/-- Substitution sending each ordinary support variable in `supportOrdCtx g m` to its position in
`extMapCtx (fe.paramsUp (p + r) ++ teleTake (supportTele g) m)`. -/
private def toSupportPrefix (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (_hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length) :
    Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length) (bev.fe.np + m) :=
  fun v =>
    if hv : v.val < bev.fe.np then .var ⟨v.val, by omega⟩
    else
      let k := v.val - bev.fe.np
      have hk : k < (supportOrdBefore P b syn bev s c g m).length := by have := v.isLt; omega
      let i := (supportOrdBefore P b syn bev s c g m)[k]'hk
      have him : i.val < m := by
        have hmem := List.getElem_mem hk
        simp only [supportOrdBefore, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hmem
        exact hmem.2.1
      .var ⟨bev.fe.np + i.val, by omega⟩

/-- Local map on `supportOrdCtx g m ++ Δ` (of depth `np + (supportOrdBefore g m).length + k`). -/
private def supportOrdLocalMap (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (k : Nat) (xs : List Nat) (x : Nat) :
    Option (Var (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k)) :=
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let L := supportFinsT (syn.pubFields s c) g.val
  (xs.idxOf? x).bind fun idx =>
    if h1 : idx < bev.fe.np then
      some ⟨idx, by omega⟩
    else if h2 : idx < bev.fe.np + m then
      let i : Fin L.length := ⟨idx - bev.fe.np, by dsimp [L]; omega⟩
      let gi := supportField bev.fe g (L.get i)
      if hord : ev.isRec gi = false then
        have hlt : (supportOrdBefore P b syn bev s c g i.val).length <
            (supportOrdBefore P b syn bev s c g m).length := by
          have hs := supportOrdBefore_succ P b syn bev s c g i
          dsimp only at hs; rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
          have hmono : ∀ (a b' : Nat), a ≤ b' →
              (supportOrdBefore P b syn bev s c g a).length ≤
              (supportOrdBefore P b syn bev s c g b').length := by
            intro a b' hab
            unfold supportOrdBefore
            have hsub : ∀ {α : Type} (l : List α) (p q : α → Bool),
                (∀ z, p z = true → q z = true) → (l.filter p).length ≤ (l.filter q).length := by
              intro α l p q himp; induction l with
              | nil => simp
              | cons z zs ih =>
                cases hp : p z <;> simp only [List.filter_cons, hp]
                · cases q z <;> simp <;> omega
                · rw [himp z hp]; simp; omega
            exact hsub _ _ _ fun z hz => by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
              exact ⟨by omega, hz.2⟩
          have hle := hmono (i.val + 1) m (by dsimp [i]; omega)
          omega
        some ⟨bev.fe.np + (supportOrdBefore P b syn bev s c g i.val).length, by omega⟩
      else none
    else if h3 : idx < bev.fe.np + m + k then
      some ⟨bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + (idx - (bev.fe.np + m)), by omega⟩
    else none

private theorem supportOrdBefore_mono_len (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {a b' : Nat} (hab : a ≤ b') :
    (supportOrdBefore P b syn bev s c g a).length ≤
    (supportOrdBefore P b syn bev s c g b').length := by
  unfold supportOrdBefore
  have hsub : ∀ {α : Type} (l : List α) (p q : α → Bool),
      (∀ z, p z = true → q z = true) → (l.filter p).length ≤ (l.filter q).length := by
    intro α l p q himp; induction l with
    | nil => simp
    | cons z zs ih =>
      cases hp : p z <;> simp only [List.filter_cons, hp]
      · cases q z <;> simp <;> omega
      · rw [himp z hp]; simp; omega
  exact hsub _ _ _ fun z hz => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
    exact ⟨by omega, hz.2⟩

private theorem supportOrdBefore_getElem_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {a b' : Nat} (hab : a ≤ b') (hb : b' ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (idx : Nat) (hidx : idx < (supportOrdBefore P b syn bev s c g a).length) :
    (supportOrdBefore P b syn bev s c g a)[idx]'hidx =
      (supportOrdBefore P b syn bev s c g b')[idx]'(Nat.lt_of_lt_of_le hidx (supportOrdBefore_mono_len P b syn bev s c g hab)) := by
  induction hab with
  | refl => rfl
  | @step k hak ih =>
    have hk : k < (supportFinsT (syn.pubFields s c) g.val).length := by omega
    have happ := supportOrdBefore_append_succ P b syn bev s c g ⟨k, hk⟩
    have hidx' : idx < (supportOrdBefore P b syn bev s c g k).length :=
      Nat.lt_of_lt_of_le hidx (supportOrdBefore_mono_len P b syn bev s c g hak)
    rw [ih (Nat.le_of_succ_le hb)]
    have hget : (supportOrdBefore P b syn bev s c g (k + 1))[idx]'(Nat.lt_of_lt_of_le hidx' (supportOrdBefore_mono_len P b syn bev s c g (Nat.le_succ k))) =
        (supportOrdBefore P b syn bev s c g k)[idx]'hidx' := by
      simp only [happ, List.getElem_append_left hidx']
    exact hget.symm

private theorem supportOrdBefore_get_ordPos (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (i : Fin (supportFinsT (syn.pubFields s c) g.val).length) (him : i.val < m)
    (hord : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec
      (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get i)) = false) :
    let pos := (supportOrdBefore P b syn bev s c g i.val).length
    have hpos : pos < (supportOrdBefore P b syn bev s c g m).length := by
      have hs := supportOrdBefore_succ P b syn bev s c g i
      dsimp only at hs; rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
      have hle := supportOrdBefore_mono_len P b syn bev s c g (show i.val + 1 ≤ m by omega)
      omega
    (supportOrdBefore P b syn bev s c g m)[pos]'hpos = i := by
  intro pos hpos
  have happ := supportOrdBefore_append_succ P b syn bev s c g i
  dsimp only at happ
  have hpos1 : pos < (supportOrdBefore P b syn bev s c g (i.val + 1)).length := by
    rw [happ, hord]; simp [pos]
  have h1 : (supportOrdBefore P b syn bev s c g (i.val + 1))[pos]'hpos1 = i := by
    simp only [happ, hord, ↓reduceIte]
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  rw [← supportOrdBefore_getElem_eq P b syn bev s c g (Nat.succ_le_of_lt him) hm pos hpos1]
  exact h1

private theorem supportCollapseSubst_param (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    ∀ (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length) (q : Fin bev.fe.np),
      supportCollapseSubst P b syn bev s c hq g m hm ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ =
        .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩
  | 0, _, q => by simp [supportCollapseSubst]
  | m + 1, hm, q => by
    have hqlt : q.val < bev.fe.np + m := Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)
    let i : Fin (supportFinsT (syn.pubFields s c) g.val).length := ⟨m, hm⟩
    let gi := supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get i)
    cases hExit : (bev.supported s c hq gi).exit with
    | ordinary O hconv =>
      have hord : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec gi = false := by
        have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
      have hs := supportOrdBefore_succ P b syn bev s c g i
      dsimp only at hs; rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
      rw [supportCollapseSubst_succ_eq_ord P b syn bev s c hq g m hm O hconv hExit (by dsimp [i] at hs; omega) (by dsimp [i] at hs; omega)]
      simp only [hqlt, ↓reduceDIte, supportCollapseSubst_param P b syn bev s c hq g m (Nat.le_of_succ_le hm) q, Expr.rename.var]; rfl
    | recursive arity Δ t κ hΔ hconv =>
      have hrec : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec gi = true := by
        have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
      have hs := supportOrdBefore_succ P b syn bev s c g i
      dsimp only at hs; rw [hrec] at hs; simp only [↓reduceIte, Nat.add_zero] at hs
      rw [supportCollapseSubst_succ_eq_rec P b syn bev s c hq g m hm arity Δ t κ hΔ hconv hExit (by dsimp [i] at hs; omega)]
      simp only [hqlt, ↓reduceDIte, supportCollapseSubst_param P b syn bev s c hq g m (Nat.le_of_succ_le hm) q, Expr.rename.var]; rfl

private theorem supportCollapseSubst_ordField (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    ∀ (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length)
      (i : Fin (supportFinsT (syn.pubFields s c) g.val).length) (him : i.val < m)
      (hord : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec
        (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get i)) = false),
      supportCollapseSubst P b syn bev s c hq g m hm ⟨bev.fe.np + i.val, by omega⟩ =
        .var ⟨bev.fe.np + (supportOrdBefore P b syn bev s c g i.val).length, by
          have hs := supportOrdBefore_succ P b syn bev s c g i
          dsimp only at hs; rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
          have hle := supportOrdBefore_mono_len P b syn bev s c g (show i.val + 1 ≤ m by omega)
          omega⟩
  | 0, _, _, him, _ => absurd him (Nat.not_lt_zero _)
  | m + 1, hm, i, him, hord => by
    let im : Fin (supportFinsT (syn.pubFields s c) g.val).length := ⟨m, hm⟩
    let gm := supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get im)
    by_cases hlt : i.val < m
    · have hv : bev.fe.np + i.val < bev.fe.np + m := by omega
      cases hExit : (bev.supported s c hq gm).exit with
      | ordinary O hconv =>
        have hordM : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec gm = false := by
          have h := support_isRec_iff_exit_rec P b syn bev s c hq gm; rw [hExit] at h; exact h
        have hs := supportOrdBefore_succ P b syn bev s c g im
        dsimp only at hs; rw [hordM] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        rw [supportCollapseSubst_succ_eq_ord P b syn bev s c hq g m hm O hconv hExit (by dsimp [im] at hs; omega) (by dsimp [im] at hs; omega)]
        simp only [hv, ↓reduceDIte, supportCollapseSubst_ordField P b syn bev s c hq g m (Nat.le_of_succ_le hm) i hlt hord, Expr.rename.var]; rfl
      | recursive arity Δ t κ hΔ hconv =>
        have hrecM : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec gm = true := by
          have h := support_isRec_iff_exit_rec P b syn bev s c hq gm; rw [hExit] at h; exact h
        have hs := supportOrdBefore_succ P b syn bev s c g im
        dsimp only at hs; rw [hrecM] at hs; simp only [↓reduceIte, Nat.add_zero] at hs
        rw [supportCollapseSubst_succ_eq_rec P b syn bev s c hq g m hm arity Δ t κ hΔ hconv hExit (by dsimp [im] at hs; omega)]
        simp only [hv, ↓reduceDIte, supportCollapseSubst_ordField P b syn bev s c hq g m (Nat.le_of_succ_le hm) i hlt hord, Expr.rename.var]; rfl
    · have him_eq : i.val = m := by omega
      have hv : ¬ (bev.fe.np + i.val < bev.fe.np + m) := by omega
      have hiEq : i = ⟨m, hm⟩ := Fin.ext him_eq
      subst hiEq
      cases hExit : (bev.supported s c hq gm).exit with
      | ordinary O hconv =>
        have hs := supportOrdBefore_succ P b syn bev s c g im
        dsimp only at hs; rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        rw [supportCollapseSubst_succ_eq_ord P b syn bev s c hq g m hm O hconv hExit (by dsimp [im] at hs; omega) (by dsimp [im] at hs; omega)]
        simp
      | recursive arity Δ t κ hΔ hconv =>
        have hrec : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec gm = true := by
          have h := support_isRec_iff_exit_rec P b syn bev s c hq gm; rw [hExit] at h; exact h
        rw [hrec] at hord; cases hord

private def supportFieldIds {P : Pred} (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) : List Nat :=
  let j := Fin.castAdd syn.registry.length s
  let cExp := c.cast (bev.dims_prim_ctors s)
  ((supportFinsT (syn.pubFields s c) g.val).take m).map fun x =>
    ((syn.fields j cExp)[x.val]'(by have := bev.dims_ctor j cExp; have := x.isLt; have := g.isLt; dsimp only [j, cExp] at *; omega)).1

private theorem supportOrdLocalMap_spec (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (k : Nat) (extra : List Nat) (t : OpenTerm)
    (bound : Nat) (hbound : ∀ i : Fin (supportFinsT (syn.pubFields s c) g.val).length, i.val < m →
      ((supportFinsT (syn.pubFields s c) g.val).get i).val < bound)
    (hIndep : ∀ y ∈ recIdsBeforeT (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)))
      (syn.exits (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))) bound,
      t.freeIn y = false) :
    let xs := syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g m ++ extra
    (OpenTerm.close bev.priv t).FreeOK (fun x =>
      ∀ v₁, localMapT xs (bev.fe.np + m + k) x = some v₁ →
        ∃ v₂, supportOrdLocalMap P b syn bev s c g m hm k xs x = some v₂ ∧
          (supportCollapseSubst P b syn bev s c hq g m hm).liftN k v₁ = .var v₂) ∧
    (∀ x v₁ v₂, localMapT xs (bev.fe.np + m + k) x = some v₁ →
      supportOrdLocalMap P b syn bev s c g m hm k xs x = some v₂ →
      (Expr.var v₁ : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + m + k)) =
        (toSupportPrefix P b syn bev s c g m hm).liftN k v₂) := by
  intro xs
  let j := Fin.castAdd syn.registry.length s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let L := supportFinsT (syn.pubFields s c) g.val
  have hnp : (syn.P.map Prod.fst).length = bev.fe.np := by
    have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp [h1, bev.np_eq]
  have hmlen : (supportFieldIds (P := P) b syn bev s c g m).length = m := by
    simp [supportFieldIds, hm]
  have hExitMatch : ∀ (g' : Fin ev.nf),
      ev.isRec g' = true →
      ∃ t' idx', syn.exits j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩ = .recursive t' idx' := by
    intro g' hrec
    have hex := bev.reads.2.2.1 j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩
    dsimp only at hex
    cases hs : syn.exits j cExp ⟨g'.val, by rw [← bev.dims_ctor]; exact g'.isLt⟩ with
    | ordinary =>
      rw [hs] at hex
      cases he : ev.exit g' with
      | ordinary _ _ => simp [CtorEv.isRec, he] at hrec
      | recursive _ _ _ _ _ _ => simp [ev, he] at hex
    | recursive t' idx' => exact ⟨t', idx', rfl⟩
  refine ⟨openTerm_close_freeOK bev.priv ?_, ?_⟩
  · intro x hfx v₁ hloc
    unfold localMapT at hloc
    cases hidx : xs.idxOf? x with
    | none => rw [hidx] at hloc; cases hloc
    | some idx =>
      simp only [hidx] at hloc
      split at hloc
      · next hlt =>
        cases hloc
        by_cases h1 : idx < bev.fe.np
        · refine ⟨⟨idx, by omega⟩, by simp [supportOrdLocalMap, hidx, h1], ?_⟩
          have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) = (⟨idx, by omega⟩ : Var (bev.fe.np + m)).castAdd k := Fin.ext rfl
          rw [hv1, subst_liftN_castAdd_rename, supportCollapseSubst_param P b syn bev s c hq g m hm ⟨idx, h1⟩]
          rfl
        · by_cases h2 : idx < bev.fe.np + m
          · let i : Fin L.length := ⟨idx - bev.fe.np, by dsimp [L]; omega⟩
            let gi := supportField bev.fe g (L.get i)
            have hord : ev.isRec gi = false := by
              by_contra hne
              have hrec : ev.isRec gi = true := Bool.eq_true_of_not_eq_false hne
              obtain ⟨t', idx', hex⟩ := hExitMatch gi hrec
              have hltXs : idx < xs.length := (List.idxOf?_eq_some_iff.mp hidx).1
              have hxEq : xs[idx]'hltXs = x := (List.idxOf?_eq_some_iff.mp hidx).2.1
              have hgiLt : gi.val < (syn.fields j cExp).length := by rw [← bev.dims_ctor]; exact gi.isLt
              have hxsGet : xs[idx]'hltXs = ((syn.fields j cExp)[gi.val]'hgiLt).1 := by
                have hlen1 : idx < (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g m).length := by
                  simp only [List.length_append, hnp, hmlen]; omega
                dsimp only [xs]
                rw [List.getElem_append_left hlen1, List.getElem_append_right (by omega)]
                simp [supportFieldIds, hnp, gi, supportField, i, L, j, cExp]
              have hxF : x = ((syn.fields j cExp)[gi.val]'hgiLt).1 := by rw [← hxEq, hxsGet]
              have hxMem : x ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) bound := by
                unfold recIdsBeforeT
                rw [List.mem_filterMap]
                refine ⟨⟨gi.val, hgiLt⟩, List.mem_finRange _, ?_⟩
                have hgBound : gi.val < bound := hbound i (by dsimp [i]; omega)
                simp [hgBound, hex, hxF]
              have hfFalse := hIndep x hxMem
              rw [hfx] at hfFalse; cases hfFalse
            have hposLt : (supportOrdBefore P b syn bev s c g i.val).length <
                (supportOrdBefore P b syn bev s c g m).length := by
              have hs := supportOrdBefore_succ P b syn bev s c g i
              dsimp only at hs; rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
              have hle := supportOrdBefore_mono_len P b syn bev s c g (show i.val + 1 ≤ m by dsimp [i]; omega)
              omega
            have hord' : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec
                (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val)[idx - bev.fe.np]'(by omega))) = false := by
              simpa [i, gi, L, ev, j, cExp] using hord
            refine ⟨⟨bev.fe.np + (supportOrdBefore P b syn bev s c g i.val).length, by omega⟩,
              by simp [supportOrdLocalMap, hidx, h1, h2, i, hord'], ?_⟩
            have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) =
                (⟨bev.fe.np + i.val, by dsimp [i]; omega⟩ : Var (bev.fe.np + m)).castAdd k :=
              Fin.ext (by dsimp [i]; omega)
            rw [hv1, subst_liftN_castAdd_rename,
              supportCollapseSubst_ordField P b syn bev s c hq g m hm i (by dsimp [i]; omega) hord]
            rfl
          · refine ⟨⟨bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + (idx - (bev.fe.np + m)), by omega⟩,
              by simp [supportOrdLocalMap, hidx, h1, h2, hlt], ?_⟩
            have hv1 : (⟨idx, hlt⟩ : Var (bev.fe.np + m + k)) =
                Fin.natAdd (bev.fe.np + m) ⟨idx - (bev.fe.np + m), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hv1, Subst.liftN_var]; rfl
      · cases hloc
  · intro x v₁ v₂ hloc hord
    unfold localMapT at hloc; unfold supportOrdLocalMap at hord
    cases hidx : xs.idxOf? x with
    | none => rw [hidx] at hloc; cases hloc
    | some idx =>
      simp only [hidx, Option.bind_some] at hloc hord
      split at hloc
      · next hlt =>
        cases hloc
        by_cases h1 : idx < bev.fe.np
        · simp only [h1, ↓reduceDIte, Option.some.injEq] at hord
          subst hord
          have hv2 : (⟨idx, by omega⟩ : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k)) =
              (⟨idx, by omega⟩ : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length)).castAdd k := Fin.ext rfl
          rw [hv2, subst_liftN_castAdd_rename]
          simp only [toSupportPrefix, h1, ↓reduceDIte, Expr.rename.var]; rfl
        · by_cases h2 : idx < bev.fe.np + m
          · simp only [h1, h2, ↓reduceDIte] at hord
            split at hord
            · rename_i hordI
              simp only [Option.some.injEq] at hord; subst hord
              let i : Fin L.length := ⟨idx - bev.fe.np, by dsimp [L]; omega⟩
              have hposLtI : (supportOrdBefore P b syn bev s c g i.val).length <
                  (supportOrdBefore P b syn bev s c g m).length := by
                have hs := supportOrdBefore_succ P b syn bev s c g i
                dsimp only at hs; rw [hordI] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
                have hle := supportOrdBefore_mono_len P b syn bev s c g (show i.val + 1 ≤ m by dsimp [i]; omega)
                omega
              have hv2 : (⟨bev.fe.np + (supportOrdBefore P b syn bev s c g i.val).length, by omega⟩ :
                  Var (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k)) =
                  (⟨bev.fe.np + (supportOrdBefore P b syn bev s c g i.val).length, by omega⟩ :
                    Var (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length)).castAdd k := Fin.ext rfl
              rw [hv2, subst_liftN_castAdd_rename]
              have hnotp : ¬ (bev.fe.np + (supportOrdBefore P b syn bev s c g i.val).length < bev.fe.np) := by omega
              simp only [toSupportPrefix, hnotp, ↓reduceDIte, Nat.add_sub_cancel_left, Expr.rename.var]
              have hget := supportOrdBefore_get_ordPos P b syn bev s c g m hm i (by dsimp [i]; omega) hordI
              apply congrArg Expr.var; apply Fin.ext
              change idx = bev.fe.np + ((supportOrdBefore P b syn bev s c g m)[(supportOrdBefore P b syn bev s c g i.val).length]'_).val
              rw [hget]; dsimp [i]; omega
            · cases hord
          · simp only [h1, h2, hlt, ↓reduceDIte, Option.some.injEq] at hord
            subst hord
            have hv2 : (⟨bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + (idx - (bev.fe.np + m)), by omega⟩ :
                Var (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + k)) =
                Fin.natAdd (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length) ⟨idx - (bev.fe.np + m), by omega⟩ :=
              Fin.ext (by simp)
            rw [hv2, Subst.liftN_var]
            apply congrArg Expr.var; apply Fin.ext; simp; omega
      · cases hloc

/-- Prefix thinning `Ren (np + m) (np + bound)` sending parameters to themselves and support
position `k < m` to `(L[k]).val < bound`. -/
private def supportInclPrefix (np g m bound : Nat) (L : List (Fin g)) (hm : m ≤ L.length)
    (hbound : ∀ i : Fin L.length, i.val < m → (L.get i).val < bound) :
    Ren (np + m) (np + bound) :=
  fun v =>
    if hv : v.val < np then ⟨v.val, by omega⟩
    else ⟨np + (L[v.val - np]'(by have := v.isLt; omega)).val,
      by have h1 := hbound ⟨v.val - np, by have := v.isLt; omega⟩ (by have := v.isLt; dsimp; omega)
         simp only [List.get_eq_getElem] at h1; omega⟩

private theorem supportInclPrefix_strictMono (np g m bound : Nat) (L : List (Fin g)) (hm : m ≤ L.length)
    (hbound : ∀ i : Fin L.length, i.val < m → (L.get i).val < bound)
    (hmono : ∀ (i j : Fin L.length), i < j → (L.get i).val < (L.get j).val) :
    ∀ v₁ v₂ : Var (np + m), v₁ < v₂ →
      supportInclPrefix np g m bound L hm hbound v₁ < supportInclPrefix np g m bound L hm hbound v₂ := by
  intro v₁ v₂ hlt
  have hltVal : v₁.val < v₂.val := hlt
  by_cases h1 : v₁.val < np <;> by_cases h2 : v₂.val < np
  · simp [supportInclPrefix, h1, h2]; exact hlt
  · simp [supportInclPrefix, h1, h2]; omega
  · omega
  · simp only [supportInclPrefix, h1, h2, ↓reduceDIte]
    have hlt' : (⟨v₁.val - np, by have := v₁.isLt; omega⟩ : Fin L.length) <
        ⟨v₂.val - np, by have := v₂.isLt; omega⟩ := by change v₁.val - np < v₂.val - np; omega
    have h2' := hmono _ _ hlt'
    simp only [List.get_eq_getElem] at h2'
    change np + (L[v₁.val - np]'(by have := v₁.isLt; omega)).val <
      np + (L[v₂.val - np]'(by have := v₂.isLt; omega)).val
    omega

private theorem supportInclPrefix_inj (np g m bound : Nat) (L : List (Fin g)) (hm : m ≤ L.length)
    (hbound : ∀ i : Fin L.length, i.val < m → (L.get i).val < bound)
    (hmono : ∀ (i j : Fin L.length), i < j → (L.get i).val < (L.get j).val) :
    Function.Injective (supportInclPrefix np g m bound L hm hbound) := by
  intro v₁ v₂ heq
  rcases Nat.lt_trichotomy v₁.val v₂.val with h | h | h
  · exact absurd heq (ne_of_lt (supportInclPrefix_strictMono np g m bound L hm hbound hmono v₁ v₂ h))
  · exact Fin.ext h
  · exact absurd heq.symm (ne_of_lt (supportInclPrefix_strictMono np g m bound L hm hbound hmono v₂ v₁ h))

private theorem localMapT_eq_some_iff (xs : List Nat) (n : Nat) (hn : xs.length = n) (hnd : xs.Nodup)
    (x : Nat) (v : Var n) :
    localMapT xs n x = some v ↔ xs[v.val]'(by omega) = x := by
  unfold localMapT
  constructor
  · intro h
    cases hidx : xs.idxOf? x with
    | none => rw [hidx] at h; cases h
    | some idx =>
      simp only [hidx] at h
      split at h
      · cases h; exact (List.idxOf?_eq_some_iff.mp hidx).2.1
      · cases h
  · intro h
    have hidx : xs.idxOf? x = some v.val := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨by omega, h, fun j hj => ?_⟩
      intro heq
      have h1 : (fun i : Fin xs.length => xs[i.val]) ⟨j, by omega⟩ = (fun i : Fin xs.length => xs[i.val]) ⟨v.val, by omega⟩ :=
        heq.trans h.symm
      have h2 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) h1)
      dsimp only at h2; omega
    simp [hidx, v.isLt]

private theorem ren_liftN_val {n1 n2 : Nat} (ρ : Ren n1 n2) :
    ∀ (d : Nat) (w : Var (n1 + d)),
      (ρ.liftN d w).val = if hw : w.val < n1 then (ρ ⟨w.val, hw⟩).val else n2 + (w.val - n1)
  | 0, w => by change (ρ w).val = _; simp
  | d + 1, w => by
    cases w using Fin.lastCases with
    | last =>
      change ((ρ.liftN d).lift (Fin.last (n1 + d))).val = _
      rw [Ren.lift_last]; simp
    | cast w =>
      change ((ρ.liftN d).lift w.castSucc).val = _
      rw [Ren.lift_castSucc, Fin.val_castSucc, ren_liftN_val ρ d w]
      by_cases hw : w.val < n1 <;> simp [hw]

private theorem supportInclPrefix_elemEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (bound : Nat) (hboundLe : bound ≤ (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hbound : ∀ i : Fin (supportFinsT (syn.pubFields s c) g.val).length, i.val < m →
      ((supportFinsT (syn.pubFields s c) g.val).get i).val < bound)
    (extra : List Nat) (k : Nat) :
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let L := supportFinsT (syn.pubFields s c) g.val
    let incl := (supportInclPrefix bev.fe.np g.val m bound L hm hbound).liftN k
    let xs₁ := syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g m ++ extra
    let xs₂ := syn.P.map Prod.fst ++ ((syn.fields j cExp).take bound).map Prod.fst ++ extra
    ∀ (v₁ : Var (bev.fe.np + m + k)) (h1 : v₁.val < xs₁.length) (h2 : (incl v₁).val < xs₂.length),
      xs₁[v₁.val]'h1 = xs₂[(incl v₁).val]'h2 := by
  intro j cExp L incl xs₁ xs₂ v₁ h1 h2
  have hnp : (syn.P.map Prod.fst).length = bev.fe.np := by
    have h := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp [h, bev.np_eq]
  have hmlen : (supportFieldIds (P := P) b syn bev s c g m).length = m := by simp [supportFieldIds, hm]
  have hfl : bound ≤ (syn.fields j cExp).length := by rw [← bev.dims_ctor j cExp]; exact hboundLe
  have hincV := ren_liftN_val (supportInclPrefix bev.fe.np g.val m bound L hm hbound) k v₁
  by_cases hp : v₁.val < bev.fe.np
  · have hltM : v₁.val < bev.fe.np + m := by omega
    have hv2 : (incl v₁).val = v₁.val := by rw [hincV]; simp [hltM, supportInclPrefix, hp]
    simp only [xs₁, xs₂, hv2]
    rw [List.getElem_append_left (by simp [hnp]; omega), List.getElem_append_left (by simp [hnp]; omega),
      List.getElem_append_left (by simp [hnp]; omega), List.getElem_append_left (by simp [hnp]; omega)]
  · by_cases hm' : v₁.val < bev.fe.np + m
    · have hv2 : (incl v₁).val = bev.fe.np + (L[v₁.val - bev.fe.np]'(by dsimp [L]; omega)).val := by
        rw [hincV]; simp [hm', supportInclPrefix, hp]
      have hltB : (L[v₁.val - bev.fe.np]'(by dsimp [L]; omega)).val < bound := by
        have hb := hbound ⟨v₁.val - bev.fe.np, by dsimp [L]; omega⟩ (by dsimp; omega)
        simpa [List.get_eq_getElem] using hb
      simp only [xs₁, xs₂, hv2]
      rw [List.getElem_append_left (by simp [hnp, hmlen]; omega),
        List.getElem_append_right (by simp [hnp]; omega),
        List.getElem_append_left (by simp [hnp, List.length_take, Nat.min_eq_left hfl]; omega),
        List.getElem_append_right (by simp [hnp])]
      simp [supportFieldIds, hnp, L, j, cExp]
    · have hv2 : (incl v₁).val = bev.fe.np + bound + (v₁.val - (bev.fe.np + m)) := by
        rw [hincV]; simp [hm']
      simp only [xs₁, xs₂, hv2]
      rw [List.getElem_append_right (by simp [hnp, hmlen]; omega),
        List.getElem_append_right (by simp [hnp, List.length_take, Nat.min_eq_left hfl])]
      simp [hnp, hmlen, List.length_take, Nat.min_eq_left hfl]

private theorem supportInclPrefix_localMapT (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (bound : Nat) (hboundLe : bound ≤ (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hbound : ∀ i : Fin (supportFinsT (syn.pubFields s c) g.val).length, i.val < m →
      ((supportFinsT (syn.pubFields s c) g.val).get i).val < bound)
    (extra : List Nat) (k : Nat) (hk : extra.length = k)
    (hNd2 : (syn.P.map Prod.fst ++ ((syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).take bound).map Prod.fst ++ extra).Nodup) :
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let L := supportFinsT (syn.pubFields s c) g.val
    let incl := (supportInclPrefix bev.fe.np g.val m bound L hm hbound).liftN k
    let φ₁ := localMapT (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g m ++ extra) (bev.fe.np + m + k)
    let φ₂ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take bound).map Prod.fst ++ extra) (bev.fe.np + bound + k)
    (∀ x v₁ v₂, φ₁ x = some v₁ → φ₂ x = some v₂ → incl v₁ = v₂) ∧
    (∀ x v₁ v₂, φ₂ x = some v₂ → incl v₁ = v₂ → φ₁ x = some v₁) := by
  intro j cExp L incl φ₁ φ₂
  have hnp : (syn.P.map Prod.fst).length = bev.fe.np := by
    have h1 := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; simp [h1, bev.np_eq]
  have hmlen : (supportFieldIds (P := P) b syn bev s c g m).length = m := by
    simp [supportFieldIds, hm]
  have hMonoL : ∀ (i₁ i₂ : Fin L.length), i₁ < i₂ → (L.get i₁).val < (L.get i₂).val :=
    supportFinsT_strictMono (syn.pubFields s c) g.val
  let xs₁ := syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g m ++ extra
  let xs₂ := syn.P.map Prod.fst ++ ((syn.fields j cExp).take bound).map Prod.fst ++ extra
  have hlen1 : xs₁.length = bev.fe.np + m + k := by simp [xs₁, hnp, hmlen, hk]; omega
  have hlen2 : xs₂.length = bev.fe.np + bound + k := by
    have hfl : bound ≤ (syn.fields j cExp).length := by rw [← bev.dims_ctor j cExp]; exact hboundLe
    simp [xs₂, hnp, hk, List.length_take, Nat.min_eq_left hfl]; omega
  have hElemEq := supportInclPrefix_elemEq P b syn bev hlay s c g m hm bound hboundLe hbound extra k
  have hInclInj : Function.Injective incl := by
    have hliftInj : ∀ {n1 n2 : Nat} {ρ : Ren n1 n2}, Function.Injective ρ → ∀ d, Function.Injective (ρ.liftN d) := by
      intro n1 n2 ρ hρ d; induction d with
      | zero => exact hρ
      | succ d ih => exact ren_lift_inj ih
    exact hliftInj (supportInclPrefix_inj bev.fe.np g.val m bound L hm hbound hMonoL) k
  have hNd1 : xs₁.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i₁ i₂ heq
    have heq2 : (fun i : Fin xs₂.length => xs₂[i.val]) ⟨(incl ⟨i₁.val, by omega⟩).val, by have := (incl ⟨i₁.val, by omega⟩).isLt; omega⟩ =
        (fun i : Fin xs₂.length => xs₂[i.val]) ⟨(incl ⟨i₂.val, by omega⟩).val, by have := (incl ⟨i₂.val, by omega⟩).isLt; omega⟩ := by
      dsimp only
      rw [← hElemEq ⟨i₁.val, by omega⟩ _ _, ← hElemEq ⟨i₂.val, by omega⟩ _ _]; exact heq
    have hvEq := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNd2) heq2)
    have hfin := hInclInj (Fin.ext hvEq)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  refine ⟨fun x v₁ v₂ h1 h2 => ?_, fun x v₁ v₂ h2 heq => ?_⟩
  · have hx1 := (localMapT_eq_some_iff xs₁ _ hlen1 hNd1 x v₁).mp h1
    have hx2 := (localMapT_eq_some_iff xs₂ _ hlen2 hNd2 x v₂).mp h2
    have hEq : (fun i : Fin xs₂.length => xs₂[i.val]) ⟨(incl v₁).val, by have := (incl v₁).isLt; omega⟩ =
        (fun i : Fin xs₂.length => xs₂[i.val]) ⟨v₂.val, by omega⟩ :=
      (hElemEq v₁ _ _).symm.trans (hx1.trans hx2.symm)
    exact Fin.ext (by simpa using congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hNd2) hEq))
  · subst heq
    have hx2 := (localMapT_eq_some_iff xs₂ _ hlen2 hNd2 x (incl v₁)).mp h2
    exact (localMapT_eq_some_iff xs₁ _ hlen1 hNd1 x v₁).mpr ((hElemEq v₁ _ _).trans hx2)

private theorem ordValAux_of_exitRenames {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (fe : FormerEv E₀ ℓ₀ (p + r)) {j : Fin (p + r)} (ev : CtorEv fe j)
    (g : Fin ev.nf) (hord : ev.isRec g = false)
    {n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ 0 (fe.np + n)}
    {D O : Expr (famAxSigs ζ₀ ℓ₀ (p + r)) ℓ₀ (fe.np + n)}
    {hconv : fe.expEnv[Γ] ⊢ D ≡ O : .sort (ev.u g)}
    {ρ : Ren (fe.np + n) (fe.np + g.val)}
    (h : ExitRenames fe ρ (.ordinary O hconv) (ev.exit g)) :
    O.subst (Ren.toSubst ρ) = ev.ordValAux g hord := by
  unfold CtorEv.ordValAux
  split
  · rename_i O' hconv' he
    rw [he] at h
    exact h
  · rename_i he
    rw [he] at h
    exact False.elim h

private theorem ordValAux_exit {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat}
    (fe : FormerEv E₀ ℓ₀ (p + r)) {j : Fin (p + r)} (ev : CtorEv fe j)
    (g : Fin ev.nf) (hord : ev.isRec g = false) :
    ∃ hconv, ev.exit g = .ordinary (ev.ordValAux g hord) hconv := by
  unfold CtorEv.ordValAux
  split
  · rename_i O hconv he
    exact ⟨hconv, he⟩
  · rename_i he
    have htrue : ev.isRec g = true := by simp only [CtorEv.isRec, he]
    rw [hord] at htrue
    cases htrue

private theorem supportInclPrefix_val (np g m bound : Nat) (L : List (Fin g)) (hm : m ≤ L.length)
    (hbound : ∀ i : Fin L.length, i.val < m → (L.get i).val < bound) (v : Var (np + m)) :
    (supportInclPrefix np g m bound L hm hbound v).val = (supportThin L m hm v).val := by
  by_cases hv : v.val < np <;> simp only [supportInclPrefix, supportThin, hv, ↓reduceDIte]

private abbrev SupportOrdPhase (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length) : Prop :=
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let p := b.types.length
    let r := syn.registry.length
    let sv := bev.support s c hq
    let inc := bev.inc s c hq
    E₁[extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m hm)] ⊢
      toSupportPrefix P b syn bev s c g m hm ⊣
      (supportOrdCtx P b syn bev s c hq g m hm).map stepSig

private theorem supportOrdStage_wf (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let sv := bev.support s c hq
    let inc := bev.inc s c hq
    E₁[extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m hm)] ⊢ ok := by
  intro I E₁ p r sv inc
  have hΓfull := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
  have htele := (teleWF_append_inv0 (ctxWF_to_teleWF hΓfull)).2
  have hExpWF := (teleWF_teleTake htele m hm).appendCtxWF (paramsUp_exp_wf bev.fe)
  exact extMap_ctxWF P b syn bev hlay hExpWF

private theorem support_ordPhase_zero (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hm : 0 ≤ (supportFinsT (syn.pubFields s c) g.val).length) :
    SupportOrdPhase (P := P) b syn bev s c hq g 0 hm := by
  unfold SupportOrdPhase
  intro I E₁ stepSig p r sv inc
  have hL : extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) 0 hm) =
      bev.fe.params.map stepSig := by
    rw [teleTake_zero, Tele.append_nil, extMapCtx, FormerEv.paramsUp, axMapCtx_of_prefix]
  have hR : (supportOrdCtx P b syn bev s c hq g 0 hm).map stepSig =
      (bev.fe.params.map stepSig).castEnd (by simp [supportOrdBefore_zero]) := by
    unfold supportOrdCtx
    have hmapCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ syn.universes.length 0 n₁),
        Ctx.map stepSig (G.castEnd hn) = (Ctx.map stepSig G).castEnd hn := by
      intro _ _ hn _; subst hn; rfl
    exact hmapCast _ bev.fe.params
  have hwf0 : E₁[extMapCtx P b syn bev
      (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) 0 hm)] ⊢ ok :=
    supportOrdStage_wf P b syn bev hlay s c hq g 0 hm
  rw [hL] at hwf0 ⊢; rw [hR]
  intro v
  have hvp : v.val < bev.fe.np := by have := v.isLt; simp [supportOrdBefore_zero] at this; omega
  have hvEq : toSupportPrefix P b syn bev s c g 0 hm v = .var ⟨v.val, by omega⟩ := by
    simp [toSupportPrefix, hvp]
  have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
      Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
    intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
  rw [hvEq, hgetCast, Expr.rename_subst]
  have hpre : Subst.precomp (toSupportPrefix P b syn bev s c g 0 hm) (Fin.cast (by simp [supportOrdBefore_zero])) = Subst.id := by
    funext u; simp [Subst.precomp, toSupportPrefix, Subst.id]
  rw [hpre, Expr.subst_id]
  exact hwf0.var ⟨v.val, hvp⟩

private theorem support_ordPhase_reads (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m + 1 ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    :
    let p := b.types.length
    let r := syn.registry.length
    let sv := bev.support s c hq
    let inc := bev.inc s c hq
    let j := Fin.castAdd r s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    let L := supportFinsT (syn.pubFields s c) g.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g (L.get i)
    let st := bev.supported s c hq gi
    let incI := inc g i
    let Γ_m := bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m (Nat.le_of_succ_le hm)
    ∀ (O : Expr (famAxSigs P.ζ syn.universes.length (p + r))
        syn.universes.length (bev.fe.np + (supportFinsT (syn.pubFields s c) gi.val).length))
      (hconv : bev.fe.expEnv[bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc gi] ⊢
        (sv gi).dom ≡ O : .sort (ev.u gi)),
      st.exit = .ordinary O hconv → ev.isRec gi = false →
      let tO : OpenTerm := OpenTermH.bindRaw false
        (syn.args j cExp ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩)
        (syn.tails j cExp ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩)
      syn.exits j cExp ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩ = .ordinary ∧
      Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (Γ_m ++ (.nil : Ctx (famAxSigs P.ζ syn.universes.length (p + r)) syn.universes.length (bev.fe.np + m) (bev.fe.np + m))))
      (localMapT (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g m) (bev.fe.np + m))
      (OpenTerm.close bev.priv tO) (O.subst (Ren.toSubst incI)) := by
  intro p r sv inc j cExp ev L i gi st incI Γ_m O hconv hExit hord tO
  have hEnvExp : EnvWF bev.fe.expEnv := bev.fe.expEnv_envWF P.wf
  have hMonoL : ∀ (i₁ i₂ : Fin L.length), i₁ < i₂ → (L.get i₁).val < (L.get i₂).val :=
    supportFinsT_strictMono (syn.pubFields s c) g.val
  have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
  have hNdFull : (syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst ++ []).Nodup := by
    simpa using hOpen.2.2.2.2.1
  have hIncSub := support_inc_substWF P b syn bev hlay s c hq g i
  have hconv_inc : bev.fe.expEnv[Γ_m] ⊢ (sv gi).dom.subst (Ren.toSubst incI) ≡ O.subst (Ren.toSubst incI) : .sort (ev.u gi) :=
    hconv.substitution hIncSub
  -- Obtain `Reads` of `O.subst (Ren.toSubst incI)` in `fe.expEnv[Γ_m]` via `reads_unrename`!
  have hboundI : ∀ i' : Fin L.length, i'.val < m → (L.get i').val < gi.val := fun i' hi' =>
    hMonoL i' i hi'
  let inclI := supportInclPrefix bev.fe.np g.val m gi.val L (Nat.le_of_succ_le hm) hboundI
  have hrenEq : (O.subst (Ren.toSubst incI)).rename inclI = ev.ordValAux gi hord := by
    have hren := st.exit_ren; rw [hExit] at hren
    rw [← ordValAux_of_exitRenames bev.fe ev gi hord hren, Expr.subst_rename]
    congr 1
    funext u
    exact congrArg Expr.var (Fin.ext
      ((supportInclPrefix_val bev.fe.np g.val m gi.val L _ hboundI (incI u)).trans
        (bev.inc_eq s c hq g i u)))
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩
  have hExRead := bev.reads.2.2.1 j cExp ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩
  dsimp only at hExRead
  obtain ⟨hOrdConv, hOrdExit⟩ := ordValAux_exit bev.fe ev gi hord
  have hOrdExit' : (bev.ctor j cExp).exit ⟨gi.val, gi.isLt⟩ = .ordinary (ev.ordValAux gi hord) hOrdConv := hOrdExit
  have hsOrd : syn.exits j cExp ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩ = .ordinary := by
    cases hs : syn.exits j cExp ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩ with
    | ordinary => rfl
    | recursive _ _ =>
      rw [hs, hOrdExit'] at hExRead
      exact False.elim hExRead
  rw [hsOrd] at hExRead
  have hRdFull : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (bev.fe.paramsUp (p + r) ++ teleTake ev.Φ gi.val gi.isLt.le))
      (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take gi.val).map Prod.fst) (bev.fe.np + gi.val))
      (OpenTerm.close bev.priv tO) ((O.subst (Ren.toSubst incI)).rename inclI) := by
    rw [hrenEq]
    rw [hOrdExit'] at hExRead
    exact hExRead.1
  have ⟨hArgsCl, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp
    ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩
  have htO_cl : (OpenTerm.close bev.priv tO).ClosedAt 0 :=
    openTerm_close_closedAt bev.priv (openTerm_closedAt_bindRaw hArgsCl hTailCl)
  have hΓm_exp_wf : bev.fe.expEnv[Γ_m] ⊢ ok := by
    have hΓfull := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
    have htele := (teleWF_append_inv0 (ctxWF_to_teleWF hΓfull)).2
    exact (teleWF_teleTake htele m (Nat.le_of_succ_le hm)).appendCtxWF (paramsUp_exp_wf bev.fe)
  have hNdBound : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take gi.val).map Prod.fst ++ []).Nodup :=
    hNdFull.sublist (List.Sublist.append (List.Sublist.append (List.Sublist.refl _) ((List.take_sublist gi.val _).map _)) (List.Sublist.refl _))
  have ⟨hφ1, hφ2⟩ := supportInclPrefix_localMapT P b syn bev hlay s c g m (Nat.le_of_succ_le hm)
    gi.val gi.isLt.le hboundI ([] : List Nat) 0 rfl hNdBound
  have hRdM : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (Γ_m ++ (.nil : Ctx (famAxSigs P.ζ syn.universes.length (p + r)) syn.universes.length (bev.fe.np + m) (bev.fe.np + m))))
      (localMapT (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g m) (bev.fe.np + m))
      (OpenTerm.close bev.priv tO) (O.subst (Ren.toSubst incI)) := by
    rw [Tele.append_nil]
    exact reads_unrename hEnvExp
      (supportInclPrefix_inj bev.fe.np g.val m gi.val L (Nat.le_of_succ_le hm) hboundI hMonoL)
      (Nat.zero_le _)
      (by rw [localTele_ofCtx_toCtx]; exact hΓm_exp_wf)
      (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hconv_inc.right)
      (term_toOpen_closedAt htO_cl)
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
      (fun x v₁ v₂ h1 h2 => hφ1 x v₁ v₂ (by simpa [List.append_nil] using h1) (by simpa [List.append_nil] using h2))
      (fun x v₁ v₂ h2 heq => by simpa [List.append_nil] using hφ2 x v₁ v₂ (by simpa [List.append_nil] using h2) heq)
      hRdFull
  exact ⟨hsOrd, hRdM⟩

private theorem support_ordPhase_conv (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m + 1 ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (hSubM : SupportOrdPhase (P := P) b syn bev s c hq g m (Nat.le_of_succ_le hm)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let p := b.types.length
    let r := syn.registry.length
    let sv := bev.support s c hq
    let inc := bev.inc s c hq
    let j := Fin.castAdd r s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    let L := supportFinsT (syn.pubFields s c) g.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g (L.get i)
    let st := bev.supported s c hq gi
    let incI := inc g i
    let Γ_m := bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m (Nat.le_of_succ_le hm)
    ∀ (O : Expr (famAxSigs P.ζ syn.universes.length (p + r))
        syn.universes.length (bev.fe.np + (supportFinsT (syn.pubFields s c) gi.val).length))
      (hconv : bev.fe.expEnv[bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc gi] ⊢
        (sv gi).dom ≡ O : .sort (ev.u gi)),
      st.exit = .ordinary O hconv → ev.isRec gi = false →
      E₁[extMapCtx P b syn bev Γ_m] ⊢
          extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI)) ≡
          (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (O.subst (Ren.toSubst incI))).subst
            (supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm))).map stepSig).subst
            (toSupportPrefix P b syn bev s c g m (Nat.le_of_succ_le hm)) typ := by
  intro I E₁ stepSig p r sv inc j cExp ev L i gi st incI Γ_m O hconv hExit hord
  unfold SupportOrdPhase at hSubM
  dsimp only at hSubM
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hMonoL : ∀ (i₁ i₂ : Fin L.length), i₁ < i₂ → (L.get i₁).val < (L.get i₂).val :=
    supportFinsT_strictMono (syn.pubFields s c) g.val
  have hIncSub := support_inc_substWF P b syn bev hlay s c hq g i
  have hconv_inc : bev.fe.expEnv[Γ_m] ⊢ (sv gi).dom.subst (Ren.toSubst incI) ≡ O.subst (Ren.toSubst incI) : .sort (ev.u gi) :=
    hconv.substitution hIncSub
  have h1 := (extMap_typeEq P b syn bev hlay (.single ⟨ev.u gi, hconv_inc⟩)).mono (K₂ := .all) (fun _ _ _ => trivial)
  -- Obtain `Reads` of `O.subst (Ren.toSubst incI)` in `fe.expEnv[Γ_m]` via `reads_unrename`!
  have hboundI : ∀ i' : Fin L.length, i'.val < m → (L.get i').val < gi.val := fun i' hi' =>
    hMonoL i' i hi'
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩
  let tO : OpenTerm := OpenTermH.bindRaw false
    (syn.args j cExp ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩)
    (syn.tails j cExp ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩)
  have ⟨hArgsCl, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp
    ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩
  have htO_cl : (OpenTerm.close bev.priv tO).ClosedAt 0 :=
    openTerm_close_closedAt bev.priv (openTerm_closedAt_bindRaw hArgsCl hTailCl)
  obtain ⟨hsOrd, hRdM⟩ := support_ordPhase_reads P b syn bev hlay s c hq g m hm O hconv hExit hord
  have ⟨hArgsAv, hTailAv⟩ := primary_fieldWalk_avoidsPriv_args_tail P b syn bev hlay s c
    ⟨gi.val, by rw [← bev.dims_ctor]; exact gi.isLt⟩
  have htO_avP : tO.AvoidsPriv bev.priv := avoidsPriv_bindRaw hArgsAv hTailAv
  have hTailClean := hWalk.2.1; rw [hsOrd] at hTailClean
  have htO_men : OpenTerm.mentions _ tO = false :=
    openTerm_mentions_bindRaw_false
      (fun a ha => (openTerm_fieldWalk_avoid_indep hWalk.1 a ha).1) hTailClean.1
  have htO_indep : ∀ y ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) gi.val, tO.freeIn y = false :=
    fun y hy => openTerm_freeIn_bindRaw_false
      (fun a ha => (openTerm_fieldWalk_avoid_indep hWalk.1 a ha).2 y hy) (hTailClean.2 y hy)
  have htO_av := avoidsPriv_close_avoidsNames P b syn bev tO htO_avP htO_men
  have ⟨hFrCol, hPhiEq⟩ := supportOrdLocalMap_spec P b syn bev hlay s c hq g m (Nat.le_of_succ_le hm)
    0 ([] : List Nat) tO gi.val hboundI htO_indep
  have hClean := clean_extMap_eq_supportCollapse P b syn bev hlay s c hq g m (Nat.le_of_succ_le hm)
    (d := 0) (k := 0) (Δ := .nil) (Γ := extMapCtx P b syn bev Γ_m)
    (ρ_exp := Subst.id) (σ_col := toSupportPrefix P b syn bev s c g m (Nat.le_of_succ_le hm))
    (φ₁ := localMapT (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g m) (bev.fe.np + m))
    (φ₂ := supportOrdLocalMap P b syn bev s c g m (Nat.le_of_succ_le hm) 0
      (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g m))
    (t := OpenTerm.close bev.priv tO) (e := O.subst (Ren.toSubst incI)) (T := .sort (ev.u gi))
    hE₁ (supportOrdStage_wf P b syn bev hlay s c hq g m (Nat.le_of_succ_le hm)) .nil
    (by rw [Tele.append_nil]; exact SubstWF.id (supportOrdStage_wf P b syn bev hlay s c hq g m (Nat.le_of_succ_le hm)))
    (by simpa only [axMapCtx, Tele.map, Ctx.substN, Tele.append_nil] using hSubM)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (term_toOpen_closedAt htO_cl)
    (by simpa [List.append_nil] using hFrCol)
    (fun x v₁ v₂ h1 h2 => Or.inl (hPhiEq x v₁ v₂ (by simpa [List.append_nil] using h1) (by simpa [List.append_nil] using h2)))
    htO_av hRdM (by rw [Tele.append_nil]; exact hconv_inc.right)
  rw [Expr.subst_id] at hClean
  exact h1.trans (.single ⟨ev.u gi, hClean⟩)

private theorem support_ordPhase_succ_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m + 1 ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (hSubM : SupportOrdPhase (P := P) b syn bev s c hq g m (Nat.le_of_succ_le hm)) :
    let p := b.types.length
    let r := syn.registry.length
    let sv := bev.support s c hq
    let inc := bev.inc s c hq
    let j := Fin.castAdd r s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    let L := supportFinsT (syn.pubFields s c) g.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g (L.get i)
    let st := bev.supported s c hq gi
    ∀ (O : Expr (famAxSigs P.ζ syn.universes.length (p + r))
        syn.universes.length (bev.fe.np + (supportFinsT (syn.pubFields s c) gi.val).length))
      (hconv : bev.fe.expEnv[bev.fe.paramsUp (p + r) ++ supportTele bev.fe sv inc gi] ⊢
        (sv gi).dom ≡ O : .sort (ev.u gi)),
      st.exit = .ordinary O hconv → SupportOrdPhase P b syn bev s c hq g (m + 1) hm := by
  intro p r sv inc j cExp ev L i gi st O hconv hExit
  let incI := inc g i
  let Γ_m := bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m (Nat.le_of_succ_le hm)
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  unfold SupportOrdPhase at hSubM ⊢
  dsimp only at hSubM ⊢
  let Γ_succ := bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) (m + 1) hm
  have hTeleSucc : Γ_succ = Γ_m.snoc ((sv gi).dom.subst (Ren.toSubst incI)) := by
    have h1 := teleTake_succ (supportTele bev.fe sv inc g) i
    dsimp only [Γ_succ, Γ_m]
    have hteleAt : teleAt (supportTele bev.fe sv inc g) i = (sv gi).dom.subst (Ren.toSubst incI) :=
      teleAt_teleOfFn _ i
    change bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) (i.val + 1) i.isLt = _
    rw [h1, hteleAt]; rfl
  have hExtSucc : extMapCtx P b syn bev Γ_succ =
      (extMapCtx P b syn bev Γ_m).snoc (extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI))) := by
    rw [hTeleSucc]; rfl
  have hmapCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ syn.universes.length 0 n₁),
      Ctx.map stepSig (G.castEnd hn) = (Ctx.map stepSig G).castEnd hn := by
    intro _ _ hn _; subst hn; rfl
  have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
      Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
    intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
  have hord : ev.isRec gi = false := by
    have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
  have hlen : (supportOrdBefore P b syn bev s c g (m + 1)).length =
      (supportOrdBefore P b syn bev s c g m).length + 1 := by
    have hs := supportOrdBefore_succ P b syn bev s c g i
    dsimp only at hs; rw [hord] at hs; simpa [i] using hs
  have hordSucc : supportOrdCtx P b syn bev s c hq g (m + 1) hm =
      ((supportOrdCtx P b syn bev s c hq g m (Nat.le_of_succ_le hm)).snoc
        ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (O.subst (Ren.toSubst incI))).subst
          (supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm)))).castEnd
        (by rw [hlen]; omega) := by
    conv_lhs => unfold supportOrdCtx
    dsimp only; split
    · rename_i O' hconv' hE; rw [hExit] at hE; cases hE; rfl
    · rename_i hE; rw [hExit] at hE; cases hE
  have hConvG := support_ordPhase_conv P b syn bev hlay s c hq g m hm hSubM O hconv hExit hord
  -- Extend `hSubM` to `m + 1`:
  intro v
  rw [hExtSucc]
  by_cases hlast : v.val < bev.fe.np + (supportOrdBefore P b syn bev s c g m).length
  · have h1 := Defeq.wk (extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI))) (hSubM ⟨v.val, hlast⟩)
    have hL : (toSupportPrefix P b syn bev s c g m (Nat.le_of_succ_le hm) ⟨v.val, hlast⟩).wk =
        toSupportPrefix P b syn bev s c g (m + 1) hm v := by
      by_cases hvp : v.val < bev.fe.np
      · simp [toSupportPrefix, hvp, Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom, show v.val < bev.fe.np + m by omega]
      · simp only [toSupportPrefix, hvp, ↓reduceDIte, Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom]
        have hf1 : v.val - bev.fe.np < (supportOrdBefore P b syn bev s c g m).length := by omega
        have hEq := supportOrdBefore_getElem_eq P b syn bev s c g (Nat.le_succ m) hm (v.val - bev.fe.np) hf1
        have him : ((supportOrdBefore P b syn bev s c g m)[v.val - bev.fe.np]'hf1).val < m := by
          have hmem := List.getElem_mem hf1
          simp only [supportOrdBefore, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hmem
          exact hmem.2.1
        simp only [show bev.fe.np + ((supportOrdBefore P b syn bev s c g m)[v.val - bev.fe.np]'hf1).val < bev.fe.np + m by omega, ↓reduceDIte]
        apply congrArg Expr.var; apply Fin.ext
        exact congrArg (bev.fe.np + ·) (congrArg Fin.val hEq)
    have hR : ((((supportOrdCtx P b syn bev s c hq g m (Nat.le_of_succ_le hm)).map stepSig).get ⟨v.val, hlast⟩).subst
          (toSupportPrefix P b syn bev s c g m (Nat.le_of_succ_le hm))).wk =
        (((supportOrdCtx P b syn bev s c hq g (m + 1) hm).map stepSig).get v).subst
          (toSupportPrefix P b syn bev s c g (m + 1) hm) := by
      rw [hordSucc, hmapCast, hgetCast]
      have hwCast : v.cast (by rw [hlen]; omega : bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + 1 = _).symm =
          (⟨v.val, hlast⟩ : Var _).castSucc := Fin.ext rfl
      rw [hwCast]
      change _ = (((((supportOrdCtx P b syn bev s c hq g m (Nat.le_of_succ_le hm)).map stepSig).snoc _).get
        (⟨v.val, hlast⟩ : Var _).castSucc).rename _).subst _
      rw [Ctx.get_castSucc, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom,
        Expr.rename_subst, Expr.subst_rename]
      congr 1; funext u
      by_cases hup : u.val < bev.fe.np
      · simp [Subst.rename, Subst.precomp, toSupportPrefix, hup, Expr.rename.var, Ren.wkFrom, show u.val < bev.fe.np + m by omega]
      · simp only [Subst.rename, Subst.precomp, toSupportPrefix, hup, u.isLt, Fin.val_cast, Fin.val_castSucc, ↓reduceDIte, Expr.rename.var, Ren.wkFrom]
        have hf1 : u.val - bev.fe.np < (supportOrdBefore P b syn bev s c g m).length := by omega
        have hEq := supportOrdBefore_getElem_eq P b syn bev s c g (Nat.le_succ m) hm (u.val - bev.fe.np) hf1
        have him : ((supportOrdBefore P b syn bev s c g m)[u.val - bev.fe.np]'hf1).val < m := by
          have hmem := List.getElem_mem hf1
          simp only [supportOrdBefore, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hmem
          exact hmem.2.1
        simp only [show bev.fe.np + ((supportOrdBefore P b syn bev s c g m)[u.val - bev.fe.np]'hf1).val < bev.fe.np + m by omega, ↓reduceDIte]
        apply congrArg Expr.var; apply Fin.ext
        exact congrArg (bev.fe.np + ·) (congrArg Fin.val hEq)
    rw [hL, hR] at h1; exact h1
  · have hvEq : v.val = bev.fe.np + (supportOrdBefore P b syn bev s c g m).length := by have := v.isLt; omega
    have hL : toSupportPrefix P b syn bev s c g (m + 1) hm v = .var (Fin.last (bev.fe.np + m)) := by
      have hnotp : ¬ (v.val < bev.fe.np) := by omega
      simp only [toSupportPrefix, hnotp, ↓reduceDIte]
      have hsub : v.val - bev.fe.np = (supportOrdBefore P b syn bev s c g m).length := by omega
      have hget := supportOrdBefore_get_ordPos P b syn bev s c g (m + 1) hm i (Nat.lt_succ_self m) hord
      apply congrArg Expr.var; apply Fin.ext
      change bev.fe.np + ((supportOrdBefore P b syn bev s c g (m + 1))[v.val - bev.fe.np]'_).val = bev.fe.np + m
      have hgetVal : ((supportOrdBefore P b syn bev s c g (m + 1))[v.val - bev.fe.np]'(by omega)).val = m := by
        have := congrArg Fin.val hget
        simpa [hsub, i] using this
      rw [hgetVal]
    have hR : (((supportOrdCtx P b syn bev s c hq g (m + 1) hm).map stepSig).get v).subst
          (toSupportPrefix P b syn bev s c g (m + 1) hm) =
        ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (O.subst (Ren.toSubst incI))).subst
          (supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm))).map stepSig).subst
          (toSupportPrefix P b syn bev s c g m (Nat.le_of_succ_le hm))).wk := by
      rw [hordSucc, hmapCast, hgetCast]
      have hwLast : v.cast (by rw [hlen]; omega : bev.fe.np + (supportOrdBefore P b syn bev s c g m).length + 1 = _).symm =
          Fin.last (bev.fe.np + (supportOrdBefore P b syn bev s c g m).length) := Fin.ext (by simp [hvEq])
      rw [hwLast]
      change (((((supportOrdCtx P b syn bev s c hq g m (Nat.le_of_succ_le hm)).map stepSig).snoc _).get
        (Fin.last _)).rename _).subst _ = _
      rw [Ctx.get_last, Expr.rename_subst, Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom,
        Expr.rename_subst, Expr.subst_rename]
      congr 1; funext u
      by_cases hup : u.val < bev.fe.np
      · simp [Subst.rename, Subst.precomp, toSupportPrefix, hup, Expr.rename.var, Ren.wkFrom, show u.val < bev.fe.np + m by omega]
      · simp only [Subst.rename, Subst.precomp, toSupportPrefix, hup, u.isLt, Fin.val_cast, Fin.val_castSucc, ↓reduceDIte, Expr.rename.var, Ren.wkFrom]
        have hf1 : u.val - bev.fe.np < (supportOrdBefore P b syn bev s c g m).length := by omega
        have hEq := supportOrdBefore_getElem_eq P b syn bev s c g (Nat.le_succ m) hm (u.val - bev.fe.np) hf1
        have him : ((supportOrdBefore P b syn bev s c g m)[u.val - bev.fe.np]'hf1).val < m := by
          have hmem := List.getElem_mem hf1
          simp only [supportOrdBefore, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hmem
          exact hmem.2.1
        simp only [show bev.fe.np + ((supportOrdBefore P b syn bev s c g m)[u.val - bev.fe.np]'hf1).val < bev.fe.np + m by omega, ↓reduceDIte]
        apply congrArg Expr.var; apply Fin.ext
        exact congrArg (bev.fe.np + ·) (congrArg Fin.val hEq.symm)
    rw [hL, hR]
    have hvar : E₁[(extMapCtx P b syn bev Γ_m).snoc (extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI)))] ⊢
        .var (Fin.last (bev.fe.np + m)) : (extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI))).wk := by
      have hStage : E₁[(extMapCtx P b syn bev Γ_m).snoc
          (extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI)))] ⊢ ok := by
        rw [← hExtSucc]
        exact supportOrdStage_wf P b syn bev hlay s c hq g (m + 1) hm
      have hv := hStage.var (Fin.last (bev.fe.np + m))
      rwa [Ctx.get_last] at hv
    have hConvWk : E₁[(extMapCtx P b syn bev Γ_m).snoc (extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI)))] ⊢
        (extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI))).wk ≡
        ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (O.subst (Ren.toSubst incI))).subst
          (supportCollapseSubst P b syn bev s c hq g m (Nat.le_of_succ_le hm))).map stepSig).subst
          (toSupportPrefix P b syn bev s c g m (Nat.le_of_succ_le hm))).wk typ := by
      have hgoWk : ∀ {A B}, (E₁[extMapCtx P b syn bev Γ_m] ⊢ A ≡ B typ) →
          E₁[(extMapCtx P b syn bev Γ_m).snoc (extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI)))] ⊢ A.wk ≡ B.wk typ := by
        intro A B h; induction h with
        | single h => obtain ⟨u, hd⟩ := h; exact .single ⟨u, hd.wk _⟩
        | tail _ h ih => obtain ⟨u, hd⟩ := h; exact .tail ih ⟨u, hd.wk _⟩
      exact hgoWk hConvG
    exact typeEqR_retype hConvWk hvar

private theorem support_ordPhase_succ (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m + 1 ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (hSubM : SupportOrdPhase (P := P) b syn bev s c hq g m (Nat.le_of_succ_le hm)) :
    SupportOrdPhase (P := P) b syn bev s c hq g (m + 1) hm := by
  unfold SupportOrdPhase at hSubM ⊢
  dsimp only at hSubM
  intro I E₁ stepSig p r sv inc
  let j := Fin.castAdd r s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let L := supportFinsT (syn.pubFields s c) g.val
  let i : Fin L.length := ⟨m, hm⟩
  let gi := supportField bev.fe g (L.get i)
  let st := bev.supported s c hq gi
  let incI := inc g i
  let Γ_m := bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m (Nat.le_of_succ_le hm)
  let Γ_succ := bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) (m + 1) hm
  have hTeleSucc : Γ_succ = Γ_m.snoc ((sv gi).dom.subst (Ren.toSubst incI)) := by
    have h1 := teleTake_succ (supportTele bev.fe sv inc g) i
    dsimp only [Γ_succ, Γ_m]
    have hteleAt : teleAt (supportTele bev.fe sv inc g) i = (sv gi).dom.subst (Ren.toSubst incI) :=
      teleAt_teleOfFn _ i
    change bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) (i.val + 1) i.isLt = _
    rw [h1, hteleAt]; rfl
  have hExtSucc : extMapCtx P b syn bev Γ_succ =
      (extMapCtx P b syn bev Γ_m).snoc (extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI))) := by
    rw [hTeleSucc]; rfl
  have hmapCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ syn.universes.length 0 n₁),
      Ctx.map stepSig (G.castEnd hn) = (Ctx.map stepSig G).castEnd hn := by
    intro _ _ hn _; subst hn; rfl
  have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁) (w : Var n₂),
      Ctx.get w (G.castEnd hn) = (Ctx.get (w.cast hn.symm) G).rename (Fin.cast hn) := by
    intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
  cases hExit : st.exit with
  | recursive arity Δ t κ hΔ hconv =>
    have hrec : ev.isRec gi = true := by
      have h := support_isRec_iff_exit_rec P b syn bev s c hq gi; rw [hExit] at h; exact h
    have hlen : (supportOrdBefore P b syn bev s c g (m + 1)).length =
        (supportOrdBefore P b syn bev s c g m).length := by
      have hs := supportOrdBefore_succ P b syn bev s c g i
      dsimp only at hs; rw [hrec] at hs; simpa [i] using hs
    have hordSucc : supportOrdCtx P b syn bev s c hq g (m + 1) hm =
        (supportOrdCtx P b syn bev s c hq g m (Nat.le_of_succ_le hm)).castEnd (by rw [hlen]) := by
      conv_lhs => unfold supportOrdCtx
      dsimp only; split
      · rename_i hE; rw [hExit] at hE; cases hE
      · rfl
    intro v
    rw [hExtSucc]
    have hvlt : v.val < bev.fe.np + (supportOrdBefore P b syn bev s c g m).length := by have := v.isLt; omega
    have h1 := Defeq.wk (extMap P b syn bev ((sv gi).dom.subst (Ren.toSubst incI))) (hSubM ⟨v.val, hvlt⟩)
    have hL : (toSupportPrefix P b syn bev s c g m (Nat.le_of_succ_le hm) ⟨v.val, hvlt⟩).wk =
        toSupportPrefix P b syn bev s c g (m + 1) hm v := by
      by_cases hvp : v.val < bev.fe.np
      · simp [toSupportPrefix, hvp, Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom, show v.val < bev.fe.np + m by omega]
      · simp only [toSupportPrefix, hvp, ↓reduceDIte, Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom]
        have hf1 : v.val - bev.fe.np < (supportOrdBefore P b syn bev s c g m).length := by omega
        have hEq := supportOrdBefore_getElem_eq P b syn bev s c g (Nat.le_succ m) hm (v.val - bev.fe.np) hf1
        have him : ((supportOrdBefore P b syn bev s c g m)[v.val - bev.fe.np]'hf1).val < m := by
          have hmem := List.getElem_mem hf1
          simp only [supportOrdBefore, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hmem
          exact hmem.2.1
        simp only [show bev.fe.np + ((supportOrdBefore P b syn bev s c g m)[v.val - bev.fe.np]'hf1).val < bev.fe.np + m by omega, ↓reduceDIte]
        apply congrArg Expr.var; apply Fin.ext
        exact congrArg (bev.fe.np + ·) (congrArg Fin.val hEq)
    have hR : ((((supportOrdCtx P b syn bev s c hq g m (Nat.le_of_succ_le hm)).map stepSig).get ⟨v.val, hvlt⟩).subst
          (toSupportPrefix P b syn bev s c g m (Nat.le_of_succ_le hm))).wk =
        (((supportOrdCtx P b syn bev s c hq g (m + 1) hm).map stepSig).get v).subst
          (toSupportPrefix P b syn bev s c g (m + 1) hm) := by
      rw [hordSucc, hmapCast, hgetCast]
      rw [Expr.wk, Expr.wkFrom, Expr.subst_rename, Expr.rename_subst]
      congr 1; funext u
      by_cases hup : u.val < bev.fe.np
      · simp [Subst.rename, Subst.precomp, toSupportPrefix, hup, Expr.rename.var, Ren.wkFrom, show u.val < bev.fe.np + m by omega]
      · simp only [Subst.rename, Subst.precomp, toSupportPrefix, hup, Fin.val_cast, ↓reduceDIte, Expr.rename.var, Ren.wkFrom]
        have hf1 : u.val - bev.fe.np < (supportOrdBefore P b syn bev s c g m).length := by omega
        have hEq := supportOrdBefore_getElem_eq P b syn bev s c g (Nat.le_succ m) hm (u.val - bev.fe.np) hf1
        have him : ((supportOrdBefore P b syn bev s c g m)[u.val - bev.fe.np]'hf1).val < m := by
          have hmem := List.getElem_mem hf1
          simp only [supportOrdBefore, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hmem
          exact hmem.2.1
        simp only [show bev.fe.np + ((supportOrdBefore P b syn bev s c g m)[u.val - bev.fe.np]'hf1).val < bev.fe.np + m by omega, ↓reduceDIte]
        apply congrArg Expr.var; apply Fin.ext
        exact congrArg (bev.fe.np + ·) (congrArg Fin.val hEq)
    rw [hL, hR] at h1; exact h1
  | ordinary O hconv =>
    exact support_ordPhase_succ_ord P b syn bev hlay s c hq g m hm hSubM O hconv hExit

/-- Helper: `support_ordPhase` establishes `E₁[extMapCtx (fe.paramsUp (p + r) ++ teleTake (supportTele g) m)] ⊢
toSupportPrefix g m ⊣ (supportOrdCtx g m).map stepSig` for all `m ≤ L.length`. -/
private theorem support_ordPhase (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let p := b.types.length
    let r := syn.registry.length
    let sv := bev.support s c hq
    let inc := bev.inc s c hq
    ∀ (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length),
      E₁[extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe sv inc g) m hm)] ⊢
        toSupportPrefix P b syn bev s c g m hm ⊣
        (supportOrdCtx P b syn bev s c hq g m hm).map stepSig := by
  intro I E₁ stepSig p r sv inc m
  induction m with
  | zero => intro hm; exact support_ordPhase_zero P b syn bev hlay s c hq g hm
  | succ m ih =>
    intro hm
    exact support_ordPhase_succ P b syn bev hlay s c hq g m hm (ih (Nat.le_of_succ_le hm))

private theorem ctx_pi_rename_supp {ζ : Sigs} {ℓ a b : Nat} (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) (body : Expr ζ ℓ (a + k)) :
    (Δ.pi body).rename ρ = (Ctx.renameN ρ Δ).pi (body.rename (ρ.liftN k)) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ' A ih =>
    change (Ctx.pi (.forallE A body) Δ').rename ρ =
      Ctx.pi (.forallE (A.rename (ρ.liftN k)) (body.rename (ρ.liftN (k + 1)))) (Ctx.renameN ρ Δ')
    exact ih (.forallE A body)

private theorem ctx_map_renameN_supp {ζ₁ ζ₂ : Sigs} {ℓ a b : Nat} (pre : ζ₁ ⟶ ζ₂) (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ₁ ℓ a (a + k)) :
    Ctx.map pre (Ctx.renameN ρ Δ) = Ctx.renameN ρ (Ctx.map pre Δ) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ' A ih =>
    change (Ctx.map pre (Ctx.renameN ρ Δ')).snoc ((A.rename (ρ.liftN k)).map pre) =
      (Ctx.renameN ρ (Ctx.map pre Δ')).snoc ((A.map pre).rename (ρ.liftN k))
    rw [ih, Expr.map_rename]

private theorem ctx_renameN_renameN_supp {ζ : Sigs} {ℓ a b c : Nat} (ρ₁ : Ren a b) (ρ₂ : Ren b c)
    {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.renameN ρ₂ (Ctx.renameN ρ₁ Δ) = Ctx.renameN (Ren.comp ρ₂ ρ₁) Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ' A ih =>
    change (Ctx.renameN ρ₂ (Ctx.renameN ρ₁ Δ')).snoc ((A.rename (ρ₁.liftN k)).rename (ρ₂.liftN k)) =
      (Ctx.renameN (Ren.comp ρ₂ ρ₁) Δ').snoc (A.rename ((Ren.comp ρ₂ ρ₁).liftN k))
    rw [ih, Expr.rename_rename]
    congr 1; congr 1
    have hliftComp : ∀ (d : Nat), Ren.comp (ρ₂.liftN d) (ρ₁.liftN d) = (Ren.comp ρ₂ ρ₁).liftN d := by
      intro d; induction d with
      | zero => rfl
      | succ d ihd =>
        funext v; cases v using Fin.lastCases with
        | last =>
          change (ρ₂.liftN d).lift ((ρ₁.liftN d).lift (Fin.last _)) = ((Ren.comp ρ₂ ρ₁).liftN d).lift (Fin.last _)
          rw [Ren.lift_last, Ren.lift_last, Ren.lift_last]
        | cast v =>
          change (ρ₂.liftN d).lift ((ρ₁.liftN d).lift v.castSucc) = ((Ren.comp ρ₂ ρ₁).liftN d).lift v.castSucc
          rw [Ren.lift_castSucc, Ren.lift_castSucc, Ren.lift_castSucc, ← ihd]; rfl
    exact hliftComp k

private theorem ctx_substN_rename_supp {ζ : Sigs} {ℓ a b c : Nat} (σ : Subst ζ ℓ a b) (ρ : Ren b c)
    {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.renameN ρ (Ctx.substN σ k Δ) = Ctx.substN (fun v => (σ v).rename ρ) k Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ' A ih =>
    change (Ctx.renameN ρ (Ctx.substN σ k Δ')).snoc ((A.subst (σ.liftN k)).rename (ρ.liftN k)) =
      (Ctx.substN (fun v => (σ v).rename ρ) k Δ').snoc (A.subst (Subst.liftN (fun v => (σ v).rename ρ) k))
    rw [ih, Expr.subst_rename]
    congr 1; congr 1
    have hliftRen : ∀ (d : Nat), Subst.rename (ρ.liftN d) (σ.liftN d) = (Subst.rename ρ σ).liftN d := by
      intro d
      induction d with
      | zero => rfl
      | succ d ihd =>
        change Subst.rename (ρ.liftN d).lift (σ.liftN d).lift = ((Subst.rename ρ σ).liftN d).lift
        rw [Subst.rename_lift, ihd]
    exact hliftRen k

private theorem sortType_rename_supp {ζ : Sigs} {σ : IndSig} {ℓ m n : Nat}
    (I : Inductive ζ σ) (η : Head ζ (.inductive σ)) (s : σ.SortIdx)
    (ls : Fin σ.nlevels → Level ℓ) (ps : Fin σ.nparams → Expr ζ ℓ m)
    (is : Fin (σ.allNindices s) → Expr ζ ℓ m) (ρ : Ren m n) :
    (I.sortType η s ls ps is).rename ρ =
      I.sortType η s ls (fun q => (ps q).rename ρ) (fun i => (is i).rename ρ) := by
  cases s with
  | inl s' => rfl
  | inr a' =>
    change (Expr.ind _ _ _ (I.auxParams η a' ls ps) _ : Expr ζ ℓ m).rename ρ =
      Expr.ind _ _ _ (I.auxParams η a' ls fun q => (ps q).rename ρ) _
    rw [Expr.rename.ind]
    congr 1
    funext q
    exact Expr.subst_rename _ _ _

private theorem expr_instSelf_liftSelf_here_supp {ζ : Sigs} {σ : IndSig} {ℓ n : Nat}
    (e : Expr (ζ.snoc (.inductive σ)) ℓ n) :
    (e.mapHead ((Sigs.Prefix.step Sigs.Prefix.refl).toHeadRen.liftSelf (.inductive σ))).instSelf .here = e := by
  have h := Expr.instSelf_prefix_liftSelf (sig₀ := .inductive σ) (Sigs.Prefix.refl (ζ := ζ.snoc (.inductive σ))) e
  have hid : Expr.map Sigs.Prefix.refl e = e := (Expr.functor ℓ n).map_id_apply (ζ.snoc (.inductive σ)) e
  exact h.trans hid

/-- Support-collapsed positional expression for field `g` (in `E₁[(supportOrdCtx g L.length).map stepSig]`),
used uniformly for both `SupportConvT` (Section 5b) and `PropProjMotiveOKMapStable` (Section 6). -/
def supportPosExpr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + (supportOrdBefore P b syn bev s c g (supportFinsT (syn.pubFields s c) g.val).length).length) :=
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let L := supportFinsT (syn.pubFields s c) g.val
  let σ := supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)
  match (bev.supported s c hq g).exit with
  | .ordinary O _ =>
    ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) O).subst σ).map stepSig
  | .recursive arity Δ t κ _ _ =>
    let Δ' := (Ctx.substN σ arity (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)).map stepSig
    let tIdx := toSortIdx b.types.length syn.registry.length t
    Δ'.pi ((E₁.get .here).block.sortType .here tIdx Level.param
      (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
      (fun i => ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (κ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst (σ.liftN arity)).map stepSig))

/-- `supportOrdBefore` length bound: `bev.fe.np + (ev.ordBefore g.val).length ≤ bev.fe.np + (p.toMeta g).val`. -/
theorem ordBefore_le_toMeta (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    bev.fe.np + (ev.ordBefore g.val).length ≤
      bev.fe.np + (p.toMeta (g.cast ev.ordFields_add_recFields.symm)).val := by
  intro ev p
  have hArity : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have hgC : (g.cast hArity.symm).cast hArity = g := rfl
  change bev.fe.np + (ev.ordBefore g.val).length ≤ bev.fe.np + (ev.stablePerm.toMeta (g.cast hArity.symm)).val
  simp only [CtorEv.stablePerm, hgC]
  split
  · exact Nat.le_refl _
  · exact Nat.add_le_add_left (Nat.le_trans (ev.ordBefore_le_ordFields g.val) (Nat.le_add_right _ _)) _

private abbrev SupportPosEntryEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) : Prop :=
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    let gAr := g.cast ev.ordFields_add_recFields.symm
    let posCtx := (E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c
    let L := supportFinsT (syn.pubFields s c) g.val
    posCtx.entry (p := bev.fe.np + (p.toMeta gAr).val) (Nat.zero_le _)
        (Nat.add_lt_add_left (p.toMeta gAr).isLt bev.fe.np) =
      (supportPosExpr P b syn bev s c hq g).rename
        (Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g))
          (supportOrdEmb P b syn bev s c g L.length))

private theorem support_posEntry_eq_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {O : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡ O : .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .ordinary O hconv) :
    SupportPosEntryEq P b syn bev s c hq g := by
  unfold SupportPosEntryEq
  intro I E₁ ev p gAr posCtx L
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hArity : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have hgC : gAr.cast hArity = g := rfl
  have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
  have hcastEnt : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
      (h1 : bev.fe.np ≤ bev.fe.np + (p.toMeta gAr).val) (h2 : bev.fe.np + (p.toMeta gAr).val < n₂),
      Ctx.entry (G.castEnd hn) h1 h2 = Ctx.entry G h1 (hn ▸ h2) := by intro _ _ hn _ _ _; subst hn; rfl
  have hPrecomp : ∀ (u : Var (bev.fe.np + L.length)),
      (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _) u).rename
          (supportOrdEmb P b syn bev s c g L.length) =
        collapseSubst P ev g.val g.isLt.le (supportThin L L.length (Nat.le_refl _) u) :=
    supportCollapse_rename_eq_collapse P b syn bev s c hq g L.length (Nat.le_refl _)
  have hstRen := (bev.supported s c hq g).exit_ren
  rw [hExit] at hstRen
  have hord : ev.isRec g = false := by
    have h := support_isRec_iff_exit_rec P b syn bev s c hq g; rw [hExit] at h; exact h
  have hfPosVal : (p.toMeta gAr).val = (ev.ordBefore g.val).length := by
    change (ev.stablePerm.toMeta gAr).val = _; simp [CtorEv.stablePerm, hgC, hord]; rfl
  have hfOrd : (p.toMeta gAr).val < ev.ordFields.length := hfPosVal ▸ ev.ordBefore_lt_ordFields g hord
  have hgEq : g = ev.ordFields[(p.toMeta gAr).val]'hfOrd := by
    simpa only [hfPosVal] using (ev.ordFields_get_ordBefore g hord).symm
  dsimp only [posCtx]
  rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np _) (Nat.add_lt_add_left (p.toMeta gAr).isLt bev.fe.np)]
  simp only [posFields, Env.allFieldTele, Ctor.fieldTele]
  rw [hcastEnt, Ctx.entry_append_left _ _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hfOrd bev.fe.np)]
  have hEnt := Ctor.ordinaryFieldTeleAux_entry ((E₁.get .here).block.ctors s c) .here Level.param .var
    ((blockSig P b syn bev).ctors s c).nfields le_rfl ⟨(p.toMeta gAr).val, hfOrd⟩
  have hliftId : ∀ n, Subst.liftN (Expr.var : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams _) n = Subst.id := by
    intro n; induction n with
    | zero => rfl
    | succ n ihn => change (Subst.liftN Expr.var n).lift = Subst.id; rw [ihn]; exact Subst.lift_id
  rw [Ctor.ordinaryFieldTele, hEnt, hliftId, Expr.instL_param, Expr.subst_id, hblk]
  simp only [Inductive.map, Ctor.map, Field.map, I, blockOf, CtorEv.ordVal, supportPosExpr, hExit]
  let Ofull := ev.ordValAux g hord
  have hdep : (collapseExpr P ev (ev.ordFields[(⟨(p.toMeta gAr).val, hfOrd⟩ : Fin ev.ordFields.length)]).val
        (ev.ordFields[(⟨(p.toMeta gAr).val, hfOrd⟩ : Fin ev.ordFields.length)]).isLt.le
        (ev.ordValAux (ev.ordFields[(⟨(p.toMeta gAr).val, hfOrd⟩ : Fin ev.ordFields.length)]) (ev.ordFields_get_isRec ⟨(p.toMeta gAr).val, hfOrd⟩))).rename
          (Fin.cast (by rw [show ev.ordFields[(⟨(p.toMeta gAr).val, hfOrd⟩ : Fin ev.ordFields.length)] = g from hgEq.symm, hfPosVal])) =
      (collapseExpr P ev g.val g.isLt.le Ofull).rename (Fin.cast (congrArg (bev.fe.np + ·) hfPosVal.symm)) := by
    have hgo : ∀ (g1 g2 : Fin ev.nf) (hg : g1 = g2) (h1 : ev.isRec g1 = false) (h2 : ev.isRec g2 = false)
        (hc1 : bev.fe.np + (ev.ordBefore g1.val).length = bev.fe.np + (p.toMeta gAr).val)
        (hc2 : bev.fe.np + (ev.ordBefore g2.val).length = bev.fe.np + (p.toMeta gAr).val),
        (collapseExpr P ev g1.val g1.isLt.le (ev.ordValAux g1 h1)).rename (Fin.cast hc1) =
        (collapseExpr P ev g2.val g2.isLt.le (ev.ordValAux g2 h2)).rename (Fin.cast hc2) := by
      intro g1 _ hg _ _ _ _; subst hg; rfl
    exact hgo _ _ hgEq.symm _ _ _ _
  simp only [Fin.castLE_rfl, id_eq]
  have hOrdValue : Ofull = O.subst (Ren.toSubst (supportThin L L.length (Nat.le_refl _))) :=
    (ordValAux_of_exitRenames bev.fe ev g hord hstRen).symm
  rw [hdep, hOrdValue, ← Expr.map_rename]
  congr 1
  simp only [collapseExpr, ← axMap_subst, Expr.subst_subst, Expr.subst_rename]
  congr 1
  funext u
  have h1 := congrArg (Expr.rename (Fin.cast (congrArg (bev.fe.np + ·) hfPosVal.symm))) (hPrecomp u).symm
  rw [Expr.rename_rename] at h1
  have hcomp : Ren.comp (Fin.cast (congrArg (bev.fe.np + ·) hfPosVal.symm)) (supportOrdEmb P b syn bev s c g L.length) =
      Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g)) (supportOrdEmb P b syn bev s c g L.length) := by
    funext w; ext; rfl
  rw [hcomp] at h1
  exact h1

private theorem support_posEntry_rec_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (rIdx : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let gr := ev.recFields[rIdx.val]'rIdx.isLt
    (((E₁.get .here).block.ctors s c).recursive rIdx).tele =
      Ctx.renameN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields gr.val) bev.fe.np))
        ((collapseTele P ev gr.val gr.isLt.le (ev.recTele rIdx)).map stepSig) := by
  intro I E₁ ev stepSig gr
  have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
  rw [hblk]
  change (Ctx.renameN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields gr.val) bev.fe.np))
      (collapseTele P ev gr.val gr.isLt.le (ev.recTele rIdx))).map stepSig = _
  exact ctx_map_renameN_supp stepSig _ _

private theorem support_posEntry_rec_idx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (rIdx : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length)
    (i : Fin ((blockSig P b syn bev).allNindices (((blockSig P b syn bev).ctors s c).recursiveTarget rIdx))) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let gr := ev.recFields[rIdx.val]'rIdx.isLt
    ((((E₁.get .here).block.ctors s c).recursive rIdx).indices i).instSelf .here =
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (ev.recIndices rIdx (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
        ((collapseSubst P ev gr.val gr.isLt.le).liftN (ev.recArity rIdx))).map stepSig).rename
        (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields gr.val) bev.fe.np)) (ev.recArity rIdx)) := by
  intro I E₁ ev stepSig gr
  have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
  rw [hblk]
  have hstep := expr_instSelf_liftSelf_here_supp (σ := blockSig P b syn bev)
    ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
      (ev.recIndices rIdx (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
      ((collapseSubst P ev gr.val gr.isLt.le).liftN (ev.recArity rIdx))).rename
      (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields gr.val) bev.fe.np)) (ev.recArity rIdx))).map stepSig)
  exact hstep.trans (Expr.map_rename _ _ _)

private theorem support_posEntry_rec_congr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    ∀ (g1 g2 : Fin ev.nf) (_ : g1 = g2) (ar1 ar2 : Nat) (_ : ar1 = ar2)
      (t1 t2 : Fin (b.types.length + syn.registry.length)) (_ : t1 = t2)
      (D1 : Ctx _ _ (bev.fe.np + g1.val) (bev.fe.np + g1.val + ar1))
      (D2 : Ctx _ _ (bev.fe.np + g2.val) (bev.fe.np + g2.val + ar2))
      (_ : HEq D1 D2)
      (K1 : Fin (bev.fe.nidx t1) → Expr _ _ (bev.fe.np + g1.val + ar1))
      (K2 : Fin (bev.fe.nidx t2) → Expr _ _ (bev.fe.np + g2.val + ar2))
      (_ : HEq K1 K2),
      ((Ctx.renameN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g1.val) bev.fe.np))
          ((collapseTele P ev g1.val g1.isLt.le D1).map stepSig)).pi
        ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t1) Level.param
          (fun q => ((Expr.var q).wkN ((blockSig P b syn bev).ctors s c).nfields).wkN ar1)
          (fun i => (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
            (K1 (i.cast (blockSig_allNindices_toSortIdx P b syn bev t1)))).subst
            ((collapseSubst P ev g1.val g1.isLt.le).liftN ar1)).map stepSig).rename
            (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g1.val) bev.fe.np)) ar1)))) =
      ((Ctx.renameN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g2.val) bev.fe.np))
          ((collapseTele P ev g2.val g2.isLt.le D2).map stepSig)).pi
        ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t2) Level.param
          (fun q => ((Expr.var q).wkN ((blockSig P b syn bev).ctors s c).nfields).wkN ar2)
          (fun i => (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
            (K2 (i.cast (blockSig_allNindices_toSortIdx P b syn bev t2)))).subst
            ((collapseSubst P ev g2.val g2.isLt.le).liftN ar2)).map stepSig).rename
            (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g2.val) bev.fe.np)) ar2)))) := by
  intro _ _ _ _ g1 _ hg ar1 _ har t1 _ ht D1 D2 hD K1 K2 hK
  subst hg; subst har; subst ht
  cases eq_of_heq hD; cases eq_of_heq hK; rfl

private theorem support_posEntry_rec_inst (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    ∀ (hrec : ev.isRec g = true),
      let rIdx : Fin ev.recFields.length := ⟨(ev.recBefore g.val).length, ev.recBefore_lt_recFields g hrec⟩
      ∀ {Δ' : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
          syn.universes.length (bev.fe.np + g.val) (bev.fe.np + g.val + arity)}
        {κ' : Fin (bev.fe.nidx t) → Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
          syn.universes.length (bev.fe.np + g.val + arity)}
        {hΔ' : _} {hconv' : _},
        ev.exit g = .recursive arity Δ' t κ' hΔ' hconv' →
          ((((E₁.get .here).block.ctors s c).recursive rIdx).tele.pi
            ((E₁.get .here).block.sortType .here (((blockSig P b syn bev).ctors s c).recursiveTarget rIdx)
              Level.param
              (fun i => ((Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields).wkN
                (((blockSig P b syn bev).ctors s c).recursiveArity rIdx))
              (fun i => (((((E₁.get .here).block.ctors s c).recursive rIdx).indices i).instSelf Head.here){(Level.param : Param (blockSig P b syn bev).nlevels → Level (blockSig P b syn bev).nlevels)}))) =
          ((Ctx.renameN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np))
              ((collapseTele P ev g.val g.isLt.le Δ').map stepSig)).pi
            ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t) Level.param
              (fun q => ((Expr.var q).wkN ((blockSig P b syn bev).ctors s c).nfields).wkN arity)
              (fun i => (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
                (κ' (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst
                ((collapseSubst P ev g.val g.isLt.le).liftN arity)).map stepSig).rename
                (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np)) arity)))) := by
  intro I E₁ ev stepSig hrec rIdx Δ' κ' hΔ' hconv' hEvEx
  let gr := ev.recFields[rIdx.val]'rIdx.isLt
  have hgEq : g = gr := (ev.recFields_get_recBefore g hrec).symm
  have htele := support_posEntry_rec_tele P b syn bev s c rIdx
  dsimp only at htele
  have hRecEqAux : ∀ (g1 : Fin ev.nf) (hg1 : ev.isRec g1 = true) (hEq1 : g1 = g),
      ev.recExitAux g1 hg1 =
        (congrArg Fin.val hEq1).symm ▸ (⟨arity, t, Δ', κ'⟩ : Leap.SessionTheory.RecExit bev.fe g.val) := by
    intro g1 hg1 hEq1; subst hEq1
    unfold CtorEv.recExitAux
    split
    · rename_i hE; rw [hEvEx] at hE; cases hE
    · rename_i a2 Δ2 t2 κ2 hΔ2 hconv2 hE
      rw [hEvEx] at hE; cases hE; rfl
  have hRecEq : ev.recExit rIdx =
      (congrArg Fin.val hgEq.symm).symm ▸ (⟨arity, t, Δ', κ'⟩ : Leap.SessionTheory.RecExit bev.fe g.val) :=
    hRecEqAux gr (ev.recFields_get_isRec rIdx) hgEq.symm
  have hArityEq : ev.recArity rIdx = arity := by
    have h := congrArg Leap.SessionTheory.RecExit.arity hRecEq
    have hgo : ∀ {n1 n2 : Nat} (hn : n2 = n1) (x : Leap.SessionTheory.RecExit bev.fe n2),
        (hn ▸ x).arity = x.arity := by intro _ _ hn _; subst hn; rfl
    rw [hgo (congrArg Fin.val hgEq.symm).symm (⟨arity, t, Δ', κ'⟩ : Leap.SessionTheory.RecExit bev.fe g.val)] at h; exact h
  have hTargEq : ev.recTargetFin rIdx = t := by
    have h := congrArg Leap.SessionTheory.RecExit.target hRecEq
    have hgo : ∀ {n1 n2 : Nat} (hn : n2 = n1) (x : Leap.SessionTheory.RecExit bev.fe n2),
        (hn ▸ x).target = x.target := by intro _ _ hn _; subst hn; rfl
    rw [hgo (congrArg Fin.val hgEq.symm).symm (⟨arity, t, Δ', κ'⟩ : Leap.SessionTheory.RecExit bev.fe g.val)] at h; exact h
  have hidxF' : (fun i => (((((E₁.get .here).block.ctors s c).recursive rIdx).indices i).instSelf Head.here){(Level.param : Param (blockSig P b syn bev).nlevels → Level (blockSig P b syn bev).nlevels)}) =
      fun i => (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (ev.recIndices rIdx (i.cast (blockSig_allNindices_toSortIdx P b syn bev _)))).subst
        ((collapseSubst P ev gr.val gr.isLt.le).liftN (ev.recArity rIdx))).map stepSig).rename
        (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields gr.val) bev.fe.np)) (ev.recArity rIdx)) := by
    funext i; rw [Expr.instL_param]; exact support_posEntry_rec_idx P b syn bev s c rIdx i
  rw [htele, hidxF']
  exact support_posEntry_rec_congr P b syn bev s c gr g hgEq.symm (ev.recArity rIdx) arity hArityEq (ev.recTargetFin rIdx) t hTargEq
    (ev.recTele rIdx) Δ' (by
      have h1 : HEq (ev.recTele rIdx) (ev.recExit rIdx).tele := HEq.rfl
      have hgo : ∀ {n1 n2 : Nat} (hn : n1 = n2) (x : Leap.SessionTheory.RecExit bev.fe n2),
          HEq (hn ▸ x).tele x.tele := by intro _ _ hn _; subst hn; exact HEq.rfl
      have h2 : HEq (ev.recExit rIdx).tele Δ' := by
        rw [hRecEq]; exact hgo (congrArg Fin.val hgEq.symm) ⟨arity, t, Δ', κ'⟩
      exact h1.trans h2)
    (ev.recIndices rIdx) κ' (by
      have h1 : HEq (ev.recIndices rIdx) (ev.recExit rIdx).idx := HEq.rfl
      have hgo : ∀ {n1 n2 : Nat} (hn : n1 = n2) (x : Leap.SessionTheory.RecExit bev.fe n2),
          HEq (hn ▸ x).idx x.idx := by intro _ _ hn _; subst hn; exact HEq.rfl
      have h2 : HEq (ev.recExit rIdx).idx κ' := by
        rw [hRecEq]; exact hgo (congrArg Fin.val hgEq.symm) ⟨arity, t, Δ', κ'⟩
      exact h1.trans h2)

private theorem support_posEntry_rec_subEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let L := supportFinsT (syn.pubFields s c) g.val
    (fun v => (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _) v).rename
        (supportOrdEmb P b syn bev s c g L.length)) =
      Subst.comp
        (fun u => axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
          (Ren.toSubst (supportThin (np := bev.fe.np) L L.length (Nat.le_refl _)) u))
        (collapseSubst P ev g.val g.isLt.le) := by
  intro ev L
  funext u
  dsimp only [Subst.comp, Ren.toSubst]
  rw [show axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (.var (supportThin L L.length (Nat.le_refl _) u)) =
      .var (supportThin L L.length (Nat.le_refl _) u) from rfl, Expr.subst_var]
  exact supportCollapse_rename_eq_collapse P b syn bev s c hq g L.length (Nat.le_refl _) u

private theorem support_posEntry_rec_liftEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (d : Nat) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let L := supportFinsT (syn.pubFields s c) g.val
    Subst.comp
      (fun u => axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (((Ren.toSubst (ζ := famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
          (ℓ := syn.universes.length) (supportThin (np := bev.fe.np) L L.length (Nat.le_refl _))).liftN d) u))
      ((collapseSubst P ev g.val g.isLt.le).liftN d) =
    Subst.rename ((supportOrdEmb P b syn bev s c g L.length).liftN d)
      ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN d) := by
  intro ev L
  induction d with
  | zero => exact (support_posEntry_rec_subEq P b syn bev s c hq g).symm
  | succ d ihd =>
    funext v; cases v using Fin.lastCases with
    | last =>
      change (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (((Ren.toSubst (supportThin L L.length (Nat.le_refl _))).liftN d).lift (Fin.last _))).subst
          ((collapseSubst P ev g.val g.isLt.le).liftN d).lift =
        (((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN d).lift (Fin.last _)).rename
          (((supportOrdEmb P b syn bev s c g L.length).liftN d).lift)
      rw [Subst.lift_last, Subst.lift_last,
        show axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (.var (Fin.last _)) = .var (Fin.last _) from rfl,
        Expr.subst_var, Subst.lift_last, Expr.rename.var, Ren.lift_last]
    | cast v =>
      change (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (((Ren.toSubst (supportThin L L.length (Nat.le_refl _))).liftN d).lift v.castSucc)).subst
          ((collapseSubst P ev g.val g.isLt.le).liftN d).lift =
        (((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN d).lift v.castSucc).rename
          (((supportOrdEmb P b syn bev s c g L.length).liftN d).lift)
      have hihv := congrFun ihd v
      dsimp only [Subst.comp, Subst.rename] at hihv
      rw [Subst.lift_castSucc, Subst.lift_castSucc, axMap_wk, Expr.wk_subst_lift,
        hihv, Expr.wk, Expr.wkFrom, Expr.wk, Expr.wkFrom, Expr.rename_rename, Expr.rename_rename]
      congr 1; funext w; ext; simp [Ren.comp, Ren.wkFrom, w.isLt]

private theorem support_posEntry_rec_compLift {a b c e : Nat}
    (d : Nat) (ρ₁ : Ren a b) (ρ₂ : Ren b e) (ρ₃ : Ren b c) (ρ₄ : Ren c e)
    (hpt : ∀ w : Var b, (ρ₂ w).val = (ρ₄ (ρ₃ w)).val) :
    Ren.comp (ρ₄.liftN d) (Ren.comp (ρ₃.liftN d) (ρ₁.liftN d)) =
      (Ren.comp ρ₂ ρ₁).liftN d := by
  induction d with
  | zero => funext w; ext; exact (hpt (ρ₁ w)).symm
  | succ d ihd =>
    funext w; cases w using Fin.lastCases with
    | last =>
      change (ρ₄.liftN d).lift ((ρ₃.liftN d).lift ((ρ₁.liftN d).lift (Fin.last _))) =
        ((Ren.comp ρ₂ ρ₁).liftN d).lift (Fin.last _)
      rw [Ren.lift_last, Ren.lift_last, Ren.lift_last, Ren.lift_last]
    | cast w =>
      change (ρ₄.liftN d).lift ((ρ₃.liftN d).lift ((ρ₁.liftN d).lift w.castSucc)) =
        ((Ren.comp ρ₂ ρ₁).liftN d).lift w.castSucc
      rw [Ren.lift_castSucc, Ren.lift_castSucc, Ren.lift_castSucc, Ren.lift_castSucc]
      exact congrArg Fin.castSucc (congrFun ihd w)

private theorem support_posEntry_rec_paramsEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (arity : Nat)
    (rIdx : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length)
    (hidxEq : bev.fe.np + (((blockDecor P b syn bev).ctorPerm (.inl s) c).toMeta
        (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields.symm)).val =
        bev.fe.np + (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields.length + rIdx.val)
    (q : Fin (blockSig P b syn bev).nparams) :
    let L := supportFinsT (syn.pubFields s c) g.val
    (((Expr.var q : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams).wkN
      ((blockSig P b syn bev).ctors s c).nfields).wkN arity).rename
      ((Ren.comp (Fin.cast hidxEq.symm) (Fin.castAdd rIdx.val)).liftN arity) =
    (Expr.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ :
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length + arity)).rename
      ((Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g)) (supportOrdEmb P b syn bev s c g L.length)).liftN arity) := by
  intro L
  have hq1 : (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩ :
      Var (bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length + arity)) =
      (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ :
        Var (bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length)).castAdd arity := Fin.ext rfl
  rw [hq1, Expr.rename.var, ren_liftN_castAdd_apply,
    Expr.wkN_eq_rename, Expr.wkN_eq_rename, Expr.rename_rename, Expr.rename_rename, Expr.rename.var]
  apply congrArg Expr.var; ext
  simp only [Ren.comp, Ren.wkN, supportOrdEmb, q.isLt, ↓reduceDIte,
    ren_liftN_castAdd_apply, Fin.val_castAdd, Fin.val_cast, Fin.val_castLE]

private theorem support_posEntry_rec_indicesEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (arity : Nat) (t : Fin (b.types.length + syn.registry.length))
    (κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity))
    (κ' : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length (bev.fe.np + g.val + arity))
    (hκEq' : ∀ i, κ' i = (κ i).subst ((Ren.toSubst (supportThin (supportFinsT (syn.pubFields s c) g.val)
      (supportFinsT (syn.pubFields s c) g.val).length (Nat.le_refl _))).liftN arity))
    (rIdx : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length)
    (hidxEq : bev.fe.np + (((blockDecor P b syn bev).ctorPerm (.inl s) c).toMeta
        (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields.symm)).val =
        bev.fe.np + (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields.length + rIdx.val)
    (i : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t))) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let L := supportFinsT (syn.pubFields s c) g.val
    ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (κ' (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst
        ((collapseSubst P ev g.val g.isLt.le).liftN arity)).map stepSig).rename
        (Ren.liftN (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np)) arity)).rename
      ((Ren.comp (Fin.cast hidxEq.symm) (Fin.castAdd rIdx.val)).liftN arity) =
    (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (κ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst
        ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity)).map stepSig).rename
      ((Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g)) (supportOrdEmb P b syn bev s c g L.length)).liftN arity) := by
  intro ev stepSig L
  have hliftEq := support_posEntry_rec_liftEq P b syn bev s c hq g arity
  dsimp only at hliftEq
  rw [hκEq', ← axMap_subst, Expr.subst_subst, hliftEq, ← Expr.subst_rename, Expr.map_rename,
    Expr.rename_rename, Expr.rename_rename]
  congr 1
  exact support_posEntry_rec_compLift arity
    (supportOrdEmb P b syn bev s c g L.length)
    (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g))
    (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np))
    (Ren.comp (Fin.cast hidxEq.symm) (Fin.castAdd rIdx.val))
    (fun _ => rfl)

private theorem support_posEntry_rec_teleEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (arity : Nat)
    (Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity))
    (Δ' : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + g.val) (bev.fe.np + g.val + arity))
    (hΔEq' : Δ' = Ctx.substN (Ren.toSubst (supportThin (supportFinsT (syn.pubFields s c) g.val)
      (supportFinsT (syn.pubFields s c) g.val).length (Nat.le_refl _))) arity Δ)
    (rIdx : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).recFields.length)
    (hidxEq : bev.fe.np + (((blockDecor P b syn bev).ctorPerm (.inl s) c).toMeta
        (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields.symm)).val =
        bev.fe.np + (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields.length + rIdx.val) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let L := supportFinsT (syn.pubFields s c) g.val
    Ctx.renameN (Ren.comp (Ren.comp (Fin.cast hidxEq.symm) (Fin.castAdd rIdx.val))
        (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np)))
      ((collapseTele P ev g.val g.isLt.le Δ').map stepSig) =
    Ctx.renameN (Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g)) (supportOrdEmb P b syn bev s c g L.length))
      ((Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)).map stepSig) := by
  intro ev stepSig L
  have hsubEq := support_posEntry_rec_subEq P b syn bev s c hq g
  dsimp only at hsubEq
  rw [hΔEq', collapseTele, axMapCtx_substN, ctx_substN_substN, ← hsubEq,
    ← ctx_substN_rename_supp, ctx_map_renameN_supp, ctx_renameN_renameN_supp]
  exact congrArg (fun ρ => Ctx.renameN ρ _) (funext fun u => Fin.ext rfl)

private theorem support_posEntry_eq_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    SupportPosEntryEq P b syn bev s c hq g := by
  unfold SupportPosEntryEq
  intro I E₁ ev p gAr posCtx L
  have hArity : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have hgC : gAr.cast hArity = g := rfl
  have hcastEnt : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
      (h1 : bev.fe.np ≤ bev.fe.np + (p.toMeta gAr).val) (h2 : bev.fe.np + (p.toMeta gAr).val < n₂),
      Ctx.entry (G.castEnd hn) h1 h2 = Ctx.entry G h1 (hn ▸ h2) := by intro _ _ hn _ _ _; subst hn; rfl
  have hstRen := (bev.supported s c hq g).exit_ren
  rw [hExit] at hstRen
  have hrec : ev.isRec g = true := by
    have h := support_isRec_iff_exit_rec P b syn bev s c hq g; rw [hExit] at h; exact h
  have hordNe : ev.isRec g ≠ false := by rw [hrec]; decide
  have hrLt : (ev.recBefore g.val).length < ev.recFields.length := ev.recBefore_lt_recFields g hrec
  let rIdx : Fin ev.recFields.length := ⟨(ev.recBefore g.val).length, hrLt⟩
  have hfPosVal : (p.toMeta gAr).val = ev.ordFields.length + rIdx.val := by
    change (ev.stablePerm.toMeta gAr).val = _; simp [CtorEv.stablePerm, hgC, hordNe, rIdx]; rfl
  dsimp only [posCtx]
  rw [Ctx.entry_append_right _ _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np _) (Nat.add_lt_add_left (p.toMeta gAr).isLt bev.fe.np)]
  simp only [posFields, Env.allFieldTele, Ctor.fieldTele]
  rw [hcastEnt, Ctx.entry_append_right _ _ (Nat.le_add_right _ _)
    (by change bev.fe.np + ev.ordFields.length ≤ bev.fe.np + (p.toMeta gAr).val; omega)
    (by change bev.fe.np + (p.toMeta gAr).val < bev.fe.np + ev.ordFields.length + ev.recFields.length; have := rIdx.isLt; omega)]
  have hidxEq : bev.fe.np + (p.toMeta gAr).val = bev.fe.np + ev.ordFields.length + rIdx.val := by omega
  have hgo : ∀ {p1 p2 : Nat} (hp : p1 = p2)
      (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + ev.ordFields.length) (bev.fe.np + ev.ordFields.length + ev.recFields.length))
      (h1 : bev.fe.np + ev.ordFields.length ≤ p1) (h2 : p1 < bev.fe.np + ev.ordFields.length + ev.recFields.length),
      Ctx.entry G h1 h2 = (Ctx.entry G (hp ▸ h1) (hp ▸ h2)).rename (Fin.cast hp.symm) := by
    intro p1 p2 hp _ _ _; subst hp; exact (Expr.rename_id _).symm
  rw [hgo hidxEq]
  have hSubId : Fin.append (fun i : Fin (blockSig P b syn bev).nparams =>
        (Expr.var i : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams).wkN ((blockSig P b syn bev).ctors s c).nfields)
      (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0) = Subst.id := by
    funext v; cases v using Fin.addCases with
    | left q => simp [Fin.append_left, Expr.wkN_eq_rename, Subst.id]; rfl
    | right f => simp [Fin.append_right, Expr.boundVars, Subst.id]
  have hRecEnt : Ctx.entry (p := bev.fe.np + ev.ordFields.length + rIdx.val)
      (((E₁.get .here).block.ctors s c).recursiveFieldTeleAux (E₁.get .here).block .here Level.param
        (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields)
        (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0)
        ((blockSig P b syn bev).ctors s c).nrecFields le_rfl)
      (Nat.le_add_right _ _) (Nat.add_lt_add_left rIdx.isLt _) =
      ((((E₁.get .here).block.ctors s c).recursive rIdx).instantiatedType (E₁.get .here).block .here Level.param
        (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields) Subst.id).rename (Fin.castAdd rIdx.val) := by
    simp only [Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes]
    rw [hSubId, Expr.wkN_eq_rename]; rfl
  rw [hRecEnt, Expr.rename_rename]
  simp only [RecField.instantiatedType, RecField.instantiatedTelescope_id, RecField.instantiatedIndices_id,
    Ctx.instL_param, supportPosExpr, hExit, ctx_pi_rename_supp]
  cases hEvEx : ev.exit g with
  | ordinary _ _ => rw [hEvEx] at hstRen; exact False.elim hstRen
  | recursive arity' Δ' t' κ' hΔ' hconv' =>
    rw [hEvEx] at hstRen
    obtain ⟨rfl, rfl, hΔEq, hκEq⟩ := hstRen
    have hInstRw := support_posEntry_rec_inst P b syn bev s c hq g hExit hrec hEvEx
    rw [← ctx_pi_rename_supp, hInstRw, ctx_pi_rename_supp, ctx_renameN_renameN_supp]
    simp only [sortType_rename_supp]
    have hΔEq' : Δ' = Ctx.substN (Ren.toSubst (supportThin L L.length (Nat.le_refl _))) arity Δ :=
      (eq_of_heq hΔEq).symm
    have hκEq' : ∀ i, κ' i = (κ i).subst ((Ren.toSubst (supportThin L L.length (Nat.le_refl _))).liftN arity) :=
      fun i => (eq_of_heq (hκEq i)).symm
    congr 1
    · congr 1
      · exact funext (support_posEntry_rec_paramsEq P b syn bev s c g arity rIdx hidxEq)
      · exact funext (support_posEntry_rec_indicesEq P b syn bev s c hq g arity t κ κ' hκEq' rIdx hidxEq)
    · exact support_posEntry_rec_teleEq P b syn bev s c hq g arity Δ Δ' hΔEq' rIdx hidxEq

/-- Syntactic identity relating `posCtx.entry` at `(p.toMeta g).val` to `supportPosExpr` renamed
by `Ren.comp (Fin.castLE _) (supportOrdEmb ... L.length)`. -/
theorem support_posEntry_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    let gAr := g.cast ev.ordFields_add_recFields.symm
    let posCtx := (E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c
    let L := supportFinsT (syn.pubFields s c) g.val
    posCtx.entry (p := bev.fe.np + (p.toMeta gAr).val) (Nat.zero_le _)
        (Nat.add_lt_add_left (p.toMeta gAr).isLt bev.fe.np) =
      (supportPosExpr P b syn bev s c hq g).rename
        (Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g))
          (supportOrdEmb P b syn bev s c g L.length)) := by
  cases hExit : (bev.supported s c hq g).exit with
  | ordinary O hconv => exact support_posEntry_eq_ord P b syn bev s c hq g hExit
  | recursive arity Δ t κ hΔ hconv => exact support_posEntry_eq_rec P b syn bev s c hq g hExit

private theorem support_posExpr_ord_reads (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {O : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡ O : .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .ordinary O hconv) :
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let j := Fin.castAdd r s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    let hboundG : ∀ i' : Fin L.length, i'.val < L.length → (L.get i').val < g.val := fun i' _ => (L.get i').isLt
    let inclG := supportInclPrefix bev.fe.np g.val L.length g.val L (Nat.le_refl _) hboundG
    let tO : OpenTerm := OpenTermH.bindRaw false
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
      (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
    syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .ordinary ∧
    Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (bev.fe.paramsUp (p + r) ++ teleTake ev.Φ g.val g.isLt.le))
      (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst) (bev.fe.np + g.val))
      (OpenTerm.close bev.priv tO) (O.rename inclG) := by
  intro p r L j cExp ev hboundG inclG tO
  have hord : ev.isRec g = false := by
    have h := support_isRec_iff_exit_rec P b syn bev s c hq g; rw [hExit] at h; exact h
  have hrenEq : O.rename inclG = ev.ordValAux g hord := by
    have hren := (bev.supported s c hq g).exit_ren; rw [hExit] at hren
    cases hEvEx : ev.exit g with
    | recursive _ _ _ _ _ _ => rw [hEvEx] at hren; exact False.elim hren
    | ordinary Ofull hconvF =>
      rw [hEvEx] at hren
      have hValF : ev.ordValAux g hord = Ofull := by
        unfold CtorEv.ordValAux; split
        · rename_i _ _ hE; rw [hEvEx] at hE; cases hE; rfl
        · rename_i hE; rw [hEvEx] at hE; cases hE
      rw [hValF, ← hren, ← Expr.subst_vars]; congr 1
  have hExRead := bev.reads.2.2.1 j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  dsimp only at hExRead
  have hsOrd : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .ordinary := by
    cases hs : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ with
    | ordinary => rfl
    | recursive _ _ =>
      rw [hs] at hExRead
      cases hEvEx : ev.exit g with
      | ordinary _ _ => simp [ev, hEvEx] at hExRead
      | recursive _ _ _ _ _ _ => simp [CtorEv.isRec, hEvEx] at hord
  rw [hsOrd] at hExRead
  refine ⟨hsOrd, ?_⟩
  rw [hrenEq]
  cases hEvEx : ev.exit g with
  | recursive _ _ _ _ _ _ => simp [CtorEv.isRec, hEvEx] at hord
  | ordinary Ofull hconvF =>
    have hValF : ev.ordValAux g hord = Ofull := by
      unfold CtorEv.ordValAux; split
      · rename_i _ _ hE; rw [hEvEx] at hE; cases hE; rfl
      · rename_i hE; rw [hEvEx] at hE; cases hE
    rw [hValF]
    have hEq' : (bev.ctor j cExp).exit ⟨g.val, g.isLt⟩ = .ordinary Ofull hconvF := hEvEx
    rw [hEq'] at hExRead; exact hExRead.1

private theorem support_posExpr_ord_unrename (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {O : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡ O : .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .ordinary O hconv) :
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let j := Fin.castAdd r s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let tO : OpenTerm := OpenTermH.bindRaw false
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
      (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
    syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .ordinary ∧
    Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) L.length (Nat.le_refl _) ++
        (.nil : Ctx (famAxSigs P.ζ syn.universes.length (p + r)) syn.universes.length (bev.fe.np + L.length) (bev.fe.np + L.length))))
      (localMapT (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g L.length) (bev.fe.np + L.length))
      (OpenTerm.close bev.priv tO) O := by
  intro p r L j cExp tO
  have hEnvExp : EnvWF bev.fe.expEnv := bev.fe.expEnv_envWF P.wf
  have hMonoL : ∀ (i₁ i₂ : Fin L.length), i₁ < i₂ → (L.get i₁).val < (L.get i₂).val :=
    supportFinsT_strictMono (syn.pubFields s c) g.val
  have hΓ_exp_wf := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
  have hboundG : ∀ i' : Fin L.length, i'.val < L.length → (L.get i').val < g.val := fun i' _ => (L.get i').isLt
  obtain ⟨hsOrd, hRdFull⟩ := support_posExpr_ord_reads P b syn bev s c hq g hExit
  have ⟨hArgsCl, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have htO_cl : (OpenTerm.close bev.priv tO).ClosedAt 0 :=
    openTerm_close_closedAt bev.priv (openTerm_closedAt_bindRaw hArgsCl hTailCl)
  refine ⟨hsOrd, ?_⟩
  have hOpen := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
  have hNdFull : (syn.P.map Prod.fst ++ (syn.fields j cExp).map Prod.fst ++ []).Nodup := by
    simpa [List.append_nil] using hOpen.2.2.2.2.1
  have hNdBound : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++ []).Nodup :=
    hNdFull.sublist (List.Sublist.append (List.Sublist.append (List.Sublist.refl _) ((List.take_sublist g.val _).map _)) (List.Sublist.refl _))
  have ⟨hφ1, hφ2⟩ := supportInclPrefix_localMapT P b syn bev hlay s c g L.length (Nat.le_refl _)
    g.val g.isLt.le hboundG ([] : List Nat) 0 rfl hNdBound
  rw [teleTake_full, Tele.append_nil]
  exact reads_unrename hEnvExp
    (supportInclPrefix_inj bev.fe.np g.val L.length g.val L (Nat.le_refl _) hboundG hMonoL)
    (Nat.zero_le _)
    (by rw [localTele_ofCtx_toCtx]; exact hΓ_exp_wf)
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hconv.right)
    (term_toOpen_closedAt htO_cl)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun x v₁ v₂ h1 h2 => hφ1 x v₁ v₂ (by simpa [List.append_nil] using h1) (by simpa [List.append_nil] using h2))
    (fun x v₁ v₂ h2 heq => by simpa [List.append_nil] using hφ2 x v₁ v₂ (by simpa [List.append_nil] using h2) heq)
    hRdFull

/-- Conversion of `extMap (sv g).dom` to `(supportPosExpr g).subst toSupportPrefix` for an ordinary field `g`. -/
private theorem support_posExpr_conv_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {O : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡ O : .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .ordinary O hconv) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    E₁[extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g)] ⊢
      extMap P b syn bev (bev.support s c hq g).dom ≡
      (supportPosExpr P b syn bev s c hq g).subst (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)) typ := by
  intro I E₁ p r L
  let j := Fin.castAdd r s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hΓ_exp_wf := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
  have hΓ_wf : E₁[extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g)] ⊢ ok :=
    extMap_ctxWF P b syn bev hlay hΓ_exp_wf
  have hSubL := support_ordPhase P b syn bev hlay s c hq g L.length (Nat.le_refl _)
  rw [teleTake_full] at hSubL
  have h1 := (extMap_typeEq P b syn bev hlay (.single ⟨ev.u g, hconv⟩)).mono (K₂ := .all) (fun _ _ _ => trivial)
  have hboundG : ∀ i' : Fin L.length, i'.val < L.length → (L.get i').val < g.val := fun i' _ => (L.get i').isLt
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  let tO : OpenTerm := OpenTermH.bindRaw false
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
      (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)
  have ⟨hArgsCl, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have htO_cl : (OpenTerm.close bev.priv tO).ClosedAt 0 :=
    openTerm_close_closedAt bev.priv (openTerm_closedAt_bindRaw hArgsCl hTailCl)
  obtain ⟨hsOrd, hRdS⟩ := support_posExpr_ord_unrename P b syn bev hlay s c hq g hExit
  have ⟨hArgsAv, hTailAv⟩ := primary_fieldWalk_avoidsPriv_args_tail P b syn bev hlay s c
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have htO_avP : tO.AvoidsPriv bev.priv := avoidsPriv_bindRaw hArgsAv hTailAv
  have hTailClean := hWalk.2.1; rw [hsOrd] at hTailClean
  have htO_men : OpenTerm.mentions _ tO = false :=
    openTerm_mentions_bindRaw_false
      (fun a ha => (openTerm_fieldWalk_avoid_indep hWalk.1 a ha).1) hTailClean.1
  have htO_indep : ∀ y ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) g.val, tO.freeIn y = false :=
    fun y hy => openTerm_freeIn_bindRaw_false
      (fun a ha => (openTerm_fieldWalk_avoid_indep hWalk.1 a ha).2 y hy) (hTailClean.2 y hy)
  have htO_av := avoidsPriv_close_avoidsNames P b syn bev tO htO_avP htO_men
  have ⟨hFrCol, hPhiEq⟩ := supportOrdLocalMap_spec P b syn bev hlay s c hq g L.length (Nat.le_refl _)
    0 ([] : List Nat) tO g.val hboundG htO_indep
  rw [List.append_nil] at hFrCol hPhiEq
  have hClean := clean_extMap_eq_supportCollapse P b syn bev hlay s c hq g L.length (Nat.le_refl _)
    (d := 0) (k := 0) (Δ := .nil) (Γ := extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g))
    (ρ_exp := Subst.id) (σ_col := toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _))
    (φ₁ := localMapT (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g L.length) (bev.fe.np + L.length))
    (φ₂ := supportOrdLocalMap P b syn bev s c g L.length (Nat.le_refl _) 0
      (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g L.length))
    (t := OpenTerm.close bev.priv tO) (e := O) (T := .sort (ev.u g))
    hE₁ hΓ_wf .nil
    (by rw [teleTake_full, Tele.append_nil]; exact SubstWF.id hΓ_wf)
    (by simpa only [axMapCtx, Tele.map, Ctx.substN, Tele.append_nil] using hSubL)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (term_toOpen_closedAt htO_cl)
    hFrCol
    (fun x v₁ v₂ h1 h2 => Or.inl (hPhiEq x v₁ v₂ h1 h2))
    htO_av hRdS (by rw [teleTake_full, Tele.append_nil]; exact hconv.right)
  rw [Expr.subst_id, Expr.subst_id] at hClean
  have hPosEq : supportPosExpr P b syn bev s c hq g =
      ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) O).subst
        (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _))).map stepSig := by
    unfold supportPosExpr; dsimp only; rw [hExit]
  rw [hPosEq]
  exact h1.trans (.single ⟨ev.u g, hClean⟩)

private theorem support_rec_collapsed_args (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)} :
    let L := supportFinsT (syn.pubFields s c) g.val
    Subst.comp
          (fun u => axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
            (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ u))
          ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity) =
        Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _))
          (fun i => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (κ i)).subst
            ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity)) := by
  intro L
  let σ := (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity
  let ps : Fin bev.fe.np → Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + L.length + arity) :=
    paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  let collapse := fun e => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) e).subst σ
  have hparams : (fun q => collapse (ps q)) =
      (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _)) := by
    funext q
    change σ (Fin.castLE (Nat.le_trans (Nat.le_add_right bev.fe.np L.length) (Nat.le_add_right _ arity)) q) = .var _
    have hqCast : Fin.castLE (Nat.le_trans (Nat.le_add_right bev.fe.np L.length) (Nat.le_add_right _ arity)) q =
        (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ : Var (bev.fe.np + L.length)).castAdd arity := Fin.ext rfl
    unfold σ
    rw [hqCast, subst_liftN_castAdd_rename, supportCollapseSubst_param]
    rfl
  change (fun u => collapse (Fin.append ps κ u)) = _
  rw [Fin.append_comp ps κ collapse, hparams]

/-- Collapsing the recursive exit body in `supportOrdCtx ++ Δ_col` yields both the `extTerm` β-reduction
to `sortType` (in `DefeqNoRec`) and the typing of `sortType` at `.sort I.level`. Used by both
`support_posExpr_conv_rec` (Section 5b) and `blockOf_propProj_here` (Section 6). -/
private theorem support_rec_body_beta (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (_hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let Γcol := supportOrdCtx P b syn bev s c hq g L.length (Nat.le_refl _) ++
      Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)
    let psCol : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length + arity) :=
      fun q => .var ⟨q.val, by omega⟩
    let κCol : Fin ((blockSig P b syn bev).allNindices (toSortIdx p r t)) →
        Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
          (bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length + arity) :=
      fun i => ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (κ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst
        ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity)).map stepSig
    TeleWF P.E (fun _ => True)
      (supportOrdCtx P b syn bev s c hq g L.length (Nat.le_refl _))
      (Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)) ∧
    DefeqNoRec P.E I (Γcol.map stepSig)
      (((extTerm P b syn bev t Level.param).wkClosed (n := bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length + arity)).apps
        (Fin.append psCol (fun i => κCol (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))))
      ((E₁.get .here).block.sortType .here (toSortIdx p r t) Level.param psCol κCol)
      (.sort I.level) := by
  intro I E₁ p r L stepSig Γcol psCol κCol
  have hΓ_exp_wf := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
  have hΓΔ_exp_wf : bev.fe.expEnv[(bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) ++ Δ] ⊢ ok :=
    hΔ.appendCtxWF hΓ_exp_wf
  have ⟨hΓSO_wf, hσCol⟩ := supportCollapseSubst_wf P b syn bev hlay s c hq g L.length (Nat.le_refl _)
  rw [teleTake_full] at hσCol
  have hΔcol_ax : TeleWF P.E (fun _ => True)
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
        (bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g))
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ) :=
    axInst_teleWF (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele_teleWF hΔ)
  have hΔcol_wf : TeleWF P.E (fun _ => True)
      (supportOrdCtx P b syn bev s c hq g L.length (Nat.le_refl _))
      (Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)) :=
    teleWFR_substN hσCol hΔcol_ax
  refine ⟨hΔcol_wf, ?_⟩
  have hσColLift : P.E[Γcol] ⊢
      (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity ⊣
      axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe)
        ((bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) ++ Δ) := by
    rw [axMapCtx_append]
    exact SubstEqR.liftN hΔcol_ax hσCol
  obtain ⟨uB, hBodyExp⟩ := pi_body_sort hconv.right
  have ⟨hArgsExp, _⟩ := famAx_apps_inv P.wf bev.fe (bev.fe.exp_to_tele_ctxWF hΓΔ_exp_wf)
    t (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ
    (bev.fe.exp_to_tele hBodyExp)
  have hSubColP : SubstWF P.E (bev.fe.params ++ bev.fe.indices t) Γcol
      (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _))
        (fun i => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (κ i)).subst
          ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity))) := by
    intro w
    have hw := (axInst_sound (formerCollapseInst P bev.fe) (hArgsExp w)).substitution hσColLift
    have hctxGet : axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length (p + r))).get w) =
        (bev.fe.params ++ bev.fe.indices t).get w := by
      rw [Ctx.get_map, axMap_of_prefix]
      exact (Expr.functor syn.universes.length _).map_id_apply P.ζ _
    have hsubEq := support_rec_collapsed_args P b syn bev s c hq g (κ := κ)
    change P.E[Γcol] ⊢
      (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ w)).subst
        ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity) :
      (axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        ((((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length (p + r))).get w).subst
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ))).subst
        ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity) at hw
    rw [← axMap_subst, hctxGet, Expr.subst_subst, hsubEq] at hw
    exact congrFun hsubEq w ▸ hw
  have hSubColNoRec : SubstWFR E₁ .noRec ((bev.fe.params ++ bev.fe.indices t).map stepSig) (Γcol.map stepSig)
      (Fin.append psCol (fun i => κCol (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))) := by
    let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
    have hMaps : HeadRuleSet.MapsTo preStep.sigs .all
        (HeadRuleSet.noRec (ζ₀ := P.ζ) (ι := blockSig P b syn bev)) :=
      fun _ _ _ => trivial
    intro w
    have hw := DefeqR.map preStep hMaps (hSubColP w)
    have hps : preStep.sigs = stepSig := rfl
    rw [hps, Expr.map_subst, ← Ctx.get_map] at hw
    have hmapSub : Subst.map stepSig
        (Fin.append (fun q : Fin bev.fe.np => (.var ⟨q.val, by omega⟩ : Expr P.ζ syn.universes.length _))
          (fun i => (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (κ i)).subst
            ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity))) =
        Fin.append psCol (fun i => κCol (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm)) := by
      unfold Subst.map
      rw [Fin.append_comp]
      congr 1
    rw [hmapSub, show Expr.map stepSig _ = _ from congrFun hmapSub w] at hw
    exact hw
  exact extTerm_apps_defeqNoRec P b syn bev hlay t psCol κCol hSubColNoRec

private theorem supportInclPrefix_full {np g : Nat} (L : List (Fin g))
    (hbound : ∀ i : Fin L.length, i.val < L.length → (L.get i).val < g) :
    supportInclPrefix np g L.length g L (Nat.le_refl _) hbound = supportThin L L.length (Nat.le_refl _) := by
  funext v
  by_cases hv : v.val < np <;> simp only [supportInclPrefix, supportThin, hv, ↓reduceDIte]

private theorem support_rec_source_exit (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    let j := Fin.castAdd syn.registry.length s
    let cExp := c.cast (bev.dims_prim_ctors s)
    let ev := bev.ctor j cExp
    let L := supportFinsT (syn.pubFields s c) g.val
    ∃ (Δ' : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length (bev.fe.np + g.val) (bev.fe.np + g.val + arity))
      (κ' : Fin (bev.fe.nidx t) → Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length (bev.fe.np + g.val + arity))
      (hΔ' : _) (hconv' : _) (tSyn : Fin b.types.length ⊕ Fin syn.registry.length)
      (idxSyn : List OpenTerm),
      ev.exit g = .recursive arity Δ' t κ' hΔ' hconv' ∧
      syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .recursive tSyn idxSyn ∧
      Δ' = Ctx.substN (Ren.toSubst (supportThin L L.length (Nat.le_refl _))) arity Δ ∧
      (∀ i, κ' i = (κ i).subst ((Ren.toSubst (supportThin L L.length (Nat.le_refl _))).liftN arity)) := by
  intro j cExp ev L
  have hExRead := bev.reads.2.2.1 j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  dsimp only at hExRead
  have hstRen := (bev.supported s c hq g).exit_ren
  rw [hExit] at hstRen
  cases hEvEx : ev.exit g with
  | ordinary _ _ => rw [hEvEx] at hstRen; exact False.elim hstRen
  | recursive arity' Δ' t' κ' hΔ' hconv' =>
    rw [hEvEx] at hstRen
    obtain ⟨rfl, rfl, hΔEq, hκEq⟩ := hstRen
    cases hs : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ with
    | ordinary =>
      rw [hs] at hExRead
      have he : (bev.ctor j cExp).exit ⟨g.val, g.isLt⟩ = .recursive arity Δ' t κ' hΔ' hconv' := hEvEx
      rw [he] at hExRead
      exact False.elim hExRead
    | recursive tSyn idxSyn =>
      exact ⟨Δ', κ', hΔ', hconv', tSyn, idxSyn, rfl, rfl,
        (eq_of_heq hΔEq).symm, fun i => (eq_of_heq (hκEq i)).symm⟩

private theorem support_posExpr_conv_rec_tele_entry (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let Δ₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + L.length) (bev.fe.np + L.length + arity) :=
      extMapCtx P b syn bev Δ
    let Δ₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + L.length) (bev.fe.np + L.length + arity) :=
      Ctx.substN (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)) arity
        ((Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
          (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)).map stepSig)
    let Γ_S := bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g
    let Γ₁ := extMapCtx P b syn bev Γ_S
    ∀ (k : Nat) (hk : k + 1 ≤ arity),
          E₁[Γ₁ ++ teleTake Δ₁ k (Nat.le_of_succ_le hk)] ⊢
            (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN k ⊣
            (supportOrdCtx P b syn bev s c hq g L.length (Nat.le_refl _) ++
              teleTake (Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
                (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)) k (Nat.le_of_succ_le hk)).map stepSig →
      E₁[Γ₁ ++ teleTake Δ₁ k (Nat.le_of_succ_le hk)] ⊢
        teleAt Δ₁ ⟨k, hk⟩ ≡ teleAt Δ₂ ⟨k, hk⟩ typ := by
  intro I E₁ p r L stepSig Δ₁ Δ₂ Γ_S Γ₁
  let j := Fin.castAdd r s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hEnvExp : EnvWF bev.fe.expEnv := bev.fe.expEnv_envWF P.wf
  have hMonoL : ∀ (i₁ i₂ : Fin L.length), i₁ < i₂ → (L.get i₁).val < (L.get i₂).val :=
    supportFinsT_strictMono (syn.pubFields s c) g.val
  have hΓ_exp_wf := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
  have hΓ_wf : E₁[extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g)] ⊢ ok :=
    extMap_ctxWF P b syn bev hlay hΓ_exp_wf
  have hboundG : ∀ i' : Fin L.length, i'.val < L.length → (L.get i').val < g.val := fun i' _ => (L.get i').isLt
  let inclG := supportInclPrefix bev.fe.np g.val L.length g.val L (Nat.le_refl _) hboundG
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hExRead := bev.reads.2.2.1 j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  dsimp only at hExRead
  obtain ⟨Δ', κ', hΔ', hconv', tSyn, idxSyn, hEvEx, hs, hΔEq', _⟩ :=
    support_rec_source_exit P b syn bev s c hq g hExit
  have hEvEx' : (bev.ctor j cExp).exit ⟨g.val, g.isLt⟩ = .recursive arity Δ' t κ' hΔ' hconv' := hEvEx
  rw [hs, hEvEx'] at hExRead
  obtain ⟨hArgsLen, htEq, hArgsRd, hIdxRd⟩ := hExRead
  have ⟨hArgsAv, hTailAv⟩ := primary_fieldWalk_avoidsPriv_args_tail P b syn bev hlay s c
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have ⟨hArgsCl, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  let args := syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hΔ₁_wf : TeleWF E₁ (fun _ => True) Γ₁ Δ₁ :=
    teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (extMap_teleWF P b syn bev hlay hΔ)
  intro k hk hSubK
  have hkLt : k < arity := hk
  have hΓk_wf : E₁[Γ₁ ++ teleTake Δ₁ k (Nat.le_of_succ_le hk)] ⊢ ok :=
    (teleWF_teleTake hΔ₁_wf k (Nat.le_of_succ_le hk)).appendCtxWF hΓ_wf
  have hΓk_exp_wf : bev.fe.expEnv[Γ_S ++ teleTake Δ k (Nat.le_of_succ_le hk)] ⊢ ok :=
    (teleWF_teleTake hΔ k (Nat.le_of_succ_le hk)).appendCtxWF hΓ_exp_wf
  obtain ⟨uk, htk_exp⟩ := teleWF_teleAt hΔ ⟨k, hkLt⟩
  have hArgsLen' : args.length = arity := hArgsLen
  have hArgRdFull := hArgsRd ⟨k, hkLt⟩ (by omega)
  have hrenD : (teleAt Δ ⟨k, hkLt⟩).rename (inclG.liftN k) = teleAt Δ' ⟨k, hkLt⟩ := by
    rw [hΔEq', teleAt_substN, ← Expr.subst_vars]; congr 1
    have hIncl : inclG = supportThin L L.length (Nat.le_refl _) := supportInclPrefix_full L hboundG
    rw [hIncl]
    exact (Subst.liftN_vars (supportThin L L.length (Nat.le_refl _)) k).symm
  have hNdK : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
      (args.take k).map Prod.fst).Nodup :=
    hWalk.2.2.1.sublist (List.Sublist.append (List.Sublist.refl _) ((List.take_sublist k _).map _))
  have ⟨hφ1, hφ2⟩ := supportInclPrefix_localMapT P b syn bev hlay s c g L.length (Nat.le_refl _)
    g.val g.isLt.le hboundG ((args.take k).map Prod.fst) k (by simp [args, hArgsLen, Nat.le_of_lt hkLt]) hNdK
  have hArgCl : (OpenTerm.close bev.priv (args[k]'(by omega)).2).ClosedAt 0 :=
    openTerm_close_closedAt bev.priv (hArgsCl _ (List.getElem_mem _))
  have hArgRdS : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) L.length (Nat.le_refl _) ++ teleTake Δ k (Nat.le_of_succ_le hk)))
      (localMapT (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g L.length ++ (args.take k).map Prod.fst) (bev.fe.np + L.length + k))
      (OpenTerm.close bev.priv (args[k]'(by omega)).2) (teleAt Δ ⟨k, hkLt⟩) := by
    rw [teleTake_full]
    exact reads_unrename hEnvExp
      (ren_liftN_inj (supportInclPrefix_inj bev.fe.np g.val L.length g.val L (Nat.le_refl _) hboundG hMonoL) k)
      (Nat.zero_le _)
      (by rw [localTele_ofCtx_toCtx]; exact hΓk_exp_wf)
      (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact htk_exp)
      (term_toOpen_closedAt hArgCl)
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
      hφ1 hφ2 (by rw [hrenD]; exact hArgRdFull.1)
  have hArgAv := avoidsPriv_close_avoidsNames P b syn bev (args[k]'(by omega)).2
    (hArgsAv _ (List.getElem_mem _))
    (openTerm_fieldWalk_avoid_indep hWalk.1 _ (List.getElem_mem _)).1
  have hArgIndep : ∀ y ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) g.val,
      (args[k]'(by omega)).2.freeIn y = false :=
    fun y hy => (openTerm_fieldWalk_avoid_indep hWalk.1 _ (List.getElem_mem _)).2 y hy
  obtain ⟨hFrCol, hPhiEq⟩ := supportOrdLocalMap_spec P b syn bev hlay s c hq g L.length (Nat.le_refl _)
    k ((args.take k).map Prod.fst) (args[k]'(by omega)).2 g.val hboundG hArgIndep
  have hCleanK := clean_extMap_eq_supportCollapse P b syn bev hlay s c hq g L.length (Nat.le_refl _)
    (d := 0) (k := k) (Δ := teleTake Δ k (Nat.le_of_succ_le hk))
    (Γ := Γ₁ ++ teleTake Δ₁ k (Nat.le_of_succ_le hk))
    (ρ_exp := Subst.id) (σ_col := (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN k)
    (φ₁ := localMapT (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g L.length ++ (args.take k).map Prod.fst) (bev.fe.np + L.length + k))
    (φ₂ := supportOrdLocalMap P b syn bev s c g L.length (Nat.le_refl _) k
      (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g L.length ++ (args.take k).map Prod.fst))
    (t := OpenTerm.close bev.priv (args[k]'(by omega)).2) (e := teleAt Δ ⟨k, hkLt⟩) (T := .sort uk)
    hE₁ hΓk_wf (by rw [teleTake_full]; exact teleWF_teleTake hΔ k (Nat.le_of_succ_le hk))
    (by rw [teleTake_full, extMapCtx, axMapCtx_append, axMapCtx_teleTake]; exact SubstWF.id hΓk_wf)
    (by
      have hmapEq : (supportOrdCtx P b syn bev s c hq g L.length (Nat.le_refl _) ++
          Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) k
            (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) (teleTake Δ k (Nat.le_of_succ_le hk)))).map stepSig =
          (supportOrdCtx P b syn bev s c hq g L.length (Nat.le_refl _) ++
            teleTake (Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
              (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)) k (Nat.le_of_succ_le hk)).map stepSig := by
        rw [teleTake_substN, axMapCtx_teleTake]
      rwa [hmapEq])
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (term_toOpen_closedAt hArgCl)
    hFrCol
    (fun x v₁ v₂ h1 h2 => Or.inl (hPhiEq x v₁ v₂ h1 h2))
    hArgAv hArgRdS (by rw [teleTake_full]; exact htk_exp)
  dsimp only at hCleanK
  rw [Expr.subst_id, Expr.subst_id] at hCleanK
  have htk₁ : teleAt Δ₁ ⟨k, hkLt⟩ = extMap P b syn bev (teleAt Δ ⟨k, hkLt⟩) := axMapCtx_teleAt _ _ _ _
  have htk₂ : teleAt Δ₂ ⟨k, hkLt⟩ =
      (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (teleAt Δ ⟨k, hkLt⟩)).subst
        ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN k)).map stepSig).subst
        ((toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN k) := by
    unfold Δ₂
    rw [teleAt_substN, teleAt_map_supp, teleAt_substN, axMapCtx_teleAt]
  rw [htk₁, htk₂]; exact .single ⟨uk, hCleanK⟩

private theorem support_posExpr_conv_rec_tele (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let Δ₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + L.length) (bev.fe.np + L.length + arity) :=
      extMapCtx P b syn bev Δ
    let Δ₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + L.length) (bev.fe.np + L.length + arity) :=
      Ctx.substN (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)) arity
        ((Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
      (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)).map stepSig)
    let Γ_S := bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g
    let Γ₁ := extMapCtx P b syn bev Γ_S
    ∀ (k : Nat) (hk : k ≤ arity),
      CtxEquiv E₁ (Γ₁ ++ teleTake Δ₁ k hk) (Γ₁ ++ teleTake Δ₂ k hk) ∧
      E₁[Γ₁ ++ teleTake Δ₁ k hk] ⊢
        (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN k ⊣
        (supportOrdCtx P b syn bev s c hq g L.length (Nat.le_refl _) ++
          teleTake (Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
            (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)) k hk).map stepSig := by
  intro I E₁ p r L stepSig Δ₁ Δ₂ Γ_S Γ₁
  have hΓ_exp_wf := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
  have hΓ_wf : E₁[Γ₁] ⊢ ok := extMap_ctxWF P b syn bev hlay hΓ_exp_wf
  have hSubL := support_ordPhase P b syn bev hlay s c hq g L.length (Nat.le_refl _)
  rw [teleTake_full] at hSubL
  have hΔ₁_wf : TeleWF E₁ (fun _ => True) Γ₁ Δ₁ :=
    teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (extMap_teleWF P b syn bev hlay hΔ)
  intro k
  induction k with
  | zero =>
    intro _
    simp only [teleTake_zero, Tele.append_nil, Subst.liftN]
    exact ⟨ctxEquiv_refl hΓ_wf, hSubL⟩
  | succ k ih =>
    intro hk
    obtain ⟨hEqK, hSubK⟩ := ih (Nat.le_of_succ_le hk)
    have hkLt : k < arity := hk
    have hΓk_wf : E₁[Γ₁ ++ teleTake Δ₁ k (Nat.le_of_succ_le hk)] ⊢ ok :=
      (teleWF_teleTake hΔ₁_wf k (Nat.le_of_succ_le hk)).appendCtxWF hΓ_wf
    have hΓk_exp_wf : bev.fe.expEnv[Γ_S ++ teleTake Δ k (Nat.le_of_succ_le hk)] ⊢ ok :=
      (teleWF_teleTake hΔ k (Nat.le_of_succ_le hk)).appendCtxWF hΓ_exp_wf
    obtain ⟨uk, htk_exp⟩ := teleWF_teleAt hΔ ⟨k, hkLt⟩
    have htk₁ : teleAt Δ₁ ⟨k, hkLt⟩ = extMap P b syn bev (teleAt Δ ⟨k, hkLt⟩) := axMapCtx_teleAt _ _ _ _
    have htk₂ : teleAt Δ₂ ⟨k, hkLt⟩ =
        (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (teleAt Δ ⟨k, hkLt⟩)).subst
          ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN k)).map stepSig).subst
          ((toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN k) := by
      simp only [Δ₂, teleAt_substN, teleAt_map_supp, axMapCtx_teleAt]
    have hConvK := support_posExpr_conv_rec_tele_entry P b syn bev hlay s c hq g hExit k hk hSubK
    have hStep₁ : E₁[Γ₁ ++ teleTake Δ₁ k (Nat.le_of_succ_le hk)] ⊢
        teleAt Δ₁ ⟨k, hkLt⟩ : .sort uk := by
      have h1 := (extMap_defeq P b syn bev hlay htk_exp).mono (K₂ := .all) (fun _ _ _ => trivial)
      rw [extMapCtx, axMapCtx_append, axMapCtx_teleTake] at h1
      rwa [htk₁]
    have hΓk1_wf : E₁[(Γ₁ ++ teleTake Δ₁ k (Nat.le_of_succ_le hk)).snoc (teleAt Δ₁ ⟨k, hkLt⟩)] ⊢ ok :=
      hΓk_wf.snoc ⟨uk, hStep₁⟩
    rw [teleTake_succ Δ₁ ⟨k, hkLt⟩, teleTake_succ Δ₂ ⟨k, hkLt⟩]
    refine ⟨.snoc hEqK hConvK, ?_⟩
    rw [teleTake_succ _ ⟨k, hkLt⟩, Tele.append_snoc]
    have hsubLift : E₁[(Γ₁ ++ teleTake Δ₁ k (Nat.le_of_succ_le hk)).snoc (teleAt Δ₁ ⟨k, hkLt⟩)] ⊢
        ((toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN k).lift ⊣
        ((supportOrdCtx P b syn bev s c hq g L.length (Nat.le_refl _) ++
          teleTake (Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
            (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)) k (Nat.le_of_succ_le hk)).map stepSig).snoc
          ((teleAt (Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
            (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)) ⟨k, hkLt⟩).map stepSig) := by
      intro w; cases w using Fin.lastCases with
      | last =>
        rw [Subst.lift_last, Ctx.get_last, Expr.wk_subst_lift]
        have hvar := hΓk1_wf.var (Fin.last (bev.fe.np + L.length + k))
        rw [Ctx.get_last] at hvar
        have hConvWk := typeEq_wk_snoc (teleAt Δ₁ ⟨k, hkLt⟩) hConvK
        rw [htk₂] at hConvWk
        have hteleEq : (teleAt (Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
            (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)) ⟨k, hkLt⟩).map stepSig =
          ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (teleAt Δ ⟨k, hkLt⟩)).subst
            ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN k)).map stepSig := by
          simp only [teleAt_substN, axMapCtx_teleAt]
        rw [hteleEq]
        exact typeEqR_retype hConvWk hvar
      | cast u =>
        rw [Subst.lift_castSucc, ctx_get_snoc_castSucc, Expr.wk_subst_lift]
        exact (hSubK u).wk (teleAt Δ₁ ⟨k, hkLt⟩)
    exact hsubLift

private theorem support_posExpr_conv_rec_index (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let Δ₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + L.length) (bev.fe.np + L.length + arity) :=
      extMapCtx P b syn bev Δ
    let Γ_S := bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g
    let Γ₁ := extMapCtx P b syn bev Γ_S
    ∀ (i : Fin (bev.fe.nidx t)),
          E₁[Γ₁ ++ Δ₁] ⊢
            extMap P b syn bev (κ i) ≡
            (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (κ i)).subst
              ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity)).map stepSig).subst
              ((toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN arity) :
            extMap P b syn bev ((((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length (p + r))).get (Fin.natAdd bev.fe.np i)).subst
              (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) := by
  intro I E₁ p r L stepSig Δ₁ Γ_S Γ₁
  let j := Fin.castAdd r s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hEnvExp : EnvWF bev.fe.expEnv := bev.fe.expEnv_envWF P.wf
  have hMonoL : ∀ (i₁ i₂ : Fin L.length), i₁ < i₂ → (L.get i₁).val < (L.get i₂).val :=
    supportFinsT_strictMono (syn.pubFields s c) g.val
  have hΓ_exp_wf := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
  have hΓ_wf : E₁[extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g)] ⊢ ok :=
    extMap_ctxWF P b syn bev hlay hΓ_exp_wf
  have hboundG : ∀ i' : Fin L.length, i'.val < L.length → (L.get i').val < g.val := fun i' _ => (L.get i').isLt
  let inclG := supportInclPrefix bev.fe.np g.val L.length g.val L (Nat.le_refl _) hboundG
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hExRead := bev.reads.2.2.1 j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  dsimp only at hExRead
  obtain ⟨Δ', κ', hΔ', hconv', tSyn, idxSyn, hEvEx, hs, _, hκEq'⟩ :=
    support_rec_source_exit P b syn bev s c hq g hExit
  have hEvEx' : (bev.ctor j cExp).exit ⟨g.val, g.isLt⟩ = .recursive arity Δ' t κ' hΔ' hconv' := hEvEx
  rw [hs, hEvEx'] at hExRead
  obtain ⟨hArgsLen, htEq, hArgsRd, hIdxRd⟩ := hExRead
  have hTailClean := hWalk.2.1; rw [hs] at hTailClean
  have ⟨hArgsAv, hTailAv⟩ := primary_fieldWalk_avoidsPriv_args_tail P b syn bev hlay s c
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have ⟨hArgsCl, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  let args := syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hΔ₁_wf : TeleWF E₁ (fun _ => True) Γ₁ Δ₁ :=
    teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (extMap_teleWF P b syn bev hlay hΔ)
  have hTeleEq := support_posExpr_conv_rec_tele P b syn bev hlay s c hq g hExit
  obtain ⟨hEqFull, hSubFull⟩ := hTeleEq arity (Nat.le_refl arity)
  rw [teleTake_full, teleTake_full] at hEqFull
  rw [teleTake_full, teleTake_full] at hSubFull
  -- Step B: Index conversion for each `i : Fin (bev.fe.nidx t)`!
  have hΓΔ_exp_wf : bev.fe.expEnv[Γ_S ++ Δ] ⊢ ok := hΔ.appendCtxWF hΓ_exp_wf
  have hΓΔ_wf : E₁[Γ₁ ++ Δ₁] ⊢ ok := hΔ₁_wf.appendCtxWF hΓ_wf
  obtain ⟨uB, hBodyExp⟩ := pi_body_sort hconv.right
  have ⟨hArgsExp, _⟩ := famAx_apps_inv P.wf bev.fe (bev.fe.exp_to_tele_ctxWF hΓΔ_exp_wf)
    t (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ
    (bev.fe.exp_to_tele hBodyExp)
  obtain ⟨hdTail, _, hSpineTail, hIdxLenTail, hIdxCleanTail⟩ := hTailClean
  have hIdxLenEq : idxSyn.length = bev.fe.nidx t := by
    rw [hIdxLenTail, bev.dims_idx t]
    exact congrArg syn.arity (by cases tSyn <;> simpa using htEq)
  intro i
  have hiExp : bev.fe.expEnv[Γ_S ++ Δ] ⊢ κ i :
      (((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length (p + r))).get (Fin.natAdd bev.fe.np i)).subst
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ) := by
    have hw := bev.fe.tele_to_exp (hArgsExp (Fin.natAdd bev.fe.np i))
    simpa only [Fin.append_right] using hw
  have hIdxRdFull := hIdxRd i (by omega)
  have hrenI : (κ i).rename (inclG.liftN arity) = κ' i := by
    rw [hκEq' i, ← Expr.subst_vars]; congr 1
    have hIncl : inclG = supportThin L L.length (Nat.le_refl _) := supportInclPrefix_full L hboundG
    rw [hIncl]
    exact (Subst.liftN_vars (supportThin L L.length (Nat.le_refl _)) arity).symm
  have ⟨hφ1, hφ2⟩ := supportInclPrefix_localMapT P b syn bev hlay s c g L.length (Nat.le_refl _)
    g.val g.isLt.le hboundG (args.map Prod.fst) arity (by simp [args, hArgsLen]) hWalk.2.2.1
  have hmemIdx : idxSyn[i.val]'(by omega) ∈ idxSyn := List.getElem_mem _
  have hmemSpine : idxSyn[i.val]'(by omega) ∈ (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).spine.2 := by
    rw [hSpineTail]; exact List.mem_append_right _ hmemIdx
  have hIdxCl : (OpenTerm.close bev.priv (idxSyn[i.val]'(by omega))).ClosedAt 0 :=
    openTerm_close_closedAt bev.priv ((openTerm_closedAt_spine hTailCl).2 _ hmemSpine)
  have hIdxRdS : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup
      (LocalContext.ofCtx (bev.fe.paramsUp (p + r) ++ teleTake (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) L.length (Nat.le_refl _) ++ Δ))
      (localMapT (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g L.length ++ args.map Prod.fst) (bev.fe.np + L.length + arity))
      (OpenTerm.close bev.priv (idxSyn[i.val]'(by omega))) (κ i) := by
    rw [teleTake_full]
    exact reads_unrename hEnvExp
      (ren_liftN_inj (supportInclPrefix_inj bev.fe.np g.val L.length g.val L (Nat.le_refl _) hboundG hMonoL) arity)
      (Nat.zero_le _)
      (by rw [localTele_ofCtx_toCtx]; exact hΓΔ_exp_wf)
      (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hiExp)
      (term_toOpen_closedAt hIdxCl)
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
      hφ1 hφ2 (by rw [hrenI]; exact hIdxRdFull.1)
  have hIdxAv := avoidsPriv_close_avoidsNames P b syn bev (idxSyn[i.val]'(by omega))
    (avoidsPriv_of_spine_mem hTailAv _ hmemSpine)
    (hIdxCleanTail _ hmemIdx).1
  have hIdxIndep : ∀ y ∈ recIdsBeforeT (syn.fields j cExp) (syn.exits j cExp) g.val,
      (idxSyn[i.val]'(by omega)).freeIn y = false :=
    fun y hy => (hIdxCleanTail _ hmemIdx).2 y hy
  have ⟨hFrCol, hPhiEq⟩ := supportOrdLocalMap_spec P b syn bev hlay s c hq g L.length (Nat.le_refl _)
    arity (args.map Prod.fst) (idxSyn[i.val]'(by omega)) g.val hboundG hIdxIndep
  have hCleanI := clean_extMap_eq_supportCollapse P b syn bev hlay s c hq g L.length (Nat.le_refl _)
    (d := 0) (k := arity) (Δ := Δ) (Γ := Γ₁ ++ Δ₁)
    (ρ_exp := Subst.id) (σ_col := (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN arity)
    (φ₁ := localMapT (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g L.length ++ args.map Prod.fst) (bev.fe.np + L.length + arity))
    (φ₂ := supportOrdLocalMap P b syn bev s c g L.length (Nat.le_refl _) arity
      (syn.P.map Prod.fst ++ supportFieldIds (P := P) b syn bev s c g L.length ++ args.map Prod.fst))
    (t := OpenTerm.close bev.priv (idxSyn[i.val]'(by omega))) (e := κ i)
    (T := (((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length (p + r))).get (Fin.natAdd bev.fe.np i)).subst
      (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ))
    hE₁ hΓΔ_wf (by rw [teleTake_full]; exact hΔ)
    (by rw [teleTake_full, extMapCtx, axMapCtx_append]; exact SubstWF.id hΓΔ_wf)
    hSubFull
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (term_toOpen_closedAt hIdxCl)
    hFrCol
    (fun x v₁ v₂ h1 h2 => Or.inl (hPhiEq x v₁ v₂ h1 h2))
    hIdxAv hIdxRdS (by rw [teleTake_full]; exact hiExp)
  dsimp only at hCleanI
  rw [Expr.subst_id, Expr.subst_id] at hCleanI
  exact hCleanI

private theorem support_rec_extMap_args (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)} :
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let psΓ : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + L.length + arity) :=
      fun q => .var ⟨q.val, by omega⟩
    let κ₁ : Fin ((blockSig P b syn bev).allNindices (toSortIdx p r t)) →
        Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + L.length + arity) :=
      fun i => extMap P b syn bev (κ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))
    (fun u => extMap P b syn bev (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ u)) =
        Fin.append psΓ (fun i => κ₁ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm)) := by
  intro p r L psΓ κ₁
  funext u
  cases u using Fin.addCases with
  | left q =>
    rw [Fin.append_left, Fin.append_left]
    rfl
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    simp only [κ₁, Fin.cast_cast, Fin.cast_refl, id_eq]

private theorem supportPosExpr_rec_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    supportPosExpr P b syn bev s c hq g =
      ((Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)).map stepSig).pi
        ((E₁.get .here).block.sortType .here (toSortIdx p r t) Level.param
          (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
          (fun i => ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
            (κ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst
            ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity)).map stepSig)) := by
  intro I E₁ p r L stepSig
  unfold supportPosExpr; dsimp only; rw [hExit]

private theorem support_posExpr_conv_rec_subst (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let Δ₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + L.length) (bev.fe.np + L.length + arity) :=
      Ctx.substN (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)) arity
        ((Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
          (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)).map stepSig)
    let psΓ : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + L.length + arity) :=
      fun q => .var ⟨q.val, by omega⟩
    let κ₂ : Fin ((blockSig P b syn bev).allNindices (toSortIdx p r t)) →
        Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + L.length + arity) :=
      fun i => (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (κ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst
        ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity)).map stepSig).subst
        ((toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN arity)
    (supportPosExpr P b syn bev s c hq g).subst
        (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)) =
      Δ₂.pi ((E₁.get .here).block.sortType .here (toSortIdx p r t) Level.param psΓ κ₂) := by
  intro I E₁ p r L stepSig Δ₂ psΓ κ₂
  have hPosEq := supportPosExpr_rec_eq P b syn bev s c hq g hExit
  rw [hPosEq, Ctx.pi_subst, Inductive.sortType_subst]
  congr 1; congr 1
  funext q
  have hqLt : q.val < bev.fe.np := q.isLt
  have hq1 : (⟨q.val, by omega⟩ : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length + arity)) =
      (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ :
        Var (bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length)).castAdd arity := Fin.ext rfl
  rw [hq1, Expr.subst_var, subst_liftN_castAdd_rename]
  simp only [toSupportPrefix, q.isLt, ↓reduceDIte, psΓ, Expr.rename.var]
  rfl

private theorem support_rec_apps_congr (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (t : Fin (b.types.length + syn.registry.length)) {n : Nat} :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    ∀ {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n}
      {σ τ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + bev.fe.nidx t) n},
      SubstEq E₁ ((bev.fe.params ++ bev.fe.indices t).map stepSig) Γ σ τ →
      E₁[Γ] ⊢
        ((extTerm P b syn bev t Level.param).wkClosed (n := n)).apps σ ≡
        ((extTerm P b syn bev t Level.param).wkClosed (n := n)).apps τ : .sort bev.fe.level := by
  intro I E₁ stepSig Γ σ τ hSubEq
  have hΔt_wf : E₁[(bev.fe.params ++ bev.fe.indices t).map stepSig] ⊢ ok := by
    have hP : P.E[bev.fe.params] ⊢ ok := by
      simpa [Tele.nil_append] using bev.fe.params_wf.appendCtxWF .nil
    have hPI := (bev.fe.indices_wf t).appendCtxWF hP
    exact hPI.map (Env.Prefix.step (entry := .inductive I) .refl)
  have hHeadTy : E₁[Γ] ⊢
      (extTerm P b syn bev t Level.param).wkClosed (n := n) :
      (((bev.fe.params ++ bev.fe.indices t).map stepSig).pi (.sort bev.fe.level)).wkClosed := by
    have h0 := (extAxInst P b syn bev hlay).term_typed t Level.param
    rw [Expr.instL_param] at h0
    have h1 : E₁[Γ] ⊢ ((extAxInst P b syn bev hlay).term t Level.param).wkClosed :
        ((bev.fe.teleTypes t).map stepSig).wkClosed :=
      (h0.mono (K₂ := .all) (fun _ _ _ => trivial)).wkClosed
    simpa only [extAxInst, FormerEv.teleTypes, ctx_map_pi_supp, Expr.map.sort] using h1
  have hc := Leap.SessionTheory.pi_apps_congrR (E := E₁) (K := .all) (fun _ _ => trivial)
    ((bev.fe.params ++ bev.fe.indices t).map stepSig) hΔt_wf .sortDF hHeadTy hSubEq
  simpa only [Expr.subst_sort] using hc

private theorem support_rec_collapsed_beta (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let Δ₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + L.length) (bev.fe.np + L.length + arity) :=
      extMapCtx P b syn bev Δ
    let Γ_S := bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g
    let Γ₁ := extMapCtx P b syn bev Γ_S
    let psΓ : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + L.length + arity) :=
      fun q => .var ⟨q.val, by omega⟩
    let κ₂ : Fin ((blockSig P b syn bev).allNindices (toSortIdx p r t)) →
        Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + L.length + arity) :=
      fun i => (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (κ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst
        ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity)).map stepSig).subst
        ((toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN arity)
    E₁[Γ₁ ++ Δ₁] ⊢
      ((extTerm P b syn bev t Level.param).wkClosed (n := bev.fe.np + L.length + arity)).apps
        (Fin.append psΓ (fun i => κ₂ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))) ≡
      (E₁.get .here).block.sortType .here (toSortIdx p r t) Level.param psΓ κ₂ :
      .sort bev.fe.level := by
  intro I E₁ p r L stepSig Δ₁ Γ_S Γ₁ psΓ κ₂
  have hSubFull := (support_posExpr_conv_rec_tele P b syn bev hlay s c hq g hExit arity (Nat.le_refl arity)).2
  rw [teleTake_full, teleTake_full] at hSubFull
  have hBodyBetaCol := (support_rec_body_beta P b syn bev hlay s c hq g hExit).2
  have hsub := (hBodyBetaCol.mono (K₂ := .all) (fun _ _ _ => trivial)).substitution hSubFull
  rw [expr_apps_subst, Expr.wkClosed_subst, Inductive.sortType_subst] at hsub
  have hpsEq : (fun q : Fin bev.fe.np =>
      ((toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN arity) ⟨q.val, by omega⟩) = psΓ := by
    funext q
    have hq1 : (⟨q.val, by omega⟩ : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length + arity)) =
        (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ :
          Var (bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length)).castAdd arity := Fin.ext rfl
    rw [hq1, subst_liftN_castAdd_rename]
    simp only [toSupportPrefix, q.isLt, ↓reduceDIte, psΓ, Expr.rename.var]
    rfl
  have hargEq : (fun u => (Fin.append
      (fun q : Fin bev.fe.np => (Expr.var ⟨q.val, by omega⟩ : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (supportOrdBefore P b syn bev s c g L.length).length + arity)))
      (fun i => ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
        (κ ((i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm).cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst
        ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity)).map stepSig) u).subst
        ((toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN arity)) =
      Fin.append psΓ (fun i => κ₂ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm)) := by
    funext u; cases u using Fin.addCases with
    | left q => simp only [Fin.append_left, Expr.subst_var]; exact congrFun hpsEq q
    | right i => simp only [Fin.append_right, Fin.cast_cast, Fin.cast_refl, id_eq, κ₂]
  rw [hargEq] at hsub
  simp only [Expr.subst_var] at hsub
  rw [hpsEq] at hsub
  exact hsub

/-- Conversion of `extMap (sv g).dom` to `(supportPosExpr g).subst toSupportPrefix` for a recursive field `g`. -/
private theorem support_posExpr_conv_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    {arity : Nat}
    {Δ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {t : Fin (b.types.length + syn.registry.length)}
    {κ : Fin (bev.fe.nidx t) →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length
        (bev.fe.np + (supportFinsT (syn.pubFields s c) g.val).length + arity)}
    {hΔ : TeleWF bev.fe.expEnv (fun _ => True)
      (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g) Δ}
    {hconv : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g] ⊢
      (bev.support s c hq g).dom ≡
        Δ.pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length) t).apps
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) :
      .sort ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u g)}
    (hExit : (bev.supported s c hq g).exit = .recursive arity Δ t κ hΔ hconv) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    E₁[extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g)] ⊢
      extMap P b syn bev (bev.support s c hq g).dom ≡
      (supportPosExpr P b syn bev s c hq g).subst (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)) typ := by
  intro I E₁ p r L
  let j := Fin.castAdd r s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hE₁ : EnvWF E₁ := blockOf_envWF P b syn bev hlay
  have hΓ_exp_wf := (support_restore_ctxEquiv P b syn bev hlay s c hq g).2.1
  have hΓ_wf : E₁[extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g)] ⊢ ok :=
    extMap_ctxWF P b syn bev hlay hΓ_exp_wf
  have hSubL := support_ordPhase P b syn bev hlay s c hq g L.length (Nat.le_refl _)
  rw [teleTake_full] at hSubL
  have h1 := (extMap_typeEq P b syn bev hlay (.single ⟨ev.u g, hconv⟩)).mono (K₂ := .all) (fun _ _ _ => trivial)
  simp only [extMap] at h1
  rw [axMap_pi] at h1
  let Δ₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + L.length) (bev.fe.np + L.length + arity) :=
    extMapCtx P b syn bev Δ
  let Δ₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + L.length) (bev.fe.np + L.length + arity) :=
    Ctx.substN (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)) arity
      ((Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
        (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)).map stepSig)
  let Γ_S := bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g
  let Γ₁ := extMapCtx P b syn bev Γ_S
  have hΔ₁_wf : TeleWF E₁ (fun _ => True) Γ₁ Δ₁ :=
    teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (extMap_teleWF P b syn bev hlay hΔ)
  have hTeleEq := support_posExpr_conv_rec_tele P b syn bev hlay s c hq g hExit
  have hEqFull := (hTeleEq arity (Nat.le_refl arity)).1
  rw [teleTake_full, teleTake_full] at hEqFull
  -- Step B: Index conversion for each `i : Fin (bev.fe.nidx t)`!
  have hΓΔ_exp_wf : bev.fe.expEnv[Γ_S ++ Δ] ⊢ ok := hΔ.appendCtxWF hΓ_exp_wf
  have hΓΔ_wf : E₁[Γ₁ ++ Δ₁] ⊢ ok := hΔ₁_wf.appendCtxWF hΓ_wf
  obtain ⟨uB, hBodyExp⟩ := pi_body_sort hconv.right
  have ⟨hArgsExp, _⟩ := famAx_apps_inv P.wf bev.fe (bev.fe.exp_to_tele_ctxWF hΓΔ_exp_wf)
    t (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ
    (bev.fe.exp_to_tele hBodyExp)
  have hIdxConv := support_posExpr_conv_rec_index P b syn bev hlay s c hq g hExit
  -- Step C: Convert the return body `extMap (axApp t ps κ)` to `sortType`!
  let psΓ : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + L.length + arity) :=
    fun q => .var ⟨q.val, by omega⟩
  let κ₁ : Fin ((blockSig P b syn bev).allNindices (toSortIdx p r t)) →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + L.length + arity) :=
    fun i => extMap P b syn bev (κ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))
  let κ₂ : Fin ((blockSig P b syn bev).allNindices (toSortIdx p r t)) →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + L.length + arity) :=
    fun i => (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
      (κ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst
      ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity)).map stepSig).subst
      ((toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)).liftN arity)
  have hSubExpExt : SubstWF E₁ ((bev.fe.params ++ bev.fe.indices t).map stepSig) (Γ₁ ++ Δ₁)
      (Fin.append psΓ (fun i => κ₁ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))) := by
    intro w
    have hw := (extMap_defeq P b syn bev hlay (bev.fe.tele_to_exp (hArgsExp w))).mono (K₂ := .all) (fun _ _ _ => trivial)
    rw [extMapCtx, axMapCtx_append] at hw
    have hgetMap : extMap P b syn bev (((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length (p + r))).get w) =
        ((bev.fe.params ++ bev.fe.indices t).map stepSig).get w := by
      rw [Ctx.get_map, Ctx.get_map, extMap, axMap_of_prefix]
    have hsubFun := support_rec_extMap_args P b syn bev s c g (κ := κ)
    have hsubAt : extMap P b syn bev ((((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length (p + r))).get w).subst
          (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) =
        (((bev.fe.params ++ bev.fe.indices t).map stepSig).get w).subst
          (Fin.append psΓ (fun i => κ₁ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))) := by
      rw [extMap, ← axMap_subst]
      exact congrArg₂ Expr.subst hsubFun hgetMap
    rw [hsubAt] at hw
    have hwVal : extMap P b syn bev (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ w) =
        Fin.append psΓ (fun i => κ₁ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm)) w := congrFun hsubFun w
    rw [hwVal] at hw
    exact hw
  have hSubEq : SubstEq E₁ ((bev.fe.params ++ bev.fe.indices t).map stepSig) (Γ₁ ++ Δ₁)
      (Fin.append psΓ (fun i => κ₁ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm)))
      (Fin.append psΓ (fun i => κ₂ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))) := by
    intro w; cases w using Fin.addCases with
    | left q =>
      simp only [Fin.append_left]
      simpa only [Fin.append_left] using hSubExpExt (Fin.castAdd (bev.fe.nidx t) q)
    | right i =>
      simp only [Fin.append_right]
      have hi := hIdxConv i
      have hgetMap : extMap P b syn bev ((((bev.fe.params ++ bev.fe.indices t).map (famAxPrefix P.ζ syn.universes.length (p + r))).get (Fin.natAdd bev.fe.np i)).subst
            (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) =
          (((bev.fe.params ++ bev.fe.indices t).map stepSig).get (Fin.natAdd bev.fe.np i)).subst
            (Fin.append psΓ (fun i => κ₁ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))) := by
        rw [extMap, ← axMap_subst]
        refine congrArg₂ Expr.subst ?_ ?_
        · exact support_rec_extMap_args P b syn bev s c g (κ := κ)
        · rw [Ctx.get_map, Ctx.get_map, axMap_of_prefix]
      rw [hgetMap] at hi
      exact hi
  have hAppsCongr := support_rec_apps_congr P b syn bev hlay t hSubEq
  have hBeta₂ := support_rec_collapsed_beta P b syn bev hlay s c hq g hExit
  have hExtBody : extMap P b syn bev ((famAxConst P.ζ syn.universes.length (p + r) t).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) =
      ((extTerm P b syn bev t Level.param).wkClosed (n := bev.fe.np + L.length + arity)).apps
        (Fin.append psΓ (fun i => κ₁ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))) := by
    rw [extMap, axMap_apps]
    refine congrArg₂ Expr.apps ?_ ?_
    · unfold famAxConst
      exact axMap_const_fam stepSig (extTerm P b syn bev) t Level.param
    · exact support_rec_extMap_args P b syn bev s c g (κ := κ)
  have hBodyConv : E₁[Γ₁ ++ Δ₁] ⊢
      extMap P b syn bev ((famAxConst P.ζ syn.universes.length (p + r) t).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ)) ≡
      (E₁.get .here).block.sortType .here (toSortIdx p r t) Level.param psΓ κ₂ typ := by
    rw [hExtBody]
    exact .single ⟨bev.fe.level, hAppsCongr.trans hBeta₂⟩
  have hPiConv : E₁[Γ₁] ⊢
      Δ₁.pi (extMap P b syn bev ((famAxConst P.ζ syn.universes.length (p + r) t).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) κ))) ≡
      Δ₂.pi ((E₁.get .here).block.sortType .here (toSortIdx p r t) Level.param psΓ κ₂) typ :=
    ctxEquiv_pi_congr hEqFull hΓΔ_wf hBodyConv
  have hPosSub := support_posExpr_conv_rec_subst P b syn bev s c hq g hExit
  rw [hPosSub]
  exact h1.trans hPiConv

/-- Unified conversion of `extMap (sv g).dom` to `(supportPosExpr g).subst toSupportPrefix`. -/
private theorem support_posExpr_conv (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let p := b.types.length
    let r := syn.registry.length
    let L := supportFinsT (syn.pubFields s c) g.val
    E₁[extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g)] ⊢
      extMap P b syn bev (bev.support s c hq g).dom ≡
      (supportPosExpr P b syn bev s c hq g).subst (toSupportPrefix P b syn bev s c g L.length (Nat.le_refl _)) typ := by
  cases hEx : (bev.supported s c hq g).exit with
  | ordinary O hconv => exact support_posExpr_conv_ord P b syn bev hlay s c hq g hEx
  | recursive arity Δ t κ hΔ hconv => exact support_posExpr_conv_rec P b syn bev hlay s c hq g hEx

private theorem supportTakeEntry {ζ : Sigs} {ℓ a n : Nat} (Φ : Ctx ζ ℓ a (a + n))
    (k : Nat) (hk : k ≤ n) (q : Nat) (hqk : q < k) :
    (teleTake Φ k hk).entry (p := a + q) (Nat.le_add_right _ _) (by omega) =
    Φ.entry (p := a + q) (Nat.le_add_right _ _) (by omega) := by
  revert k q; induction Φ using Tele.addInduction with
  | nil => intro k hk q hqk; omega
  | snoc m Φ' A ih =>
    intro k hk q hqk
    by_cases hkm : k ≤ m
    · rw [teleTake_snoc_le Φ' A k hkm]
      have hne : a + q ≠ a + m := by omega
      simp only [Ctx.entry, hne, ↓reduceDIte]
      exact ih k hkm q hqk
    · have hkEq : k = m + 1 := by omega
      subst hkEq; rw [teleTake_full]

/-- Helper: `Ctx.get` on `supportTeleW` mapped by `primMap` ren-substitutes to `Ctx.get` on the
prefix of `PW`. -/
private theorem supportTeleW_get_subst_incl (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let r := syn.registry.length
    let ev := bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast (ev.ordFields_add_recFields)
    let L := supportFinsT (syn.pubFields s c) g'.val
    let hboundG : ∀ i : Fin L.length, i.val < L.length → (L.get i).val < g'.val := fun i _ => (L.get i).isLt
    let incl : Ren (bev.fe.np + L.length) (bev.fe.np + g.val) :=
      supportInclPrefix bev.fe.np g'.val L.length g'.val L (Nat.le_refl _) hboundG
    let ΓS := (E₁.get .here).block.params ++
      primMapCtx P b syn bev (supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g')
    let dec := blockDecor P b syn bev
    let PW := (E₁.get .here).block.params ++ dec.srcFields (.inl s) c
    ∀ v : Var (bev.fe.np + L.length),
      (ΓS.get v).subst (Ren.toSubst incl) =
        Ctx.get (incl v) (Tele.split (Nat.zero_le _) ((blockSig P b syn bev).allCtorArity (.inl s) c - g.val)
          (PW.castEnd (b' := bev.fe.np + g.val + ((blockSig P b syn bev).allCtorArity (.inl s) c - g.val))
            (by have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; have := g.isLt; omega))).1 := by
  intro I E₁ r ev g' L hboundG incl ΓS dec PW v
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hSplitEq : (Tele.split (Nat.zero_le _) ((blockSig P b syn bev).allCtorArity (.inl s) c - g.val)
        (PW.castEnd (b' := bev.fe.np + g.val + ((blockSig P b syn bev).allCtorArity (.inl s) c - g.val))
          (by have := g.isLt; omega))).1 =
      (E₁.get .here).block.params ++ primMapCtx P b syn bev (teleTake (bev.pubCtor s c).W g.val (by have hglt : g.val < ev.nf := hArityNf ▸ g.isLt; have hnf : (bev.pubCtor s c).nf = ev.nf := bev.nf_eq s c; omega)) := by
    have h1 : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (k : Nat) (hk : k ≤ n₁)
        (G₀ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (D : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np (bev.fe.np + n₁)),
        (Tele.split (Nat.zero_le _) (n₂ - k)
          ((G₀ ++ D.castEnd (congrArg (bev.fe.np + ·) hn)).castEnd (b' := bev.fe.np + k + (n₂ - k)) (by omega))).1 =
        G₀ ++ teleTake D k hk := by
      intro n₁ n₂ hn k hk G₀ D; subst hn
      rw [Tele.castEnd_rfl]
      have hsub := tele_split_append_take (G₀ := G₀) (D := D) k hk
      exact hsub
    rw [show PW = (E₁.get .here).block.params ++ (primMapCtx P b syn bev (bev.pubCtor s c).W).castEnd
      (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)) from rfl]
    rw [h1 ((bev.nf_eq s c).trans hArityNf.symm) g.val (by have hglt : g.val < ev.nf := hArityNf ▸ g.isLt; have hnf : (bev.pubCtor s c).nf = ev.nf := bev.nf_eq s c; omega)]
    rw [primMapCtx, ← axMapCtx_teleTake]; rfl
  rw [hSplitEq]
  by_cases hv : v.val < bev.fe.np
  · have hvIncl : (incl v).val = v.val := by simp [incl, supportInclPrefix, hv]
    have hL : ΓS.get v = ((E₁.get .here).block.params.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right bev.fe.np L.length)) := by
      have hvc : v = (⟨v.val, hv⟩ : Var bev.fe.np).castLE (Nat.le_add_right bev.fe.np L.length) := Fin.ext rfl
      conv_lhs => rw [hvc]
      exact ctx_get_append_left (E₁.get .here).block.params _ ⟨v.val, hv⟩
    have hR : Ctx.get (incl v) ((E₁.get .here).block.params ++ primMapCtx P b syn bev (teleTake (bev.pubCtor s c).W g.val (by
        have hnfEv : (bev.ctor (Fin.castAdd (List.length syn.registry) s) (c.cast (bev.dims_prim_ctors s))).nf = ev.nf := rfl
        have hglt : g.val < ev.nf := hArityNf ▸ g.isLt
        have hnf := bev.nf_eq s c; omega))) =
        ((E₁.get .here).block.params.get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right bev.fe.np g.val)) := by
      have hvc : incl v = (⟨v.val, hv⟩ : Var bev.fe.np).castLE (Nat.le_add_right bev.fe.np g.val) := Fin.ext hvIncl
      conv_lhs => rw [hvc]
      exact ctx_get_append_left (E₁.get .here).block.params _ ⟨v.val, hv⟩
    rw [hL, hR, Expr.rename_subst, ← Expr.subst_vars]
    congr 1; funext w; simp only [Subst.precomp, Ren.toSubst]
    apply congrArg Expr.var; ext; simp [incl, supportInclPrefix, w.isLt]
  · let i : Fin L.length := ⟨v.val - bev.fe.np, by have := v.isLt; omega⟩
    let gi := supportField bev.fe g' (L.get i)
    have hgiLt : gi.val < g.val := (L.get i).isLt
    have hvIncl : (incl v).val = bev.fe.np + gi.val := by
      simp [incl, supportInclPrefix, hv, gi, supportField, i]
    have hL : ΓS.get v =
        (primMap P b syn bev ((bev.support s c hq gi).domW.subst (Ren.toSubst (bev.inc s c hq g' i)))).rename
          (Fin.castLE (show bev.fe.np + i.val ≤ bev.fe.np + L.length by omega)) := by
      rw [Ctx.get_eq_entry_rename ΓS v (bev.fe.np + i.val) (Nat.add_lt_add_left i.isLt bev.fe.np) (by dsimp [i]; omega)]
      congr 1
      rw [Ctx.entry_append_right (E₁.get .here).block.params _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np i.val) (Nat.add_lt_add_left i.isLt bev.fe.np)]
      change (primMapCtx P b syn bev (supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g')).entry _ _ = _
      rw [primMapCtx, axMapCtx_entry]
      have hLLen : L.length = (supportFinsT (syn.pubFields s c) g'.val).length := rfl
      have hent : (supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g').entry
            (p := bev.fe.np + i.val) (Nat.le_add_right _ _) (by have := i.isLt; omega) =
          (bev.support s c hq gi).domW.subst (Ren.toSubst (bev.inc s c hq g' i)) := by
        rw [← teleTake_entry _ i, supportTeleW, teleAt_teleOfFn]
      rw [hent]; rfl
    have hR : Ctx.get (incl v) ((E₁.get .here).block.params ++ primMapCtx P b syn bev (teleTake (bev.pubCtor s c).W g.val (by
        have hnfEv : (bev.ctor (Fin.castAdd (List.length syn.registry) s) (c.cast (bev.dims_prim_ctors s))).nf = ev.nf := rfl
        have hglt : g.val < ev.nf := hArityNf ▸ g.isLt
        have hnf := bev.nf_eq s c; omega))) =
        (primMap P b syn bev (teleAt (bev.pubCtor s c).W (gi.cast (bev.nf_eq s c).symm))).rename
          (Fin.castLE (show bev.fe.np + gi.val ≤ bev.fe.np + g.val by omega)) := by
      rw [Ctx.get_eq_entry_rename _ (incl v) (bev.fe.np + gi.val) (by omega) hvIncl]
      congr 1
      rw [Ctx.entry_append_right (E₁.get .here).block.params _ (Nat.zero_le _) (Nat.le_add_right bev.fe.np gi.val) (by omega)]
      rw [primMapCtx, axMapCtx_entry]
      have hent : (teleTake (bev.pubCtor s c).W g.val (by
            have hnfEv : (bev.ctor (Fin.castAdd (List.length syn.registry) s) (c.cast (bev.dims_prim_ctors s))).nf = ev.nf := rfl
            have hglt : g.val < ev.nf := hArityNf ▸ g.isLt
            have hnf := bev.nf_eq s c; omega)).entry
            (p := bev.fe.np + gi.val) (Nat.le_add_right _ _) (by omega) =
          teleAt (bev.pubCtor s c).W (gi.cast (bev.nf_eq s c).symm) := by
        rw [teleTake_entry]; exact supportTakeEntry (bev.pubCtor s c).W g.val _ gi.val hgiLt
      rw [hent]; rfl
    have hdomW : teleAt (bev.pubCtor s c).W (gi.cast (bev.nf_eq s c).symm) =
        (bev.support s c hq gi).domW.subst (Ren.toSubst (supportThin (np := bev.fe.np)
          (supportFinsT (syn.pubFields s c) gi.val) (supportFinsT (syn.pubFields s c) gi.val).length le_rfl)) :=
      (bev.support s c hq gi).domW_ren.symm
    rw [hL, hR, Expr.rename_subst, ← Expr.subst_vars, ← primMap_subst]
    rw [hdomW, ← primMap_subst]
    rw [Expr.subst_subst, Expr.subst_subst]
    congr 1; funext u
    apply congrArg Expr.var; apply Fin.ext
    have hincEq := bev.inc_eq s c hq g' i u
    have hltI : (bev.inc s c hq g' i u).val < bev.fe.np + i.val := (bev.inc s c hq g' i u).isLt
    by_cases hu : (bev.inc s c hq g' i u).val < bev.fe.np
    · have h1 : (supportThin (np := bev.fe.np) L i.val i.isLt.le (bev.inc s c hq g' i u)).val =
          (bev.inc s c hq g' i u).val := by simp [supportThin, hu]
      simp only [incl, supportInclPrefix, Fin.val_castLE, hu, ↓reduceDIte]
      rw [← h1]; exact hincEq
    · have h1 : (supportThin (np := bev.fe.np) L i.val i.isLt.le (bev.inc s c hq g' i u)).val =
          bev.fe.np + (L[(bev.inc s c hq g' i u).val - bev.fe.np]'(by omega)).val := by
        simp [supportThin, hu]
      simp only [incl, supportInclPrefix, Fin.val_castLE, hu, ↓reduceDIte]
      rw [← h1]; exact hincEq

private theorem supportOrdBefore_get_isOrd (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (_hm : m ≤ (supportFinsT (syn.pubFields s c) g.val).length)
    (k : Fin (supportOrdBefore P b syn bev s c g m).length) :
    (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec
      (supportField bev.fe g ((supportFinsT (syn.pubFields s c) g.val).get
        ((supportOrdBefore P b syn bev s c g m)[k]))) = false := by
  have hmem : (supportOrdBefore P b syn bev s c g m)[k] ∈ supportOrdBefore P b syn bev s c g m :=
    List.getElem_mem _
  simp only [supportOrdBefore, List.mem_filter, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_true'] at hmem
  exact hmem.2.2

private theorem blockOf_mem_supportOfT_iff_rawSupport (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Nat) (hg : g < (syn.pubFields s c).length) (j : Nat) :
    j ∈ supportOfT (syn.pubFields s c) g ↔ Term.RawSupport ((b.types[s]).ctors[c]).sig.type bev.fe.np g j := by
  have hPubLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hPubRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hP_len : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPsLen : (syn.pubParams s c).length = bev.fe.np := by
    have := congrArg List.length hPubLay.1; simp [hP_len, ← bev.np_eq] at this; exact this
  have hbind : ((b.types[s]).ctors[c]).sig.type.toOpen = OpenTermH.bindRaw false (syn.pubParams s c)
      (OpenTermH.bindRaw false (syn.pubFields s c) (syn.pubRet s c)) := by
    simpa [hPubRoot] using hPubLay.2.1
  have hnd : ((syn.pubParams s c).map Prod.fst ++ (syn.pubFields s c).map Prod.fst).Nodup := by
    rw [hPubLay.1]; exact hPubLay.2.2.2.1
  have hcl : ∀ x ∈ syn.pubFields s c, x.2.ClosedAt 0 := hPubLay.2.2.2.2.2.1
  simpa [hPsLen] using mem_supportOfT_iff_rawSupport hbind hnd hcl g hg j

private theorem blockOf_rawUses_of_rawSupport (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    {g j : Nat} (hg : g < (syn.pubFields s c).length)
    (hr : Term.RawSupport ((b.types[s]).ctors[c]).sig.type bev.fe.np g j) :
    ((b.types[s]).ctors[c]).sig.type.rawUses bev.fe.np j := by
  have hPubLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hPubRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
  have hP_len : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPsLen : (syn.pubParams s c).length = bev.fe.np := by
    have := congrArg List.length hPubLay.1; simp [hP_len, ← bev.np_eq] at this; exact this
  have hbind : ((b.types[s]).ctors[c]).sig.type.toOpen = OpenTermH.bindRaw false (syn.pubParams s c)
      (OpenTermH.bindRaw false (syn.pubFields s c) (syn.pubRet s c)) := by
    simpa [hPubRoot] using hPubLay.2.1
  simpa [hPsLen] using rawUses_of_rawSupport hbind hg (by simpa [hPsLen] using hr)

private theorem blockOf_supportConvT_emb_inj (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c)) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
    let L := supportFinsT (syn.pubFields s c) g'.val
    Function.Injective (Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g'))
      (supportOrdEmb P b syn bev s c g' L.length)) := by
  intro ev g' L v₁ v₂ heq
  have hMonoL := supportFinsT_strictMono (syn.pubFields s c) g'.val
  have hval : (supportOrdEmb P b syn bev s c g' L.length v₁).val =
      (supportOrdEmb P b syn bev s c g' L.length v₂).val := by
    simpa [Ren.comp] using congrArg Fin.val heq
  by_cases h1 : v₁.val < bev.fe.np <;> by_cases h2 : v₂.val < bev.fe.np
  · simp only [supportOrdEmb, h1, h2, ↓reduceDIte] at hval; exact Fin.ext hval
  · simp only [supportOrdEmb, h1, h2, ↓reduceDIte] at hval; omega
  · simp only [supportOrdEmb, h1, h2, ↓reduceDIte] at hval; omega
  · simp only [supportOrdEmb, h1, h2, ↓reduceDIte] at hval
    let k₁ : Fin (supportOrdBefore P b syn bev s c g' L.length).length := ⟨v₁.val - bev.fe.np, by have := v₁.isLt; omega⟩
    let k₂ : Fin (supportOrdBefore P b syn bev s c g' L.length).length := ⟨v₂.val - bev.fe.np, by have := v₂.isLt; omega⟩
    let i₁ := (supportOrdBefore P b syn bev s c g' L.length)[k₁]
    let i₂ := (supportOrdBefore P b syn bev s c g' L.length)[k₂]
    have hord1 := supportOrdBefore_get_isOrd P b syn bev s c g' L.length (Nat.le_refl _) k₁
    have hord2 := supportOrdBefore_get_isOrd P b syn bev s c g' L.length (Nat.le_refl _) k₂
    have heqOrd : (ev.ordBefore (L.get i₁).val).length = (ev.ordBefore (L.get i₂).val).length := by
      change bev.fe.np + (ev.ordBefore (L.get i₁).val).length = bev.fe.np + (ev.ordBefore (L.get i₂).val).length at hval
      omega
    have hgi1 := ev.ordFields_get_ordBefore (supportField bev.fe g' (L.get i₁)) hord1
    have hgi2 := ev.ordFields_get_ordBefore (supportField bev.fe g' (L.get i₂)) hord2
    have hEqFin : supportField bev.fe g' (L.get i₁) = supportField bev.fe g' (L.get i₂) := by
      rw [← hgi1, ← hgi2]; congr 1
    have hLi : (L.get i₁).val = (L.get i₂).val := by simpa [supportField] using congrArg Fin.val hEqFin
    have hiEq : i₁ = i₂ := by
      rcases Nat.lt_trichotomy i₁.val i₂.val with h | h | h
      · exact absurd hLi (ne_of_lt (hMonoL i₁ i₂ h))
      · exact Fin.ext h
      · exact absurd hLi.symm (ne_of_lt (hMonoL i₂ i₁ h))
    have hnd : (supportOrdBefore P b syn bev s c g' L.length).Nodup :=
      (List.nodup_finRange L.length).filter _
    have hkEq : k₁.val = k₂.val := (List.Nodup.getElem_inj_iff hnd).mp hiEq
    apply Fin.ext; dsimp [k₁, k₂] at hkEq; omega

private theorem blockOf_supportConvT_rawSupport (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c)) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
    let L := supportFinsT (syn.pubFields s c) g'.val
    let incl : Ren (bev.fe.np + L.length) (bev.fe.np + g.val) :=
      supportInclPrefix bev.fe.np g'.val L.length g'.val L (Nat.le_refl _) (fun i _ => (L.get i).isLt)
    ∀ (j' : Nat), j' < g.val →
      (Term.RawSupport ((b.types[s]).ctors[c]).sig.type (blockSig P b syn bev).nparams g.val j' ↔
        ∃ v : Var (bev.fe.np + L.length), (incl v).val = (blockSig P b syn bev).nparams + j') := by
  intro ev g' L incl j' hj'
  have hgPubLen : g'.val < (syn.pubFields s c).length := by
    have hglt : g'.val < ev.nf := g'.isLt
    rw [← bev.dims_pub, bev.nf_eq]; exact hglt
  change Term.RawSupport ((b.types[s]).ctors[c]).sig.type bev.fe.np g'.val j' ↔
    ∃ v, (incl v).val = bev.fe.np + j'
  rw [← blockOf_mem_supportOfT_iff_rawSupport P b syn bev hlay s c g'.val hgPubLen j']
  constructor
  · intro hmem
    have hj'g' : j' < g'.val := hj'
    have hmemL : (⟨j', hj'g'⟩ : Fin g'.val) ∈ L := by
      simp only [L, supportFinsT, List.mem_filterMap]
      exact ⟨j', hmem, by simp [hj'g']⟩
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmemL
    refine ⟨⟨bev.fe.np + k, by omega⟩, ?_⟩
    simp only [incl, supportInclPrefix, show ¬ (bev.fe.np + k < bev.fe.np) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hget]
  · rintro ⟨v, hv⟩
    have hge : ¬ (v.val < bev.fe.np) := by
      intro hlt; simp [incl, supportInclPrefix, hlt] at hv; omega
    simp only [incl, supportInclPrefix, hge, ↓reduceDIte] at hv
    have hmemL : L[v.val - bev.fe.np]'(by have := v.isLt; omega) ∈ L := List.getElem_mem _
    have hmem' := List.mem_filterMap.mp hmemL
    obtain ⟨j0, hj0, hopt⟩ := hmem'
    split at hopt
    · have hEqJ : (⟨j0, by assumption⟩ : Fin g'.val) = L[v.val - bev.fe.np]'(by have := v.isLt; omega) :=
        Option.some.inj hopt
      have : j0 = j' := by
        have := congrArg Fin.val hEqJ
        dsimp only at this; omega
      rwa [← this]
    · cases hopt

private theorem blockOf_supportConvT_entry (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
    let L := supportFinsT (syn.pubFields s c) g'.val
    let incl : Ren (bev.fe.np + L.length) (bev.fe.np + g.val) :=
      supportInclPrefix bev.fe.np g'.val L.length g'.val L (Nat.le_refl _) (fun i _ => (L.get i).isLt)
    (primMap P b syn bev (bev.support s c hq g').domW).subst (Ren.toSubst incl) =
      ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).entry
        (p := (blockSig P b syn bev).nparams + g.val) (Nat.zero_le _) (by have := g.isLt; omega) := by
  intro I E₁ dec ev g' L incl
  let p := b.types.length
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hPWentry : ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).entry
      (p := bev.fe.np + g.val) (Nat.zero_le _) (by have := g.isLt; omega) =
    primMap P b syn bev (teleAt (bev.pubCtor s c).W (g'.cast (bev.nf_eq s c).symm)) := by
    rw [Ctx.entry_append_right (E₁.get .here).block.params _ (Nat.zero_le _) (Nat.le_add_right _ _) (by have := g.isLt; omega)]
    have hdecW : dec.srcFields (.inl s) c =
        (primMapCtx P b syn bev (bev.pubCtor s c).W).castEnd
          (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)) := rfl
    rw [hdecW, ctx_entry_castEnd, primMapCtx, axMapCtx_entry, teleTake_entry]; rfl
  rw [hPWentry]
  change (primMap P b syn bev (bev.support s c hq g').domW).subst (Ren.toSubst incl) = _
  have hdomRen := (bev.support s c hq g').domW_ren
  have hsubEq : Ren.toSubst incl =
      fun u => primMap P b syn bev (Ren.toSubst (ζ := famAxSigs P.ζ syn.universes.length p) (ℓ := syn.universes.length)
        (supportThin (np := bev.fe.np) L L.length (Nat.le_refl _)) u) := by
    funext u
    dsimp only [Ren.toSubst]
    rw [show primMap P b syn bev (.var _) = .var _ from rfl]
    by_cases hu : u.val < bev.fe.np
    · simp only [incl, supportInclPrefix, supportThin, hu, ↓reduceDIte]
    · simp only [incl, supportInclPrefix, supportThin, hu, ↓reduceDIte]
  rw [hsubEq, primMap_subst, hdomRen]; rfl

private theorem blockOf_supportConvT_mentions_raw (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c))
    (i : Fin (supportFinsT (syn.pubFields s c) (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
    let L := supportFinsT (syn.pubFields s c) g'.val
    let gi := supportField bev.fe g' (L.get i)
    Term.RawSupport ((b.types[s]).ctors[c]).sig.type bev.fe.np g.val gi.val ∧
    ((b.types[s]).ctors[c]).sig.type.rawUses bev.fe.np gi.val := by
  intro ev g' L gi
  have hmemSup : gi.val ∈ supportOfT (syn.pubFields s c) g'.val := by
    have hmemL : L.get i ∈ L := List.get_mem L i
    obtain ⟨j0, hj0, hopt⟩ := List.mem_filterMap.mp hmemL
    split at hopt
    · have hEqJ : (⟨j0, by assumption⟩ : Fin g'.val) = L.get i := Option.some.inj hopt
      have : gi.val = j0 := by simpa [gi, supportField] using congrArg Fin.val hEqJ.symm
      rwa [this]
    · cases hopt
  have hgPubLen : g'.val < (syn.pubFields s c).length := by
    have hglt : g'.val < ev.nf := g'.isLt
    rw [← bev.dims_pub, bev.nf_eq]; exact hglt
  have hRawSup : Term.RawSupport ((b.types[s]).ctors[c]).sig.type bev.fe.np g.val gi.val :=
    (blockOf_mem_supportOfT_iff_rawSupport P b syn bev hlay s c g'.val hgPubLen gi.val).mp hmemSup
  exact ⟨hRawSup, blockOf_rawUses_of_rawSupport P b syn bev hlay s c hgPubLen hRawSup⟩

private theorem blockOf_supportConvT_mentions_toLean (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c))
    (q' : Nat) (hq' : q' < ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta g).val)
    (hqNf : q' < (blockSig P b syn bev).allCtorNfields (.inl s) c)
    (gi : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hordGi : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec gi = false)
    (hq'Eq : q' = ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordBefore gi.val).length) :
    (((blockDecor P b syn bev).ctorPerm (.inl s) c).toLean ⟨q', Nat.lt_trans hq' (((blockDecor P b syn bev).ctorPerm (.inl s) c).toMeta g).isLt⟩).val = gi.val := by
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  rw [blockDecor_ctorPerm_toLean_ord P b syn bev s c ⟨q', hqNf⟩]
  have hget := ev.ordFields_get_ordBefore gi hordGi
  have hq'Fin : (⟨q', hqNf⟩ : Fin ev.ordFields.length) = ⟨(ev.ordBefore gi.val).length, ev.ordBefore_lt_ordFields gi hordGi⟩ :=
    Fin.ext hq'Eq
  have hfin : ev.ordFields[q']'hqNf = ev.ordFields[(ev.ordBefore gi.val).length]'(ev.ordBefore_lt_ordFields gi hordGi) :=
    congrArg (fun x : Fin ev.ordFields.length => ev.ordFields[x]) hq'Fin
  change (ev.ordFields[q']'hqNf).val = gi.val
  rw [hfin, hget]

private theorem blockOf_supportConvT_mentions (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c))
    (τ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta g).val)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length))
    (hτEmb : ∀ w,
      τ (Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c
          (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)))
        (supportOrdEmb P b syn bev s c
          (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)
          (supportFinsT (syn.pubFields s c)
            (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length) w) =
      toSupportPrefix P b syn bev s c
        (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)
        (supportFinsT (syn.pubFields s c)
          (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length
        (Nat.le_refl _) w) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
    let L := supportFinsT (syn.pubFields s c) g'.val
    let incl : Ren (bev.fe.np + L.length) (bev.fe.np + g.val) :=
      supportInclPrefix bev.fe.np g'.val L.length g'.val L (Nat.le_refl _) (fun i _ => (L.get i).isLt)
    let perm := (blockDecor P b syn bev).ctorPerm (.inl s) c
    ∀ (q' : Nat) (hq' : q' < (perm.toMeta g).val),
      q' < (blockSig P b syn bev).allCtorNfields (.inl s) c →
      (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).entry
        (p := bev.fe.np + (perm.toMeta g).val) (Nat.zero_le _)
        (by have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; have := (perm.toMeta g).isLt; omega)).mentions
        ⟨bev.fe.np + q', by omega⟩ = true →
      (perm.toLean ⟨q', by have := (perm.toMeta g).isLt; omega⟩).val < g.val ∧
      Term.RawSupport ((b.types[s]).ctors[c]).sig.type bev.fe.np g.val
        (perm.toLean ⟨q', by have := (perm.toMeta g).isLt; omega⟩).val ∧
      ((b.types[s]).ctors[c]).sig.type.rawUses bev.fe.np
        (perm.toLean ⟨q', by have := (perm.toMeta g).isLt; omega⟩).val ∧
      ∃ v : Var (bev.fe.np + L.length),
        (incl v).val = bev.fe.np + (perm.toLean ⟨q', by have := (perm.toMeta g).isLt; omega⟩).val ∧
        τ ⟨bev.fe.np + q', by dsimp only [perm] at hq'; omega⟩ = .var v := by
  intro I E₁ ev g' L incl perm q' hq' hqNf hmen
  let emb := Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g'))
    (supportOrdEmb P b syn bev s c g' L.length)
  rw [support_posEntry_eq P b syn bev s c hq g'] at hmen
  obtain ⟨w, hwEq, _⟩ := expr_mentions_rename_ex _ _ _ hmen
  have hwVal : (emb w).val = bev.fe.np + q' := congrArg Fin.val hwEq
  have hwGe : ¬ (w.val < bev.fe.np) := by
    intro hlt; simp only [emb, Ren.comp, Fin.val_castLE, supportOrdEmb, hlt, ↓reduceDIte] at hwVal; omega
  have hwLt : w.val < bev.fe.np + (supportOrdBefore P b syn bev s c g' L.length).length := w.isLt
  have hkLt : w.val - bev.fe.np < (supportOrdBefore P b syn bev s c g' L.length).length := by omega
  let k : Fin (supportOrdBefore P b syn bev s c g' L.length).length := ⟨w.val - bev.fe.np, hkLt⟩
  let i : Fin L.length := (supportOrdBefore P b syn bev s c g' L.length)[w.val - bev.fe.np]'hkLt
  let gi := supportField bev.fe g' (L.get i)
  have hordGi := supportOrdBefore_get_isOrd P b syn bev s c g' L.length (Nat.le_refl _) k
  have hq'Eq : q' = (ev.ordBefore gi.val).length := by
    simp only [emb, Ren.comp, supportOrdEmb, hwGe, ↓reduceDIte] at hwVal
    change bev.fe.np + (ev.ordBefore (L.get i).val).length = bev.fe.np + q' at hwVal
    have hOrdLen : (ev.ordBefore gi.val).length = (ev.ordBefore (L.get i).val).length := rfl
    omega
  have hToLean : (perm.toLean ⟨q', by have := (perm.toMeta g).isLt; omega⟩).val = gi.val :=
    blockOf_supportConvT_mentions_toLean P b syn bev s c g q' hq' hqNf gi hordGi hq'Eq
  have ⟨hRawSup, hRawUsesGi⟩ := blockOf_supportConvT_mentions_raw P b syn bev hlay s c g i
  refine ⟨by rw [hToLean]; exact (L.get i).isLt, by rw [hToLean]; exact hRawSup,
    by rw [hToLean]; exact hRawUsesGi,
    ⟨bev.fe.np + i.val, by have := i.isLt; omega⟩, ?_, ?_⟩
  · simp only [incl, supportInclPrefix, show ¬ (bev.fe.np + i.val < bev.fe.np) by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hToLean]; rfl
  · have hvEq : (⟨bev.fe.np + q', Nat.add_lt_add_left hq' bev.fe.np⟩ : Var (bev.fe.np + (perm.toMeta g).val)) = emb w := hwEq.symm
    rw [hvEq, hτEmb w]
    simp only [toSupportPrefix, hwGe, ↓reduceDIte]
    apply congrArg Expr.var; ext; rfl

private theorem blockOf_supportConvT_conv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c))
    (τ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta g).val)
      (bev.fe.np + (supportFinsT (syn.pubFields s c) (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length))
    (hτEmb : ∀ w,
      τ (Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c
          (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)))
        (supportOrdEmb P b syn bev s c
          (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)
          (supportFinsT (syn.pubFields s c)
            (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length) w) =
      toSupportPrefix P b syn bev s c
        (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)
        (supportFinsT (syn.pubFields s c)
          (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length
        (Nat.le_refl _) w) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
    let ΓS := (E₁.get .here).block.params ++
      primMapCtx P b syn bev (supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g')
    let perm := (blockDecor P b syn bev).ctorPerm (.inl s) c
    E₁[ΓS] ⊢ primMap P b syn bev (bev.support s c hq g').domW ≡
      (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).entry
        (p := bev.fe.np + (perm.toMeta g).val) (Nat.zero_le _)
        (by have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl; have := (perm.toMeta g).isLt; omega)).subst τ typ := by
  intro I E₁ ev g' ΓS perm
  let p := b.types.length
  let r := syn.registry.length
  let L := supportFinsT (syn.pubFields s c) g'.val
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hPosSub : (((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).entry
        (p := bev.fe.np + (perm.toMeta g).val) (Nat.zero_le _) (by have := (perm.toMeta g).isLt; omega)).subst τ =
      (supportPosExpr P b syn bev s c hq g').subst (toSupportPrefix P b syn bev s c g' L.length (Nat.le_refl _)) := by
    rw [support_posEntry_eq P b syn bev s c hq g', Expr.rename_subst]
    congr 1; funext w; exact hτEmb w
  rw [hPosSub]
  have hRest := support_restore_ctxEquiv P b syn bev hlay s c hq g'
  have hCtxEqNR := primMap_ctxEquiv P b syn bev hRest.2.2.1
  have hNoRecToAll : ∀ {n : Nat} {G₁ G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
      CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
    intro n G₁ G₂ h; induction h with
    | nil => exact .nil
    | snoc _ hA ih => exact .snoc ih (hA.mono (K₂ := .all) (fun _ _ _ => trivial))
  have hCtxEq := hNoRecToAll hCtxEqNR
  have hParamsEq : primMapCtx P b syn bev (bev.fe.paramsUp p) = (E₁.get .here).block.params := by
    have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
    rw [hblk, FormerEv.paramsUp, primMapCtx, axMapCtx_of_prefix]; rfl
  have hCtxEq' : CtxEquiv E₁
      ((E₁.get .here).block.params ++ extMapCtx P b syn bev (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g'))
      ΓS := by
    rw [primMapCtx, axMapCtx_append, primMapCtx, axMapCtx_append] at hCtxEq
    change CtxEquiv E₁
      (primMapCtx P b syn bev (bev.fe.paramsUp p) ++ primMapCtx P b syn bev (restoreMapCtx P b syn bev (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g')))
      (primMapCtx P b syn bev (bev.fe.paramsUp p) ++ primMapCtx P b syn bev (supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g')) at hCtxEq
    rw [hParamsEq, primMapCtx_restoreMapCtx_eq_extMapCtx] at hCtxEq
    exact hCtxEq
  have hDomEq := (primMap_defeq P b syn bev hRest.2.2.2).mono (K₂ := .all) (fun _ _ _ => trivial)
  rw [primMapCtx, axMapCtx_append, ← primMapCtx, hParamsEq, primMap_restoreMap_eq_extMap] at hDomEq
  have hConvExp := support_posExpr_conv P b syn bev hlay s c hq g'
  dsimp only at hConvExp
  have hExtParams : extMapCtx P b syn bev (bev.fe.paramsUp (p + r) ++ supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g') =
      (E₁.get .here).block.params ++ extMapCtx P b syn bev (supportTele bev.fe (bev.support s c hq) (bev.inc s c hq) g') := by
    rw [extMapCtx, axMapCtx_append]
    congr 1
    have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
    rw [hblk, FormerEv.paramsUp, axMapCtx_of_prefix]; rfl
  rw [hExtParams] at hConvExp
  have hConvS : E₁[ΓS] ⊢ extMap P b syn bev (bev.support s c hq g').dom ≡
      (supportPosExpr P b syn bev s c hq g').subst (toSupportPrefix P b syn bev s c g' L.length (Nat.le_refl _)) typ :=
    typeEq_map_ctx (ctxEquiv_toRight hCtxEq') hConvExp
  exact (Relation.TransGen.single ⟨(bev.support s c hq g').uW, hDomEq.symm⟩).trans hConvS

/-- `SupportConvT` for every written field `g` of a qualifying primary constructor `(s, c)`. -/
theorem blockOf_supportConvT (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c)) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let dec := blockDecor P b syn bev
    SupportConvT E₁ ((b.types[s]).ctors[c]).sig.type
      ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c)
      ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c)
      (dec.ctorPerm (.inl s) c)
      ((blockSig P b syn bev).allCtorNfields (.inl s) c) g := by
  intro I E₁ dec
  let p := b.types.length
  let r := syn.registry.length
  let j := Fin.castAdd r s
  let cExp := c.cast (bev.dims_prim_ctors s)
  let ev := bev.ctor j cExp
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  let g' : Fin ev.nf := g.cast hArityNf
  let L := supportFinsT (syn.pubFields s c) g'.val
  have hboundG : ∀ i : Fin L.length, i.val < L.length → (L.get i).val < g'.val := fun i _ => (L.get i).isLt
  have hMonoL : ∀ (i₁ i₂ : Fin L.length), i₁ < i₂ → (L.get i₁).val < (L.get i₂).val :=
    supportFinsT_strictMono (syn.pubFields s c) g'.val
  let incl : Ren (bev.fe.np + L.length) (bev.fe.np + g.val) :=
    supportInclPrefix bev.fe.np g'.val L.length g'.val L (Nat.le_refl _) hboundG
  let ΓS := (E₁.get .here).block.params ++
    primMapCtx P b syn bev (supportTeleW bev.fe (bev.support s c hq) (bev.inc s c hq) g')
  let A := primMap P b syn bev (bev.support s c hq g').domW
  let perm := dec.ctorPerm (.inl s) c
  let emb : Ren (bev.fe.np + (supportOrdBefore P b syn bev s c g' L.length).length)
      (bev.fe.np + (perm.toMeta g).val) :=
    Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g'))
      (supportOrdEmb P b syn bev s c g' L.length)
  have hembInj : Function.Injective emb := blockOf_supportConvT_emb_inj P b syn bev s c g
  let τ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + (perm.toMeta g).val) (bev.fe.np + L.length) :=
    fun v =>
      if hv : v.val < bev.fe.np then .var ⟨v.val, by omega⟩
      else
        if h : ∃ w : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g' L.length).length), emb w = v then
          toSupportPrefix P b syn bev s c g' L.length (Nat.le_refl _) (Classical.choose h)
        else .sort .zero
  have hτEmb : ∀ w, τ (emb w) = toSupportPrefix P b syn bev s c g' L.length (Nat.le_refl _) w := by
    intro w
    by_cases hw : w.val < bev.fe.np
    · have hew : (emb w).val < bev.fe.np := by simp [emb, Ren.comp, supportOrdEmb, hw]
      have hewVal : (emb w).val = w.val := by simp [emb, Ren.comp, supportOrdEmb, hw]
      simp only [τ, hew, ↓reduceDIte, toSupportPrefix, hw]
      apply congrArg Expr.var; ext; exact hewVal
    · have hew : ¬ (emb w).val < bev.fe.np := by simp [emb, Ren.comp, supportOrdEmb, hw]
      have hex : ∃ w', emb w' = emb w := ⟨w, rfl⟩
      simp only [τ, hew, ↓reduceDIte, hex]
      have hch : Classical.choose hex = w := hembInj (Classical.choose_spec hex)
      rw [hch]
  refine ⟨L.length, ΓS, incl, A, τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; simp only [incl, supportInclPrefix, hv, ↓reduceDIte]
  · exact supportInclPrefix_strictMono bev.fe.np g'.val L.length g'.val L (Nat.le_refl _) hboundG hMonoL
  · exact blockOf_supportConvT_rawSupport P b syn bev hlay s c g
  · exact supportTeleW_get_subst_incl P b syn bev s c hq g
  · exact blockOf_supportConvT_entry P b syn bev s c hq g
  · intro v hv; dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hv)]
  · exact blockOf_supportConvT_mentions P b syn bev hlay s c hq g τ hτEmb
  · exact blockOf_supportConvT_conv P b syn bev hlay s c hq g τ hτEmb

private theorem blockOf_writtenCtorTeleT_shape (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let pubEv := bev.pubCtor s c
    let dec := blockDecor P b syn bev
    let Pw := primMapCtx P b syn bev pubEv.cparams
    let hd := (indHeadSpec E₁ .here s Level.param).term
    let w : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c) :=
      hd.wkClosed.apps (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
    primMap P b syn bev pubEv.ty = (Pw ++ dec.srcFields (.inl s) c).pi w := by
  intro I E₁ pubEv dec Pw hd w
  let p := b.types.length
  let r := syn.registry.length
  let ev := bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have hHdEq : hd = primTerm P b syn bev s Level.param := by
    have h := famIndTerm_eq_primTerm P b syn bev s Level.param
    rw [← h]; unfold hd indHeadSpec famIndTerm
    have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
    simp only [hblk, Inductive.map, Inductive.argTele]
    rfl
  rw [pubEv.ty_shape]
  change axMap stepSig (primTerm P b syn bev) ((pubEv.cparams ++ pubEv.W).pi _) = _
  rw [axMap_pi, axMapCtx_append]
  have hpiCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
      (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
      (B : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁),
      (G₁ ++ G₂).pi B = (G₁ ++ G₂.castEnd hn).pi (B.rename (Fin.cast hn)) := by
    intro _ _ hn G₁ G₂ B; subst hn
    rw [show Fin.cast (rfl : _ = _) = Ren.id from rfl, Expr.rename_id]; rfl
  rw [hpiCast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm))]
  congr 1
  rw [axMap_apps, expr_apps_rename]
  have hhd : (axMap stepSig (primTerm P b syn bev) (famAxConst P.ζ syn.universes.length p s)).rename
        (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm))) =
      hd.wkClosed := by
    rw [hHdEq]; unfold famAxConst
    rw [axMap_const_fam stepSig (primTerm P b syn bev) s Level.param,
      Expr.wkClosed_eq_rename, Expr.wkClosed_eq_rename, Expr.rename_rename]
    congr 1; funext v; exact v.elim0
  have hnidx0 : bev.fe.nidx (Fin.castAdd r s) = 0 := hq.2.2
  have happs0 : ∀ (nidx : Nat) (hn : nidx = 0)
      (f : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c))
      (ps : Fin bev.fe.np → _) (is : Fin nidx → _),
      f.apps (Fin.append ps is) = f.apps ps := by
    intro nidx hn f ps is; subst hn
    congr 1; funext u; exact Fin.append_left ps is u
  have hrenArgs : (fun u => (axMap stepSig (primTerm P b syn bev)
        (Fin.append (paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW u)).rename
        (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)))) =
      Fin.append (fun q : Fin bev.fe.np => Expr.var ⟨q.val, by omega⟩)
        (fun i => (axMap stepSig (primTerm P b syn bev) (pubEv.isW i)).rename
          (Fin.cast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)))) := by
    funext u; cases u using Fin.addCases with
    | left q =>
      simp only [Fin.append_left, paramVars]
      rw [show axMap stepSig (primTerm P b syn bev) (.var _) = .var _ from rfl, Expr.rename.var]; rfl
    | right i => simp [Fin.append_right]
  rw [hhd, hrenArgs]
  exact happs0 (bev.fe.nidx (Fin.castAdd r s)) hnidx0 hd.wkClosed _ _

private theorem blockOf_writtenCtorTeleT_ret (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (hPwEq : CtxEquiv (P.E.snoc (.inductive (blockOf P b syn bev)))
      (primMapCtx P b syn bev (bev.pubCtor s c).cparams)
      ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params)
    (hPubWF_full : (P.E.snoc (.inductive (blockOf P b syn bev)))[
      ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.params ++
        (blockDecor P b syn bev).srcFields (.inl s) c] ⊢ ok) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let pubEv := bev.pubCtor s c
    let dec := blockDecor P b syn bev
    let Pw := primMapCtx P b syn bev pubEv.cparams
    let hd := (indHeadSpec E₁ .here s Level.param).term
    let w : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c) :=
      hd.wkClosed.apps (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
    E₁[Pw ++ dec.srcFields (.inl s) c] ⊢ w ≡
      .ind .here s Level.param
        (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
        hi.elim typ := by
  intro I E₁ pubEv dec Pw hd w
  let p := b.types.length
  let r := syn.registry.length
  let ev := bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have hHdEq : hd = primTerm P b syn bev s Level.param := by
    have h := famIndTerm_eq_primTerm P b syn bev s Level.param
    rw [← h]; unfold hd indHeadSpec famIndTerm
    have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
    simp only [hblk, Inductive.map, Inductive.argTele]
    rfl
  have hParamsEq : primMapCtx P b syn bev (bev.fe.paramsUp p) = (E₁.get .here).block.params := by
    have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
    rw [hblk, FormerEv.paramsUp, primMapCtx, axMapCtx_of_prefix]; rfl
  have hPubW_wf : TeleWF bev.fe.pubEnv (fun _ => True) (bev.fe.paramsUp p) pubEv.W :=
    pubCtor_W_teleWF pubEv
  have hSubNoRec : SubstWFR E₁ .noRec ((bev.fe.params ++ bev.fe.indices (Fin.castAdd r s)).map stepSig)
      ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c)
      (Fin.append (fun q : Fin bev.fe.np => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
        (fun i => hi.elim (i.cast (by rfl)))) := by
    intro v; cases v using Fin.addCases with
    | left q =>
      simp only [Fin.append_left]
      have hget : ((bev.fe.params ++ bev.fe.indices (Fin.castAdd r s)).map stepSig).get (Fin.castAdd _ q) =
          ((E₁.get .here).block.params.get q).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
        have hca : Fin.castAdd (bev.fe.nidx (Fin.castAdd r s)) q = q.castLE (Nat.le_add_right _ _) := Fin.ext rfl
        rw [Ctx.map_append, hca, ctx_get_append_left, hblk]; rfl
      rw [hget, Expr.rename_subst]
      have hpre : Subst.precomp
            (Fin.append
              (fun q : Fin bev.fe.np => (Expr.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ :
                Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
                  (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c)))
              (fun i : Fin (bev.fe.nidx (Fin.castAdd r s)) => hi.elim (i.cast (by rfl))))
            (Fin.castLE (Nat.le_add_right bev.fe.np (bev.fe.nidx (Fin.castAdd r s)))) =
            fun q : Fin bev.fe.np => (Expr.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ :
              Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
                (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c)) := by
        funext u; exact Fin.append_left _ _ u
      rw [hpre]
      have hPubWF_noRec : E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢[.noRec] ok := by
        have h0 := (primMap_teleWF P b syn bev (ctxWF_to_teleWF (hPubW_wf.appendCtxWF (paramsUp_pub_wf bev.fe)))).appendCtxWF .nil
        have h : E₁[primMapCtx P b syn bev (bev.fe.paramsUp p ++ pubEv.W)] ⊢[.noRec] ok := by
          simpa [primMapCtx, axMapCtx, Tele.map, Tele.nil_append] using h0
        rw [primMapCtx, axMapCtx_append, ← primMapCtx, hParamsEq] at h
        have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
            (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
            (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
            (E₁[G₁ ++ G₂] ⊢[.noRec] ok) → E₁[G₁ ++ G₂.castEnd hn] ⊢[.noRec] ok := by
          intro _ _ hn _ _ h; subst hn; exact h
        exact hcast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)) _ _ h
      have hv := hPubWF_noRec.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩
      have hget' : ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c).get ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ =
          ((E₁.get .here).block.params.get q).subst (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩) := by
        have hqc : (⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ : Var (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c)) =
            q.castLE (Nat.le_add_right _ _) := Fin.ext rfl
        rw [hqc, ctx_get_append_left, ← Expr.subst_vars]; congr 1
      rwa [hget'] at hv
    | right i => exact hi.elim i
  have hBeta := (extTerm_apps_defeqNoRec P b syn bev hlay (Fin.castAdd r s)
    (fun q => .var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩)
    (fun i => hi.elim (i.cast (by rw [toSortIdx_castAdd])))
    hSubNoRec).mono (K₂ := .all) (fun _ _ _ => trivial)
  have hts : toSortIdx p r (Fin.castAdd r s) = .inl s := toSortIdx_castAdd p r s
  have hext : extTerm P b syn bev (Fin.castAdd r s) Level.param = hd := by
    rw [hHdEq]; unfold extTerm; rw [hts]
  have hsort : (E₁.get .here).block.sortType .here (toSortIdx p r (Fin.castAdd r s)) Level.param
      (fun q : Fin (blockSig P b syn bev).nparams => (Expr.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ :
        Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
          (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c)))
      (fun i => hi.elim (i.cast (by rw [toSortIdx_castAdd]))) =
      .ind .here s Level.param
        (fun q : Fin (blockSig P b syn bev).nparams => (Expr.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ :
          Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
            (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c))) hi.elim := by
    have hg : ∀ (s' : (blockSig P b syn bev).SortIdx) (hs : s' = .inl s)
        (is' : Fin ((blockSig P b syn bev).allNindices s') → _),
        (E₁.get .here).block.sortType .here s' Level.param
          (fun q : Fin (blockSig P b syn bev).nparams => (Expr.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ :
            Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
              (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c))) is' =
        .ind .here s Level.param
          (fun q : Fin (blockSig P b syn bev).nparams => (Expr.var ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩ :
            Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
              (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c))) hi.elim := by
      intro s' hs is'; subst hs; dsimp [Inductive.sortType]; congr 1; funext i; exact hi.elim i
    exact hg _ hts _
  have happs0 : ∀ (nidx : Nat) (hn : nidx = 0)
      (f : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c))
      (ps : Fin bev.fe.np → _) (is : Fin nidx → _),
      f.apps (Fin.append ps is) = f.apps ps := by
    intro nidx hn f ps is; subst hn
    congr 1; funext u; exact Fin.append_left ps is u
  rw [hext, hsort, happs0 (bev.fe.nidx (Fin.castAdd r s)) hq.2.2] at hBeta
  have hFullEq : CtxEquiv E₁ ((E₁.get .here).block.params ++ dec.srcFields (.inl s) c)
      (Pw ++ dec.srcFields (.inl s) c) := by
    have hgo : ∀ {m : Nat} (Δ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np m),
        (E₁[(E₁.get .here).block.params ++ Δ] ⊢ ok) →
        CtxEquiv E₁ ((E₁.get .here).block.params ++ Δ) (Pw ++ Δ) := by
      intro m Δ; induction Δ with
      | nil => intro _; exact ctxEquiv_symm hPwEq
      | snoc Δ' A ih =>
        intro hwf
        cases hwf with
        | snoc hwf' hA =>
          obtain ⟨uA, hA⟩ := hA
          exact .snoc (ih hwf') (.single ⟨uA, hA⟩)
    exact hgo (dec.srcFields (.inl s) c) hPubWF_full
  exact typeEq_map_ctx (ctxEquiv_toRight hFullEq) (.single ⟨I.level, hBeta⟩)

private theorem blockOf_writtenCtorTeleT_wf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let pubEv := bev.pubCtor s c
    let dec := blockDecor P b syn bev
    let Pw := primMapCtx P b syn bev pubEv.cparams
    CtxEquiv E₁ Pw (E₁.get .here).block.params ∧
    (E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢ ok) ∧
    (E₁[Pw ++ dec.srcFields (.inl s) c] ⊢ ok) := by
  intro I E₁ pubEv dec Pw
  let p := b.types.length
  let r := syn.registry.length
  let ev := bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hArityNf : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
  have hParamsEq : primMapCtx P b syn bev (bev.fe.paramsUp p) = (E₁.get .here).block.params := by
    have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
    rw [hblk, FormerEv.paramsUp, primMapCtx, axMapCtx_of_prefix]; rfl
  have hNoRecToAll : ∀ {n : Nat} {G₁ G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
      CtxEquivNoRec P.E I G₁ G₂ → CtxEquiv E₁ G₁ G₂ := by
    intro n G₁ G₂ h; induction h with
    | nil => exact .nil
    | snoc _ hA ih => exact .snoc ih (hA.mono (K₂ := .all) (fun _ _ _ => trivial))
  have hPwEq : CtxEquiv E₁ Pw (E₁.get .here).block.params := by
    have h := hNoRecToAll (primMap_ctxEquiv P b syn bev (cparams_ctxEquiv pubEv.cparams_conv))
    rwa [hParamsEq] at h
  have hPubW_wf : TeleWF bev.fe.pubEnv (fun _ => True) (bev.fe.paramsUp p) pubEv.W :=
    pubCtor_W_teleWF pubEv
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
      (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
      (E₁[G₁ ++ G₂] ⊢ ok) → E₁[G₁ ++ G₂.castEnd hn] ⊢ ok := by
    intro _ _ hn _ _ h; subst hn; exact h
  have hPubWF_full : E₁[(E₁.get .here).block.params ++ dec.srcFields (.inl s) c] ⊢ ok := by
    have h := primMap_ctxWF P b syn bev (hPubW_wf.appendCtxWF (paramsUp_pub_wf bev.fe))
    rw [primMapCtx, axMapCtx_append, ← primMapCtx, hParamsEq] at h
    exact hcast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)) _ _ h
  have hPwWF_full : E₁[Pw ++ dec.srcFields (.inl s) c] ⊢ ok := by
    have hpubC : CtxEquiv bev.fe.pubEnv (bev.fe.paramsUp p) pubEv.cparams :=
      ctxEquiv_symm (cparams_ctxEquiv pubEv.cparams_conv)
    have hPwEqNR : CtxEquivNoRec P.E I (E₁.get .here).block.params Pw := by
      have h := primMap_ctxEquiv P b syn bev hpubC
      rwa [hParamsEq] at h
    have h1 := primMap_teleWF P b syn bev hPubW_wf
    rw [hParamsEq] at h1
    have h2 := teleWFR_mono (K₂ := .all) (fun _ _ _ => trivial) (teleWFNoRec_ctxEquiv hPwEqNR h1)
    have hParamsWF : E₁[(E₁.get .here).block.params] ⊢ ok := by
      have h := primMap_ctxWF P b syn bev (paramsUp_pub_wf bev.fe)
      rwa [hParamsEq] at h
    exact hcast (congrArg (bev.fe.np + ·) ((bev.nf_eq s c).trans hArityNf.symm)) _ _
      (h2.appendCtxWF (ctxEquiv_wf_left hPwEq hParamsWF))
  exact ⟨hPwEq, hPubWF_full, hPwWF_full⟩

/-- `WrittenCtorTeleT` for every qualifying primary constructor `(s, c)` in `E₁`. -/
theorem blockOf_writtenCtorTeleT (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (ρ₁ : Roles (P.E.snoc (.inductive (blockOf P b syn bev))) P.pre.step)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    (hlvl0 : ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.level = .zero)
    (huniq : ∀ c' : Fin ((blockSig P b syn bev).nctors s), c' = c) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    WrittenCtorTeleT E₁ .here ρ₁ ((b.types[s]).ctors[c]).sig.type s c hi
      (blockDecor P b syn bev) (primMap P b syn bev (bev.pubCtor s c).ty) := by
  intro I E₁
  let r := syn.registry.length
  let pubEv := bev.pubCtor s c
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s := by
    refine ⟨?_, ?_, ?_⟩
    · have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
      rw [hblk] at hlvl0; exact hlvl0
    · have hge : 0 < (b.types[s]).ctors.length := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      have hle : (b.types[s]).ctors.length ≤ 1 := by
        by_contra hgt; push Not at hgt
        have h0 : (⟨0, by change 0 < (b.types[s]).ctors.length; omega⟩ : Fin ((blockSig P b syn bev).nctors s)) = c :=
          huniq ⟨0, by change 0 < (b.types[s]).ctors.length; omega⟩
        have h1 : (⟨1, by change 1 < (b.types[s]).ctors.length; omega⟩ : Fin ((blockSig P b syn bev).nctors s)) = c :=
          huniq ⟨1, by change 1 < (b.types[s]).ctors.length; omega⟩
        have h01 : (0 : Nat) = 1 := congrArg Fin.val (h0.trans h1.symm)
        cases h01
      exact Nat.le_antisymm hle hge
    · by_contra hne
      have hpos : 0 < bev.fe.nidx (Fin.castAdd r s) := Nat.pos_of_ne_zero hne
      exact hi.elim ⟨0, hpos⟩
  let Pw := primMapCtx P b syn bev pubEv.cparams
  let hd : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 :=
    (indHeadSpec E₁ .here s Level.param).term
  let w : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
      (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c) :=
    hd.wkClosed.apps (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩)
  have ⟨hPwEq, hPubWF_full, hPwWF_full⟩ := blockOf_writtenCtorTeleT_wf P b syn bev s c
  refine ⟨Pw, w, ?_, hPwEq, hPubWF_full, hPwWF_full, ?_, ?_, ?_, ?_⟩
  · exact blockOf_writtenCtorTeleT_shape P b syn bev s c hq
  · exact blockOf_writtenCtorTeleT_ret P b syn bev hlay s c hi hq hPwEq hPubWF_full
  · refine ⟨hd, ?_, rfl⟩
    unfold Roles.denote
    have hfin : listToFinFun ((List.finRange syn.universes.length).map (Level.param : Param syn.universes.length → Level syn.universes.length))
        syn.universes.length = some Level.param := by
      unfold listToFinFun
      simp only [List.length_map, List.length_finRange, ↓reduceDIte]
      congr 1; funext i; simp [List.getElem_finRange]
    simp [hfin, hd]
  · exact blockOf_rawUses_iff_srcFieldMentioned P b syn bev hlay s c hq
  · exact fun g => blockOf_supportConvT P b syn bev hlay s c hq g

end SupportConvProof

/-! ### Section 6: Propositional Projection Motive Invariant -/

section PropProjHere

/-- Folding a well-formed telescope over a sort-typed body yields a sort-typed Π-type. -/
private theorem ctx_pi_sort_exists {ζ : Sigs} {E : Env ζ} {ℓ a : Nat} :
    ∀ {b : Nat} {Γ : Ctx ζ ℓ 0 a} (Δ : Ctx ζ ℓ a b) {body : Expr ζ ℓ b} {u : Level ℓ},
      TeleWF E (fun _ => True) Γ Δ →
      (E[Γ ++ Δ] ⊢ body : .sort u) →
      ∃ u' : Level ℓ, E[Γ] ⊢ Δ.pi body : .sort u'
  | _, _, .nil, _, u, _, hbody => ⟨u, hbody⟩
  | _, _, .snoc Δ₀ _, _, _, .snoc hΔ₀ ⟨_, _, ht⟩, hbody =>
    ctx_pi_sort_exists Δ₀ hΔ₀ (.forallEDF ht hbody hbody)

/-- `supportPosExpr` is well-typed in `E₁[(supportOrdCtx ... L.length).map stepSig]`! -/
private theorem supportPosExpr_typed (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let L := supportFinsT (syn.pubFields s c) g.val
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let ΓSO := (supportOrdCtx P b syn bev s c hq g L.length (Nat.le_refl _)).map stepSig
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    match (bev.supported s c hq g).exit with
    | .ordinary _ _ =>
      E₁[ΓSO] ⊢ supportPosExpr P b syn bev s c hq g : .sort (ev.u g)
    | .recursive _ _ _ _ _ _ =>
      ∃ u_r : Level syn.universes.length,
        E₁[ΓSO] ⊢ supportPosExpr P b syn bev s c hq g : .sort u_r := by
  intro I E₁ L stepSig ΓSO ev
  cases hEx : (bev.supported s c hq g).exit with
  | ordinary O hconv =>
    have hPosEq : supportPosExpr P b syn bev s c hq g =
        ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) O).subst
          (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _))).map stepSig := by
      unfold supportPosExpr; dsimp only; rw [hEx]
    rw [hPosEq]
    have hσ := (supportCollapseSubst_wf P b syn bev hlay s c hq g L.length (Nat.le_refl _)).2
    rw [teleTake_full] at hσ
    have hOcol := (axInst_sound (formerCollapseInst P bev.fe) (bev.fe.exp_to_tele hconv.right)).substitution hσ
    have hOcol' : P.E[supportOrdCtx P b syn bev s c hq g L.length (Nat.le_refl _)] ⊢
        (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) O).subst
          (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) : .sort (ev.u g) := hOcol
    exact hOcol'.map (Env.Prefix.step .refl)
  | recursive arity Δ t κ hΔ hconv =>
    have hPosEq : supportPosExpr P b syn bev s c hq g =
        ((Ctx.substN (supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)) arity
          (axMapCtx Sigs.Prefix.refl (collapseTerm P bev.fe) Δ)).map stepSig).pi
          ((E₁.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t) Level.param
            (fun q => .var ⟨q.val, by dsimp [blockSig]; omega⟩)
            (fun i => ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe)
              (κ (i.cast (blockSig_allNindices_toSortIdx P b syn bev t)))).subst
              ((supportCollapseSubst P b syn bev s c hq g L.length (Nat.le_refl _)).liftN arity)).map stepSig)) := by
      unfold supportPosExpr; dsimp only; rw [hEx]
    rw [hPosEq]
    have ⟨hΔcol_wf, hBeta⟩ := support_rec_body_beta P b syn bev hlay s c hq g hEx
    have hΔ₁_wf := hΔcol_wf.map (Env.Prefix.step (entry := .inductive I) .refl)
    have hBody := (hBeta.right).mono (K₂ := .all) (fun _ _ _ => trivial)
    rw [Ctx.map_append] at hBody
    exact ctx_pi_sort_exists _ hΔ₁_wf hBody

/-- Helper: `supportPosExpr` renames to `ordinary f |>.type` (for an ordinary field `g`) or
`recFieldBaseType E₁ .here s c rIdx` (for a recursive field `g`). -/
private theorem support_fieldBase_eq (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let p := (blockDecor P b syn bev).ctorPerm (.inl s) c
    let gAr : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c) := g.cast ev.ordFields_add_recFields.symm
    let L := supportFinsT (syn.pubFields s c) g.val
    match splitFields (p.toMeta gAr) with
    | .inl f =>
      ∃ hlen : bev.fe.np + (ev.ordBefore g.val).length = bev.fe.np + f.val,
        (((E₁.get .here).block.ctors s c).ordinary f).type =
          ((supportPosExpr P b syn bev s c hq g).rename (supportOrdEmb P b syn bev s c g L.length)).rename (Fin.cast hlen)
    | .inr rIdx =>
      recFieldBaseType E₁ .here s c rIdx =
        ((supportPosExpr P b syn bev s c hq g).rename (supportOrdEmb P b syn bev s c g L.length)).rename
          (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np)) := by
  intro I E₁ ev p gAr L
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hblk : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
  have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hnfEq : (blockSig P b syn bev).allCtorNfields (.inl s) c = ev.ordFields.length := rfl
  have hEntry := support_posEntry_eq P b syn bev s c hq g
  dsimp only at hEntry
  cases hsp : splitFields (p.toMeta gAr) with
  | inl f =>
    have hord : ev.isRec g = false := by
      cases hr : ev.isRec g with
      | false => rfl
      | true =>
        have h2 : (p.toMeta gAr).val = ev.ordFields.length + (ev.recBefore g.val).length :=
          blockDecor_ctorPerm_toMeta_rec P b syn bev s c g hr
        have hlt : ¬ (p.toMeta gAr).val < (blockSig P b syn bev).allCtorNfields (.inl s) c := by omega
        simp [splitFields, hlt] at hsp
    have htm : (p.toMeta gAr).val = (ev.ordBefore g.val).length :=
      blockDecor_ctorPerm_toMeta_ord P b syn bev s c g hord
    have hfVal : f.val = (ev.ordBefore g.val).length := by
      have hlt : (p.toMeta gAr).val < (blockSig P b syn bev).allCtorNfields (.inl s) c := by
        rw [hnfEq, htm]; exact ev.ordBefore_lt_ordFields g hord
      simp only [splitFields, hlt, ↓reduceDIte, Sum.inl.injEq] at hsp
      have := congrArg Fin.val hsp; dsimp only at this; rw [← this]; exact htm
    have hlen : bev.fe.np + (ev.ordBefore g.val).length = bev.fe.np + f.val := by omega
    refine ⟨hlen, ?_⟩
    -- Compare via `hEntry` (whose `posCtx.entry` IS `ordinary f |>.type` cast along `hfVal.symm`)!
    have hPosOrd : ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).entry
          (p := bev.fe.np + (p.toMeta gAr).val) (Nat.zero_le _) (by have := (p.toMeta gAr).isLt; omega) =
        ((((E₁.get .here).block.ctors s c).ordinary f).type).rename
          (Fin.cast (show bev.fe.np + f.val = bev.fe.np + (p.toMeta gAr).val by rw [hfVal]; exact congrArg (bev.fe.np + ·) htm.symm)) := by
      rw [Ctx.entry_append_right (E₁.get .here).block.params _ (Nat.zero_le _) (Nat.le_add_right _ _) (by have := (p.toMeta gAr).isLt; omega)]
      simp only [posFields, Env.allFieldTele, Ctor.fieldTele]
      have hlt : (p.toMeta gAr).val < ((blockSig P b syn bev).ctors s c).nfields := by
        change (p.toMeta gAr).val < ev.ordFields.length
        rw [htm]; exact ev.ordBefore_lt_ordFields g hord
      rw [ctx_entry_castEnd, Ctx.entry_append_left _ _ (Nat.le_add_right _ _) (Nat.add_lt_add_left hlt bev.fe.np)]
      have hcastF : (⟨(p.toMeta gAr).val, hlt⟩ : Fin ((blockSig P b syn bev).ctors s c).nfields) = f :=
        Fin.ext (by rw [htm, hfVal])
      have hEnt := Ctor.ordinaryFieldTeleAux_entry ((E₁.get .here).block.ctors s c) .here Level.param .var
        ((blockSig P b syn bev).ctors s c).nfields le_rfl ⟨(p.toMeta gAr).val, hlt⟩
      have hliftId : ∀ n, Subst.liftN (Expr.var : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams _) n = Subst.id := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn => change (Subst.liftN Expr.var n).lift = Subst.id; rw [ihn]; exact Subst.lift_id
      rw [Ctor.ordinaryFieldTele, hEnt, hliftId, Expr.instL_param, Expr.subst_id]
      simp only [Fin.castLE_rfl]
      have hgo : ∀ (f₁ f₂ : Fin ((blockSig P b syn bev).ctors s c).nfields) (hf : f₁ = f₂)
          (hc : bev.fe.np + f₂.val = bev.fe.np + f₁.val),
          (((E₁.get .here).block.ctors s c).ordinary f₁).type =
          ((((E₁.get .here).block.ctors s c).ordinary f₂).type).rename (Fin.cast hc) := by
        intro f₁ f₂ hf hc; subst hf; rw [show Fin.cast hc = Ren.id from rfl, Expr.rename_id]
      exact hgo ⟨(p.toMeta gAr).val, hlt⟩ f hcastF _
    rw [hPosOrd] at hEntry
    have hren := congrArg (fun e => e.rename (Fin.cast (show bev.fe.np + (p.toMeta gAr).val = bev.fe.np + f.val by rw [hfVal]; exact congrArg (bev.fe.np + ·) htm))) hEntry
    rw [Expr.rename_rename, Expr.rename_rename] at hren
    have hid : Ren.comp (Fin.cast (show bev.fe.np + (p.toMeta gAr).val = bev.fe.np + f.val by rw [hfVal]; exact congrArg (bev.fe.np + ·) htm))
        (Fin.cast (show bev.fe.np + f.val = bev.fe.np + (p.toMeta gAr).val by rw [hfVal]; exact congrArg (bev.fe.np + ·) htm.symm)) = Ren.id := by
      funext v; ext; rfl
    have hcomp : Ren.comp (Fin.cast (show bev.fe.np + (p.toMeta gAr).val = bev.fe.np + f.val by rw [hfVal]; exact congrArg (bev.fe.np + ·) htm))
        (Ren.comp (Fin.castLE (ordBefore_le_toMeta P b syn bev s c g)) (supportOrdEmb P b syn bev s c g L.length)) =
        Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g L.length) := by
      funext v; ext; rfl
    rw [hid, Expr.rename_id, hcomp, ← Expr.rename_rename] at hren
    exact hren
  | inr rIdx =>
    have hrec : ev.isRec g = true := by
      cases hr : ev.isRec g with
      | true => rfl
      | false =>
        have h2 : (p.toMeta gAr).val = (ev.ordBefore g.val).length :=
          blockDecor_ctorPerm_toMeta_ord P b syn bev s c g hr
        have hlt : (p.toMeta gAr).val < (blockSig P b syn bev).allCtorNfields (.inl s) c := by
          rw [hnfEq, h2]; exact ev.ordBefore_lt_ordFields g hr
        simp [splitFields, hlt] at hsp
    have htm : (p.toMeta gAr).val = ev.ordFields.length + (ev.recBefore g.val).length :=
      blockDecor_ctorPerm_toMeta_rec P b syn bev s c g hrec
    have hrVal : rIdx.val = (ev.recBefore g.val).length := by
      have hge : ¬ (p.toMeta gAr).val < (blockSig P b syn bev).allCtorNfields (.inl s) c := by omega
      simp only [splitFields, hge, ↓reduceDIte, Sum.inr.injEq] at hsp
      have := congrArg Fin.val hsp; dsimp only at this; rw [← this]; omega
    -- Identify `posCtx.entry` with `(recFieldBaseType E₁ .here s c rIdx).rename (Fin.castAdd rIdx.val)`!
    have hidxEq : bev.fe.np + ev.ordFields.length + rIdx.val = bev.fe.np + (p.toMeta gAr).val := by omega
    have hPosRec : ((E₁.get .here).block.params ++ posFields E₁ .here (.inl s) c).entry
          (p := bev.fe.np + (p.toMeta gAr).val) (Nat.zero_le _) (by have := (p.toMeta gAr).isLt; omega) =
        (recFieldBaseType E₁ .here s c rIdx).rename
          (Ren.comp (Fin.cast hidxEq) (Fin.castAdd rIdx.val)) := by
      rw [Ctx.entry_append_right (E₁.get .here).block.params _ (Nat.zero_le _) (Nat.le_add_right _ _) (by have := (p.toMeta gAr).isLt; omega)]
      simp only [posFields, Env.allFieldTele, Ctor.fieldTele]
      have hnf0 : ((blockSig P b syn bev).ctors s c).nfields = ev.ordFields.length := rfl
      have hnr0 : ((blockSig P b syn bev).ctors s c).nrecFields = ev.recFields.length := rfl
      have hnrEq : (blockSig P b syn bev).allCtorNrecFields (.inl s) c = ev.recFields.length := rfl
      rw [ctx_entry_castEnd, Ctx.entry_append_right _ _ (Nat.le_add_right _ _)
        (by rw [hnf0]; omega) (by rw [hnfEq, hnrEq]; have := rIdx.isLt; omega)]
      have hordLen : (bev.ctor (Fin.castAdd (List.length syn.registry) s) (c.cast (bev.dims_prim_ctors s))).ordFields.length = ev.ordFields.length := rfl
      have hCastEq : (Ctor.recursiveFieldTele ((E₁.get .here).block.ctors s c) (E₁.get .here).block .here Level.param
            (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields)
            (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0)).entry
            (p := bev.fe.np + (p.toMeta gAr).val) (by rw [hnf0]; omega) (by rw [hnf0, hnr0]; have := rIdx.isLt; omega) =
          ((Ctor.recursiveFieldTele ((E₁.get .here).block.ctors s c) (E₁.get .here).block .here Level.param
            (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields)
            (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0)).entry
            (p := bev.fe.np + ev.ordFields.length + rIdx.val) (Nat.le_add_right _ _) (by rw [hnf0, hnr0]; have := rIdx.isLt; omega)).rename
            (Fin.cast hidxEq) := by
        have hgo : ∀ {p₁ p₂ : Nat} (hp : p₁ = p₂) (h1 : bev.fe.np + ev.ordFields.length ≤ p₁) (h2 : p₁ < bev.fe.np + ((blockSig P b syn bev).ctors s c).nfields + ((blockSig P b syn bev).ctors s c).nrecFields),
            (Ctor.recursiveFieldTele ((E₁.get .here).block.ctors s c) (E₁.get .here).block .here Level.param
              (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields)
              (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0)).entry (p := p₂) (hp ▸ h1) (hp ▸ h2) =
            ((Ctor.recursiveFieldTele ((E₁.get .here).block.ctors s c) (E₁.get .here).block .here Level.param
              (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields)
              (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0)).entry (p := p₁) h1 h2).rename (Fin.cast hp) := by
          intro p₁ p₂ hp _ _; subst hp; rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]
        exact hgo hidxEq _ _
      rw [hCastEq]
      have hSubId : Fin.append (fun i : Fin (blockSig P b syn bev).nparams =>
            (Expr.var i : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams).wkN ((blockSig P b syn bev).ctors s c).nfields)
          (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0) = Subst.id := by
        funext v; cases v using Fin.addCases with
        | left q => simp [Fin.append_left, Expr.wkN_eq_rename, Subst.id]; rfl
        | right f => simp [Fin.append_right, Expr.boundVars, Subst.id]
      have hRecEnt : Ctx.entry (p := bev.fe.np + ev.ordFields.length + rIdx.val)
          (((E₁.get .here).block.ctors s c).recursiveFieldTele (E₁.get .here).block .here Level.param
            (fun i => (Expr.var i).wkN ((blockSig P b syn bev).ctors s c).nfields)
            (Expr.boundVars (blockSig P b syn bev).nparams ((blockSig P b syn bev).ctors s c).nfields 0))
          (Nat.le_add_right _ _) (Nat.add_lt_add_left rIdx.isLt _) =
          (recFieldBaseType E₁ .here s c rIdx).rename (Fin.castAdd rIdx.val) := by
        simp only [Ctor.recursiveFieldTele, Ctor.recursiveFieldTeleAux, Ctx.entry_ofTypes, recFieldBaseType]
        rw [hSubId, Expr.wkN_eq_rename]
        simp only [Fin.castLE_rfl, id_eq]
        congr 1
        have hwkEq : (fun i : Fin (blockSig P b syn bev).nparams =>
            (Expr.var i : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (blockSig P b syn bev).nparams).wkN
              ((blockSig P b syn bev).ctors s c).nfields) =
            (fun p : Fin (blockSig P b syn bev).nparams =>
              Expr.var (Fin.castAdd ((blockSig P b syn bev).ctors s c).nfields p)) := by
          funext q; rw [Expr.wkN_eq_rename, Expr.rename.var]; rfl
        exact congrArg (fun f => (((E₁.get .here).block.ctors s c).recursive rIdx).instantiatedType (E₁.get .here).block .here Level.param f Subst.id) hwkEq
      rw [hRecEnt, Expr.rename_rename]
    rw [hPosRec] at hEntry
    have hinj : Function.Injective (Ren.comp (Fin.cast hidxEq) (Fin.castAdd rIdx.val)) := by
      intro v₁ v₂ h; apply Fin.ext; simpa [Ren.comp] using congrArg Fin.val h
    have hEq2 : (recFieldBaseType E₁ .here s c rIdx).rename (Ren.comp (Fin.cast hidxEq) (Fin.castAdd rIdx.val)) =
        (((supportPosExpr P b syn bev s c hq g).rename (supportOrdEmb P b syn bev s c g L.length)).rename
          (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np))).rename
          (Ren.comp (Fin.cast hidxEq) (Fin.castAdd rIdx.val)) := by
      rw [Expr.rename_rename, Expr.rename_rename]
      have hcomp : Ren.comp (Ren.comp (Fin.cast hidxEq) (Fin.castAdd rIdx.val))
          (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g.val) bev.fe.np)) =
          Fin.castLE (ordBefore_le_toMeta P b syn bev s c g) := by
        funext v; ext; rfl
      rw [hcomp]; exact hEntry
    exact expr_rename_inj hinj hEq2

/-- `supportOrdEmb` is injective for every prefix `m ≤ L.length`. -/
private theorem supportOrdEmb_inj (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m ≤ (supportFinsT (syn.pubFields s c) g'.val).length) :
    Function.Injective (supportOrdEmb P b syn bev s c g' m) := by
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let L := supportFinsT (syn.pubFields s c) g'.val
  intro v₁ v₂ heq
  have hval := congrArg Fin.val heq
  have hMonoL := supportFinsT_strictMono (syn.pubFields s c) g'.val
  by_cases h1 : v₁.val < bev.fe.np <;> by_cases h2 : v₂.val < bev.fe.np
  · simp only [supportOrdEmb, h1, h2, ↓reduceDIte] at hval; exact Fin.ext hval
  · simp only [supportOrdEmb, h1, h2, ↓reduceDIte] at hval; omega
  · simp only [supportOrdEmb, h1, h2, ↓reduceDIte] at hval; omega
  · simp only [supportOrdEmb, h1, h2, ↓reduceDIte] at hval
    let k₁ : Fin (supportOrdBefore P b syn bev s c g' m).length := ⟨v₁.val - bev.fe.np, by have := v₁.isLt; omega⟩
    let k₂ : Fin (supportOrdBefore P b syn bev s c g' m).length := ⟨v₂.val - bev.fe.np, by have := v₂.isLt; omega⟩
    let i₁ := (supportOrdBefore P b syn bev s c g' m)[k₁]
    let i₂ := (supportOrdBefore P b syn bev s c g' m)[k₂]
    have hord1 := supportOrdBefore_get_isOrd P b syn bev s c g' m hm k₁
    have hord2 := supportOrdBefore_get_isOrd P b syn bev s c g' m hm k₂
    have heqOrd : (ev.ordBefore (L.get i₁).val).length = (ev.ordBefore (L.get i₂).val).length := by
      change bev.fe.np + (ev.ordBefore (L.get i₁).val).length = bev.fe.np + (ev.ordBefore (L.get i₂).val).length at hval
      omega
    have hgi1 := ev.ordFields_get_ordBefore (supportField bev.fe g' (L.get i₁)) hord1
    have hgi2 := ev.ordFields_get_ordBefore (supportField bev.fe g' (L.get i₂)) hord2
    have hEqFin : supportField bev.fe g' (L.get i₁) = supportField bev.fe g' (L.get i₂) := by
      rw [← hgi1, ← hgi2]; congr 1
    have hLi : (L.get i₁).val = (L.get i₂).val := by simpa [supportField] using congrArg Fin.val hEqFin
    have hiEq : i₁ = i₂ := by
      rcases Nat.lt_trichotomy i₁.val i₂.val with h | h | h
      · exact absurd hLi (ne_of_lt (hMonoL i₁ i₂ h))
      · exact Fin.ext h
      · exact absurd hLi.symm (ne_of_lt (hMonoL i₂ i₁ h))
    have hnd : (supportOrdBefore P b syn bev s c g' m).Nodup :=
      (List.nodup_finRange L.length).filter _
    have hkEq : k₁.val = k₂.val := (List.Nodup.getElem_inj_iff hnd).mp hiEq
    apply Fin.ext; dsimp [k₁, k₂] at hkEq; omega

/-- Helper: inclusion `bev.inc g' i` on an ordinary support slot `i'` of `gi` lands at a non-parameter
slot in `L` strictly below `m` referencing the same field `g''`. -/
private theorem supportInc_ordSlot (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) g'.val).length)
    (i' : Fin (supportFinsT (syn.pubFields s c) (supportField bev.fe g' ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩)).val).length) :
    let L := supportFinsT (syn.pubFields s c) g'.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g' (L.get i)
    let Lgi := supportFinsT (syn.pubFields s c) gi.val
    let uInc := bev.inc s c hq g' i ⟨bev.fe.np + i'.val, Nat.add_lt_add_left i'.isLt bev.fe.np⟩
    ¬ uInc.val < bev.fe.np ∧ uInc.val < bev.fe.np + m ∧
      supportField bev.fe g' (L.get ⟨uInc.val - bev.fe.np, by
        have hLLen : L.length = (supportFinsT (syn.pubFields s c) g'.val).length := rfl
        have := uInc.isLt; omega⟩) =
        supportField bev.fe gi (Lgi.get i') := by
  intro L i gi Lgi uInc
  have huIncLt : uInc.val < bev.fe.np + m := uInc.isLt
  have hEq := bev.inc_eq s c hq g' i ⟨bev.fe.np + i'.val, Nat.add_lt_add_left i'.isLt bev.fe.np⟩
  have huGe : ¬ uInc.val < bev.fe.np := by
    intro hlt
    have h1 : (bev.inc s c hq g' i ⟨bev.fe.np + i'.val, Nat.add_lt_add_left i'.isLt bev.fe.np⟩).val < bev.fe.np := hlt
    simp only [supportThin, h1, show ¬ (bev.fe.np + i'.val < bev.fe.np) by omega, ↓reduceDIte] at hEq
    omega
  refine ⟨huGe, huIncLt, ?_⟩
  have h1 : ¬ (bev.inc s c hq g' i ⟨bev.fe.np + i'.val, Nat.add_lt_add_left i'.isLt bev.fe.np⟩).val < bev.fe.np := huGe
  simp only [supportThin, h1, show ¬ (bev.fe.np + i'.val < bev.fe.np) by omega, ↓reduceDIte, Nat.add_sub_cancel_left] at hEq
  apply Fin.ext
  dsimp only [supportField, L, Lgi, gi, i, uInc]
  exact Nat.add_left_cancel hEq

/-- Renaming from the ordinary support of `gi = supportField g' (L.get ⟨m, hm⟩)` into the ordinary
support prefix `m` of `g'`. -/
private def supportIncOrdRen (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) g'.val).length) :
    let L := supportFinsT (syn.pubFields s c) g'.val
    let gi := supportField bev.fe g' (L.get ⟨m, hm⟩)
    let Lgi := supportFinsT (syn.pubFields s c) gi.val
    Ren (bev.fe.np + (supportOrdBefore P b syn bev s c gi Lgi.length).length)
      (bev.fe.np + (supportOrdBefore P b syn bev s c g' m).length) :=
  fun u =>
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let L := supportFinsT (syn.pubFields s c) g'.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g' (L.get i)
    let Lgi := supportFinsT (syn.pubFields s c) gi.val
    if hu : u.val < bev.fe.np then ⟨u.val, by omega⟩
    else
      have huLt : u.val < bev.fe.np + (supportOrdBefore P b syn bev s c gi Lgi.length).length := u.isLt
      let k' : Fin (supportOrdBefore P b syn bev s c gi Lgi.length).length := ⟨u.val - bev.fe.np, by omega⟩
      let i' := (supportOrdBefore P b syn bev s c gi Lgi.length)[k']
      let uInc := bev.inc s c hq g' i ⟨bev.fe.np + i'.val, Nat.add_lt_add_left i'.isLt bev.fe.np⟩
      ⟨bev.fe.np + (supportOrdBefore P b syn bev s c g' (uInc.val - bev.fe.np)).length, by
        have ⟨huGe, huLt', hEqFin⟩ := supportInc_ordSlot P b syn bev s c hq g' m hm i'
        have huIncEq : uInc.val = (bev.inc s c hq g' ⟨m, hm⟩ ⟨bev.fe.np + i'.val, Nat.add_lt_add_left i'.isLt bev.fe.np⟩).val := rfl
        have hLLen : L.length = (supportFinsT (syn.pubFields s c) g'.val).length := rfl
        have hord'' : ev.isRec (supportField bev.fe g' (L.get ⟨uInc.val - bev.fe.np, by omega⟩)) = false := by
          rw [show supportField bev.fe g' (L.get ⟨uInc.val - bev.fe.np, by omega⟩) = supportField bev.fe gi (Lgi.get i') from hEqFin]
          exact supportOrdBefore_get_isOrd P b syn bev s c gi Lgi.length (Nat.le_refl _) k'
        have hs := supportOrdBefore_succ P b syn bev s c g' ⟨uInc.val - bev.fe.np, by omega⟩
        dsimp only at hs; rw [hord''] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        have hle := supportOrdBefore_mono_len P b syn bev s c g' (show (uInc.val - bev.fe.np) + 1 ≤ m by omega)
        omega⟩

private theorem supportIncOrdRen_comp (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) g'.val).length) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let L := supportFinsT (syn.pubFields s c) g'.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g' (L.get i)
    let Lgi := supportFinsT (syn.pubFields s c) gi.val
    Ren.comp (supportOrdEmb P b syn bev s c g' m) (supportIncOrdRen P b syn bev s c hq g' m hm) =
      Ren.comp (Fin.castLE (Nat.add_le_add_left (ordBefore_mono_len ev (Nat.le_of_lt (L.get i).isLt)) bev.fe.np))
        (supportOrdEmb P b syn bev s c gi Lgi.length) := by
  intro ev L i gi Lgi
  funext u; apply Fin.ext
  by_cases hu : u.val < bev.fe.np
  · simp [Ren.comp, supportIncOrdRen, supportOrdEmb, hu]
    rfl
  · have huLt : u.val < bev.fe.np + (supportOrdBefore P b syn bev s c gi Lgi.length).length := u.isLt
    let k' : Fin (supportOrdBefore P b syn bev s c gi Lgi.length).length := ⟨u.val - bev.fe.np, by omega⟩
    let i' := (supportOrdBefore P b syn bev s c gi Lgi.length)[k']
    let g'' := supportField bev.fe gi (Lgi.get i')
    let uInc := bev.inc s c hq g' i ⟨bev.fe.np + i'.val, Nat.add_lt_add_left i'.isLt bev.fe.np⟩
    have ⟨huGe, huIncLt, hEqFin⟩ := supportInc_ordSlot P b syn bev s c hq g' m hm i'
    have huIncEq : uInc.val = (bev.inc s c hq g' ⟨m, hm⟩ ⟨bev.fe.np + i'.val, Nat.add_lt_add_left i'.isLt bev.fe.np⟩).val := rfl
    have hLLen : L.length = (supportFinsT (syn.pubFields s c) g'.val).length := rfl
    let iBig : Fin L.length := ⟨uInc.val - bev.fe.np, by omega⟩
    have hord'' : ev.isRec g'' = false :=
      supportOrdBefore_get_isOrd P b syn bev s c gi Lgi.length (Nat.le_refl _) k'
    have hordBig : ev.isRec (supportField bev.fe g' (L.get iBig)) = false := by
      rw [show supportField bev.fe g' (L.get iBig) = g'' from hEqFin]; exact hord''
    have hgetBig := supportOrdBefore_get_ordPos P b syn bev s c g' m (Nat.le_of_lt hm) iBig (by dsimp [iBig]; omega) hordBig
    have hρVal : (supportIncOrdRen P b syn bev s c hq g' m hm u).val =
        bev.fe.np + (supportOrdBefore P b syn bev s c g' iBig.val).length := by
      simp only [supportIncOrdRen, hu, ↓reduceDIte]; rfl
    simp only [Ren.comp, supportOrdEmb, hρVal, hu,
      show ¬ (bev.fe.np + (supportOrdBefore P b syn bev s c g' iBig.val).length < bev.fe.np) by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left]
    change bev.fe.np + (ev.ordBefore (L.get ((supportOrdBefore P b syn bev s c g' m)[(supportOrdBefore P b syn bev s c g' iBig.val).length]'_)).val).length =
      bev.fe.np + (ev.ordBefore (Lgi.get i').val).length
    rw [show (supportOrdBefore P b syn bev s c g' m)[(supportOrdBefore P b syn bev s c g' iBig.val).length]'(by
        have hs := supportOrdBefore_succ P b syn bev s c g' iBig
        dsimp only at hs; rw [hordBig] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs
        have hle := supportOrdBefore_mono_len P b syn bev s c g' (show iBig.val + 1 ≤ m by dsimp [iBig]; omega)
        omega) = iBig from hgetBig]
    have hValEq : (L.get iBig).val = (Lgi.get i').val := congrArg Fin.val hEqFin
    rw [hValEq]

private theorem supportCollapse_inc_eq_rename (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) g'.val).length)
    (Ogi : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) (supportField bev.fe g' ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩)).val).length)) :
    let L := supportFinsT (syn.pubFields s c) g'.val
    let i : Fin L.length := ⟨m, hm⟩
    let gi := supportField bev.fe g' (L.get i)
    let Lgi := supportFinsT (syn.pubFields s c) gi.val
    (axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (Ogi.subst (Ren.toSubst (bev.inc s c hq g' i)))).subst
      (supportCollapseSubst P b syn bev s c hq g' m (Nat.le_of_lt hm)) =
    ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) Ogi).subst
      (supportCollapseSubst P b syn bev s c hq gi Lgi.length (Nat.le_refl _))).rename
        (supportIncOrdRen P b syn bev s c hq g' m hm) := by
  intro L i gi Lgi
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  rw [← axMap_subst, Expr.subst_subst, Expr.subst_rename]
  congr 1; funext u
  dsimp only [Subst.comp, Subst.rename, Ren.toSubst]
  rw [show axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (.var _) = .var _ from rfl, Expr.subst_var]
  apply expr_rename_inj (supportOrdEmb_inj P b syn bev s c g' m (Nat.le_of_lt hm))
  rw [Expr.rename_rename, supportIncOrdRen_comp P b syn bev s c hq g' m hm]
  have hSplit : ((supportCollapseSubst P b syn bev s c hq gi Lgi.length (Nat.le_refl _) u).rename
      (Ren.comp (Fin.castLE (Nat.add_le_add_left (ordBefore_mono_len ev (Nat.le_of_lt (L.get i).isLt)) bev.fe.np))
        (supportOrdEmb P b syn bev s c gi Lgi.length))) =
      ((supportCollapseSubst P b syn bev s c hq gi Lgi.length (Nat.le_refl _) u).rename
        (supportOrdEmb P b syn bev s c gi Lgi.length)).rename
          (Fin.castLE (Nat.add_le_add_left (ordBefore_mono_len ev (Nat.le_of_lt (L.get i).isLt)) bev.fe.np)) :=
    (Expr.rename_rename _ _ _).symm
  rw [hSplit,
    supportCollapse_rename_eq_collapse P b syn bev s c hq g' m (Nat.le_of_lt hm),
    supportCollapse_rename_eq_collapse P b syn bev s c hq gi Lgi.length (Nat.le_refl _)]
  have hThinEq : supportThin (np := bev.fe.np) L m (Nat.le_of_lt hm) (bev.inc s c hq g' i u) =
      (supportThin (np := bev.fe.np) Lgi Lgi.length (Nat.le_refl _) u).castLE
        (Nat.add_le_add_left (Nat.le_of_lt (L.get i).isLt) bev.fe.np) := by
    apply Fin.ext; exact bev.inc_eq s c hq g' i u
  rw [hThinEq]
  exact (collapseSubst_prefix P ev (Nat.le_of_lt (L.get i).isLt) g'.isLt.le _).symm

private theorem supportIncOrdRen_param (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) g'.val).length)
    (v : Var (bev.fe.np + (supportOrdBefore P b syn bev s c
      (supportField bev.fe g' ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩))
      (supportFinsT (syn.pubFields s c) (supportField bev.fe g' ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩)).val).length).length))
    (hv : v.val < bev.fe.np) :
    (supportIncOrdRen P b syn bev s c hq g' m hm v).val = v.val := by
  dsimp only [supportIncOrdRen]; rw [dite_eq_left_of_eq_true (eq_true hv)]

private theorem supportOrdEmb_param (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (m : Nat) (v : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g' m).length))
    (hv : v.val < bev.fe.np) :
    (supportOrdEmb P b syn bev s c g' m v).val = v.val := by
  dsimp only [supportOrdEmb]; rw [dite_eq_left_of_eq_true (eq_true hv)]

private def supportOrdIdxOf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (k : Fin (supportOrdBefore P b syn bev s c g' (supportFinsT (syn.pubFields s c) g'.val).length).length) :
    Fin ((blockSig P b syn bev).ctors s c).nfields :=
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let L := supportFinsT (syn.pubFields s c) g'.val
  let i := (supportOrdBefore P b syn bev s c g' L.length)[k]
  let gi := supportField bev.fe g' (L.get i)
  ⟨(ev.ordBefore gi.val).length, ev.ordBefore_lt_ordFields gi (supportOrdBefore_get_isOrd P b syn bev s c g' L.length (Nat.le_refl _) k)⟩

private def supportSigmaSO (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ζ₂ : Sigs} (E₂ : Env ζ₂) (pre₂ : punitEnv.as ⟶ E₂.as)
    (r : HeadRen (P.ζ.snoc (.inductive (blockSig P b syn bev))) ζ₂)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    {ℓ : Nat} (ls : Fin (blockSig P b syn bev).nlevels → Level ℓ)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf) :
    Subst ζ₂ ℓ (bev.fe.np + (supportOrdBefore P b syn bev s c g' (supportFinsT (syn.pubFields s c) g'.val).length).length) (bev.fe.np + 1) :=
  let η₂ := r.apply .here
  let ηU₂ := Head.here.map pre₂.sigs
  fun v =>
    if hv : v.val < bev.fe.np then .var ⟨v.val, by omega⟩
    else
      let k : Fin (supportOrdBefore P b syn bev s c g' (supportFinsT (syn.pubFields s c) g'.val).length).length :=
        ⟨v.val - bev.fe.np, by have := v.isLt; omega⟩
      let fk := supportOrdIdxOf P b syn bev s c g' k
      canonicalProjTerm E₂ η₂ ηU₂ s c hi ls (((E₂.get η₂).block.ctors s c).ordinary fk).level{ls}
        (fun p => (Subst.id p).wk) (.inl fk) (.var (Fin.last bev.fe.np))

private theorem supportSigmaSO_param (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ζ₂ : Sigs} (E₂ : Env ζ₂) (pre₂ : punitEnv.as ⟶ E₂.as)
    (r : HeadRen (P.ζ.snoc (.inductive (blockSig P b syn bev))) ζ₂)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    {ℓ : Nat} (ls : Fin (blockSig P b syn bev).nlevels → Level ℓ)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (v : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g' (supportFinsT (syn.pubFields s c) g'.val).length).length))
    (hv : v.val < bev.fe.np) :
    supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' v = .var ⟨v.val, by omega⟩ := by
  dsimp only [supportSigmaSO]; rw [dite_eq_left_of_eq_true (eq_true hv)]

private theorem support_sigmaSO_wf_motiveEq_field (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    {ζ₂ : Sigs} {E₂ : Env ζ₂} (pre₂ : punitEnv.as ⟶ E₂.as)
    (r : HeadRen (P.ζ.snoc (.inductive (blockSig P b syn bev))) ζ₂)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    {ℓ : Nat} (ls : Fin (blockSig P b syn bev).nlevels → Level ℓ)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) g'.val).length)
    (Ogi : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) (supportField bev.fe g'
        ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩)).val).length))
    (fk : Fin ((blockSig P b syn bev).ctors s c).nfields)
    (hlenGi : bev.fe.np + ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordBefore
      (supportField bev.fe g' ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩)).val).length =
      bev.fe.np + fk.val)
    (v : Var (bev.fe.np + (supportOrdBefore P b syn bev s c
      (supportField bev.fe g' ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩))
      (supportFinsT (syn.pubFields s c) (supportField bev.fe g'
        ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩)).val).length).length))
    (hv : ¬ v.val < bev.fe.np)
    (hvMen' : (((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) Ogi).subst
      (supportCollapseSubst P b syn bev s c hq
        (supportField bev.fe g' ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩))
        (supportFinsT (syn.pubFields s c) (supportField bev.fe g'
          ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩)).val).length
        (Nat.le_refl _))).map (.step .refl)).mapHead r)).mentions v = true) :
    let L := supportFinsT (syn.pubFields s c) g'.val
    let gi := supportField bev.fe g' (L.get ⟨m, hm⟩)
    let Lgi := supportFinsT (syn.pubFields s c) gi.val
    let η₂ := r.apply .here
    let ηU₂ := Head.here.map pre₂.sigs
    supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g'
      ⟨(supportIncOrdRen P b syn bev s c hq g' m hm v).val,
        Nat.lt_of_lt_of_le (supportIncOrdRen P b syn bev s c hq g' m hm v).isLt
          (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' (Nat.le_of_lt hm)) bev.fe.np)⟩ =
    Fin.append (fun p => (Subst.id p).wk)
      (fun j : Fin fk.val =>
        if (Expr.rename (Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length))
            ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) Ogi).subst
              (supportCollapseSubst P b syn bev s c hq gi Lgi.length (Nat.le_refl _))).map (.step .refl)).mapHead r)).mentions
            ⟨bev.fe.np + j.val, by omega⟩ = true then
          let jf : Fin ((blockSig P b syn bev).ctors s c).nfields := ⟨j.val, Nat.lt_trans j.isLt fk.isLt⟩
          let mbj := canonicalOrdProjMotive E₂ η₂ ηU₂ s c hi ls (fun p => (Subst.id p).wk) jf
          derivedProjTerm E₂ η₂ ηU₂ s c hi ls (((E₂.get η₂).block.ctors s c).ordinary jf).level{ls}
            (fun p => (Subst.id p).wk) mbj (.inl jf) (.var (Fin.last bev.fe.np))
        else .var (Fin.last bev.fe.np))
      (Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length) v) := by
  intro L gi Lgi η₂ ηU₂
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let i : Fin L.length := ⟨m, hm⟩
  have hvLt : v.val < bev.fe.np + (supportOrdBefore P b syn bev s c gi Lgi.length).length := v.isLt
  have hk'Lt : v.val - bev.fe.np < (supportOrdBefore P b syn bev s c gi Lgi.length).length := by omega
  let k' : Fin (supportOrdBefore P b syn bev s c gi Lgi.length).length := ⟨v.val - bev.fe.np, hk'Lt⟩
  let i' := (supportOrdBefore P b syn bev s c gi Lgi.length)[v.val - bev.fe.np]'hk'Lt
  let g'' := supportField bev.fe gi (Lgi.get i')
  let uInc := bev.inc s c hq g' i ⟨bev.fe.np + i'.val, Nat.add_lt_add_left i'.isLt bev.fe.np⟩
  have ⟨huGe, huIncLt, hEqFin⟩ := supportInc_ordSlot P b syn bev s c hq g' m hm i'
  have huIncEq : uInc.val = (bev.inc s c hq g' ⟨m, hm⟩ ⟨bev.fe.np + i'.val, Nat.add_lt_add_left i'.isLt bev.fe.np⟩).val := rfl
  have hLLen : L.length = (supportFinsT (syn.pubFields s c) g'.val).length := rfl
  let iBig : Fin L.length := ⟨uInc.val - bev.fe.np, by omega⟩
  have hord'' : ev.isRec g'' = false :=
    supportOrdBefore_get_isOrd P b syn bev s c gi Lgi.length (Nat.le_refl _) k'
  have hordBig : ev.isRec (supportField bev.fe g' (L.get iBig)) = false := by rw [hEqFin]; exact hord''
  have hEmbV : (Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length) v).val =
      bev.fe.np + (ev.ordBefore g''.val).length := by
    simp only [Ren.comp, Fin.val_cast, supportOrdEmb, hv, ↓reduceDIte]; rfl
  have hEmbSplit : Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length) v =
      Fin.natAdd bev.fe.np ⟨(ev.ordBefore g''.val).length, by
        have hlt := (Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length) v).isLt; omega⟩ :=
    Fin.ext hEmbV
  have hEmbMk : Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length) v =
      ⟨bev.fe.np + (ev.ordBefore g''.val).length, by
        have hlt := (Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length) v).isLt; omega⟩ :=
    Fin.ext hEmbV
  have hMenOrd : (Expr.rename (Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length))
      ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) Ogi).subst
        (supportCollapseSubst P b syn bev s c hq gi Lgi.length (Nat.le_refl _))).map (.step .refl)).mapHead r)).mentions
      ⟨bev.fe.np + (ev.ordBefore g''.val).length, by
        have hlt := (Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length) v).isLt; omega⟩ = true := by
    rw [← hEmbMk]
    exact expr_mentions_rename_of_mentions hvMen'
  rw [hEmbSplit, Fin.append_right]
  have hρVal : (supportIncOrdRen P b syn bev s c hq g' m hm v).val =
      bev.fe.np + (supportOrdBefore P b syn bev s c g' iBig.val).length := by
    dsimp only [supportIncOrdRen]; rw [dite_eq_right_of_eq_false (eq_false hv)]; rfl
  dsimp only [supportSigmaSO]
  rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ (supportIncOrdRen P b syn bev s c hq g' m hm v).val < bev.fe.np)),
    ite_eq_left hMenOrd]
  have hgetBig := supportOrdBefore_get_ordPos P b syn bev s c g' L.length (Nat.le_refl _) iBig iBig.isLt hordBig
  have hiBigSucc : (supportOrdBefore P b syn bev s c g' (iBig.val + 1)).length =
      (supportOrdBefore P b syn bev s c g' iBig.val).length + 1 := by
    have hs := supportOrdBefore_succ P b syn bev s c g' iBig
    dsimp only at hs; rw [hordBig] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; exact hs
  have hltPos : (supportOrdBefore P b syn bev s c g' iBig.val).length <
      (supportOrdBefore P b syn bev s c g' (supportFinsT (syn.pubFields s c) g'.val).length).length := by
    have hle := supportOrdBefore_mono_len P b syn bev s c g' (show iBig.val + 1 ≤ (supportFinsT (syn.pubFields s c) g'.val).length by have := iBig.isLt; omega)
    omega
  have hOrdIdxEq : supportOrdIdxOf P b syn bev s c g' ⟨(supportOrdBefore P b syn bev s c g' iBig.val).length, hltPos⟩ =
      ⟨(ev.ordBefore g''.val).length, ev.ordBefore_lt_ordFields g'' hord''⟩ := by
    apply Fin.ext; dsimp only [supportOrdIdxOf]
    have hgetBig' : (supportOrdBefore P b syn bev s c g' L.length)[(supportOrdBefore P b syn bev s c g' iBig.val).length]'hltPos = iBig := hgetBig
    change (ev.ordBefore (supportField bev.fe g' (L.get ((supportOrdBefore P b syn bev s c g' L.length)[(supportOrdBefore P b syn bev s c g' iBig.val).length]'hltPos))).val).length = _
    rw [hgetBig']
    exact congrArg (fun x : Fin ev.nf => (ev.ordBefore x.val).length) hEqFin
  have hSubCancel : (⟨(supportIncOrdRen P b syn bev s c hq g' m hm v).val - bev.fe.np, by
      have := (supportIncOrdRen P b syn bev s c hq g' m hm v).isLt
      have hle := supportOrdBefore_mono_len P b syn bev s c g' (show m ≤ (supportFinsT (syn.pubFields s c) g'.val).length from Nat.le_of_lt hm)
      omega⟩ : Fin (supportOrdBefore P b syn bev s c g' (supportFinsT (syn.pubFields s c) g'.val).length).length) =
      ⟨(supportOrdBefore P b syn bev s c g' iBig.val).length, hltPos⟩ :=
    Fin.ext (by change (supportIncOrdRen P b syn bev s c hq g' m hm v).val - bev.fe.np = _; rw [hρVal]; exact Nat.add_sub_cancel_left _ _)
  rw [hSubCancel, hOrdIdxEq]; rfl

private theorem support_sigmaSO_wf_motiveEq (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn)
    {ζ₂ : Sigs} {E₂ : Env ζ₂} (pre₂ : punitEnv.as ⟶ E₂.as)
    (r : HeadRen (P.ζ.snoc (.inductive (blockSig P b syn bev))) ζ₂)
    (hM : Layered.Check.EnvMap (P.E.snoc (.inductive (blockOf P b syn bev))) E₂ r)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    {ℓ : Nat} (ls : Fin (blockSig P b syn bev).nlevels → Level ℓ)
    (g' : Fin (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).nf)
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) g'.val).length)
    (Ogi : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length
      (bev.fe.np + (supportFinsT (syn.pubFields s c) (supportField bev.fe g'
        ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩)).val).length))
    {hconvGi}
    (hExGi : (bev.supported s c hq (supportField bev.fe g'
      ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩))).exit =
      .ordinary Ogi hconvGi)
    (fk : Fin ((blockSig P b syn bev).ctors s c).nfields)
    (hspGi1 : splitFields ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta
      ((supportField bev.fe g' ((supportFinsT (syn.pubFields s c) g'.val).get ⟨m, hm⟩)).cast
        (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields.symm)) = .inl fk) :
    let η₂ := r.apply .here
    let ηU₂ := Head.here.map pre₂.sigs
    ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (Ogi.subst (Ren.toSubst (bev.inc s c hq g' ⟨m, hm⟩)))).subst
      (supportCollapseSubst P b syn bev s c hq g' m (Nat.le_of_lt hm))).map (.step .refl)).mapHead r){ls}.subst
      (fun v : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g' m).length) =>
        supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⟨v.val,
          Nat.lt_of_lt_of_le v.isLt
            (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' (Nat.le_of_lt hm)) bev.fe.np)⟩) =
    canonicalProjMotive E₂ η₂ ηU₂ s c hi ls Subst.id (.inl fk) := by
  intro η₂ ηU₂
  let L := supportFinsT (syn.pubFields s c) g'.val
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  have hblk₂ : (E₂.get η₂).block = inductiveMapHead r (E₁.get .here).block := hM.get_block .here
  let i : Fin L.length := ⟨m, hm⟩
  let gi := supportField bev.fe g' (L.get i)
  let Lgi := supportFinsT (syn.pubFields s c) gi.val
  have hBaseGi := support_fieldBase_eq P b syn bev s c hq gi
  dsimp only at hBaseGi
  rw [hspGi1] at hBaseGi
  obtain ⟨hlenGi, hOrdTypeGi⟩ := hBaseGi
  have hPosGi : supportPosExpr P b syn bev s c hq gi =
      ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) Ogi).subst
        (supportCollapseSubst P b syn bev s c hq gi Lgi.length (Nat.le_refl _))).map (.step .refl) := by
    unfold supportPosExpr; dsimp only; rw [hExGi]
  rw [hPosGi] at hOrdTypeGi
  have hOrdType2 : (((E₂.get η₂).block.ctors s c).ordinary fk).type =
      (((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) Ogi).subst
        (supportCollapseSubst P b syn bev s c hq gi Lgi.length (Nat.le_refl _))).map (.step .refl)).mapHead r).rename
        (Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length))) := by
    rw [hblk₂]; dsimp only [inductiveMapHead, ctorMapHead, fieldMapHead]
    rw [hOrdTypeGi, Expr.mapHead_rename, Expr.mapHead_rename, Expr.rename_rename]
  have hIncCollapse := supportCollapse_inc_eq_rename P b syn bev s c hq g' m hm Ogi
  dsimp only at hIncCollapse
  rw [hIncCollapse, Expr.map_rename, Expr.mapHead_rename, Expr.instL_rename, Expr.rename_subst]
  unfold canonicalProjMotive canonicalOrdProjMotive
  dsimp only
  rw [hOrdType2, Expr.instL_rename, Expr.rename_subst]
  apply Expr.subst_eq_of_agrees_on_mentions
  intro v hvMen
  have hvMen' : (((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) Ogi).subst
      (supportCollapseSubst P b syn bev s c hq gi Lgi.length (Nat.le_refl _))).map (.step .refl)).mapHead r)).mentions v = true := by
    rwa [Expr.mentions_instL] at hvMen
  simp only [Subst.precomp]
  by_cases hv : v.val < bev.fe.np
  · have h1 := supportIncOrdRen_param P b syn bev s c hq g' m hm v hv
    have h2 : (Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length) v).val = v.val :=
      supportOrdEmb_param P b syn bev s c gi Lgi.length v hv
    rw [supportSigmaSO_param P b syn bev E₂ pre₂ r s c hi ls g' _ (by rw [h1]; exact hv)]
    have hv2 : Ren.comp (Fin.cast hlenGi) (supportOrdEmb P b syn bev s c gi Lgi.length) v =
        Fin.castAdd fk.val ⟨v.val, hv⟩ := Fin.ext h2
    rw [hv2, Fin.append_left]
    simp only [Subst.id, Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom, hv, ↓reduceDIte]
    exact congrArg Expr.var (Fin.ext h1)
  · exact support_sigmaSO_wf_motiveEq_field P b syn bev pre₂ r s c hi ls g' hq m hm Ogi fk hlenGi v hv hvMen'

private theorem support_sigmaSO_wf_ord_step (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ζ₂ : Sigs} {E₂ : Env ζ₂} (hE₂ : EnvWF E₂) (pre₂ : punitEnv.as ⟶ E₂.as)
    (r : HeadRen (P.ζ.snoc (.inductive (blockSig P b syn bev))) ζ₂)
    (hM : Layered.Check.EnvMap (P.E.snoc (.inductive (blockOf P b syn bev))) E₂ r)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    {ℓ : Nat} (ls : Fin (blockSig P b syn bev).nlevels → Level ℓ)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (earlier : ∀ (j' : Nat) (hjg : j' < g.val) (f : Fin ((blockSig P b syn bev).ctors s c).nfields),
      splitFields (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).ctorPerm (.inl s) c |>.toMeta ⟨j', by omega⟩) = .inl f →
      SrcFieldMentioned (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).srcFields (.inl s) c) j' →
      GenericProjOK E₂ (r.apply .here) (Head.here.map pre₂.sigs) s c hi ls
        ((((E₂.get (r.apply .here)).block.ctors s c).ordinary f).level{ls}) (.inl f))
    (m : Nat) (hm : m < (supportFinsT (syn.pubFields s c) (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length)
    (hordI : (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).isRec
      (supportField bev.fe (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)
        ((supportFinsT (syn.pubFields s c) (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).get ⟨m, hm⟩)) = false)
    (hprev :
      let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
      let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
      let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
      let η₂ := r.apply .here
      let ΓM := (E₂.get η₂).block.params{ls}.snoc (.ind η₂ s ls Subst.id hi.elim)
      E₂[ΓM] ⊢ (fun v : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g' m).length) =>
        supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⟨v.val,
          Nat.lt_of_lt_of_le v.isLt
            (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' (Nat.le_of_lt hm)) bev.fe.np)⟩) ⊣
        (((supportOrdCtx P b syn bev s c hq g' m (Nat.le_of_lt hm)).map stepSig).mapHead r){ls}) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let η₂ := r.apply .here
    let ΓM := (E₂.get η₂).block.params{ls}.snoc (.ind η₂ s ls Subst.id hi.elim)
    E₂[ΓM] ⊢ (fun v : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g' (m + 1)).length) =>
      supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⟨v.val,
        Nat.lt_of_lt_of_le v.isLt
          (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' hm) bev.fe.np)⟩) ⊣
      (((supportOrdCtx P b syn bev s c hq g' (m + 1) hm).map stepSig).mapHead r){ls} := by
  intro ev g' stepSig η₂ ΓM
  let L := supportFinsT (syn.pubFields s c) g'.val
  let ηU₂ := Head.here.map pre₂.sigs
  let i : Fin L.length := ⟨m, hm⟩
  let gi := supportField bev.fe g' (L.get i)
  have hlenSucc : (supportOrdBefore P b syn bev s c g' (m + 1)).length =
      (supportOrdBefore P b syn bev s c g' m).length + 1 := by
    have := supportOrdBefore_succ P b syn bev s c g' i
    dsimp only at this; rw [hordI] at this; exact this
  cases hExGi : (bev.supported s c hq gi).exit with
  | recursive _ _ _ _ _ _ =>
    have h := support_isRec_iff_exit_rec P b syn bev s c hq gi
    rw [hExGi] at h; dsimp only at h; rw [hordI] at h; cases h
  | ordinary Ogi hconvGi =>
    have hctxSucc : supportOrdCtx P b syn bev s c hq g' (m + 1) hm =
        ((supportOrdCtx P b syn bev s c hq g' m (Nat.le_of_lt hm)).snoc
          ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (Ogi.subst (Ren.toSubst (bev.inc s c hq g' i)))).subst
            (supportCollapseSubst P b syn bev s c hq g' m (Nat.le_of_lt hm)))).castEnd (by omega) :=
      supportOrdCtx_succ_ord P b syn bev s c hq g' m hm hordI hExGi
    have hkLt : (supportOrdBefore P b syn bev s c g' m).length < (supportOrdBefore P b syn bev s c g' L.length).length := by
      have hle := supportOrdBefore_mono_len P b syn bev s c g' (show m + 1 ≤ L.length from hm); omega
    let k : Fin (supportOrdBefore P b syn bev s c g' L.length).length :=
      ⟨(supportOrdBefore P b syn bev s c g' m).length, hkLt⟩
    have hkGet : (supportOrdBefore P b syn bev s c g' L.length)[(supportOrdBefore P b syn bev s c g' m).length]'hkLt = i :=
      supportOrdBefore_get_ordPos P b syn bev s c g' L.length (Nat.le_refl _) i hm hordI
    let fk := supportOrdIdxOf P b syn bev s c g' k
    have hfkVal : fk.val = (ev.ordBefore gi.val).length := by
      change (ev.ordBefore (supportField bev.fe g' (L.get ((supportOrdBefore P b syn bev s c g' L.length)[(supportOrdBefore P b syn bev s c g' m).length]'hkLt))).val).length = _
      rw [hkGet]
    have hArity : (blockSig P b syn bev).allCtorArity (.inl s) c = ev.nf := ev.ordFields_add_recFields
    have hgiLt : gi.val < g.val := (L.get i).isLt
    have hgiAr : gi.val < (blockSig P b syn bev).allCtorArity (.inl s) c := by
      have := g.isLt; omega
    have hspGi : splitFields (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).ctorPerm (.inl s) c |>.toMeta ⟨gi.val, hgiAr⟩) = .inl fk := by
      have hperm : ((blockDecor P b syn bev).mapHead (E₂ := E₂) r).ctorPerm (.inl s) c =
          (blockDecor P b syn bev).ctorPerm (.inl s) c := rfl
      rw [hperm]
      have htm := blockDecor_ctorPerm_toMeta_ord P b syn bev s c gi hordI
      dsimp only at htm
      have hlt : ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta ⟨gi.val, hgiAr⟩).val < (blockSig P b syn bev).allCtorNfields (.inl s) c := by
        change ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta (gi.cast ev.ordFields_add_recFields.symm)).val < ev.ordFields.length
        rw [htm]; exact ev.ordBefore_lt_ordFields gi hordI
      simp only [splitFields, hlt, ↓reduceDIte, Sum.inl.injEq]
      apply Fin.ext; rw [hfkVal]; exact htm
    have hmenGi : SrcFieldMentioned (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).srcFields (.inl s) c) gi.val := by
      have ⟨_, hUses⟩ := blockOf_supportConvT_mentions_raw P b syn bev hlay s c g i
      have hMen1 : SrcFieldMentioned ((blockDecor P b syn bev).srcFields (.inl s) c) gi.val :=
        (blockOf_rawUses_iff_srcFieldMentioned P b syn bev hlay s c hq gi.val hgiAr).mp hUses
      exact (srcFieldMentioned_mapHead_iff r _ _).mpr hMen1
    have hGenOk : GenericProjOK E₂ η₂ ηU₂ s c hi ls ((((E₂.get η₂).block.ctors s c).ordinary fk).level{ls}) (.inl fk) :=
      earlier gi.val (L.get i).isLt fk hspGi hmenGi
    have hTyK : E₂[ΓM] ⊢
        canonicalProjTerm E₂ η₂ ηU₂ s c hi ls ((((E₂.get η₂).block.ctors s c).ordinary fk).level{ls})
          (fun p => (Subst.id p).wk) (.inl fk) (.var (Fin.last bev.fe.np)) :
        canonicalProjMotive E₂ η₂ ηU₂ s c hi ls Subst.id (.inl fk) :=
      hGenOk.generic_hasType hE₂
    have hMotiveEq := support_sigmaSO_wf_motiveEq P b syn bev pre₂ r hM s c hi ls g' hq m hm Ogi hExGi fk hspGi
    have hSnoc : E₂[ΓM] ⊢
        Subst.extend (fun v : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g' m).length) =>
            supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⟨v.val,
              Nat.lt_of_lt_of_le v.isLt
                (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' (Nat.le_of_lt hm)) bev.fe.np)⟩)
          (canonicalProjTerm E₂ η₂ ηU₂ s c hi ls ((((E₂.get η₂).block.ctors s c).ordinary fk).level{ls})
            (fun p => (Subst.id p).wk) (.inl fk) (.var (Fin.last bev.fe.np))) ⊣
        (((supportOrdCtx P b syn bev s c hq g' m (Nat.le_of_lt hm)).map stepSig).mapHead r){ls}.snoc
          (((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (Ogi.subst (Ren.toSubst (bev.inc s c hq g' i)))).subst
            (supportCollapseSubst P b syn bev s c hq g' m (Nat.le_of_lt hm))).map stepSig).mapHead r){ls}) :=
      SubstEqR.extend (by rw [hMotiveEq]; exact hTyK) hprev
    have htr : ∀ {n1 n2 : Nat} (hn : n1 = n2)
        (hb2 : n2 ≤ bev.fe.np + (supportOrdBefore P b syn bev s c g' L.length).length)
        (G1 : Ctx P.ζ syn.universes.length 0 n1)
        (G2 : Ctx P.ζ syn.universes.length 0 n2) (hG : G2 = G1.castEnd hn)
        (σ1 : Subst ζ₂ ℓ n1 (bev.fe.np + 1))
        (h1 : E₂[ΓM] ⊢ σ1 ⊣ ((G1.map stepSig).mapHead r){ls})
        (hEq : ∀ v : Var n2, supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⟨v.val, Nat.lt_of_lt_of_le v.isLt hb2⟩ = σ1 ⟨v.val, hn ▸ v.isLt⟩),
        E₂[ΓM] ⊢ (fun v : Var n2 => supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⟨v.val, Nat.lt_of_lt_of_le v.isLt hb2⟩) ⊣ ((G2.map stepSig).mapHead r){ls} := by
      intro n1 n2 hn hb2 G1 G2 hG σ1 h1 hEq; subst hn; cases hG
      have hfun : (fun v : Var n1 => supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⟨v.val, Nat.lt_of_lt_of_le v.isLt hb2⟩) = σ1 := funext hEq
      rwa [hfun]
    refine htr (by omega)
      (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' (show m + 1 ≤ L.length from hm)) bev.fe.np)
      _ _ hctxSucc _ hSnoc ?_
    intro v
    cases hvLast : (⟨v.val, by omega⟩ : Var ((bev.fe.np + (supportOrdBefore P b syn bev s c g' m).length) + 1)) using Fin.lastCases with
    | last =>
      rw [Subst.extend_last]
      have hvVal : v.val = bev.fe.np + (supportOrdBefore P b syn bev s c g' m).length := by
        have := congrArg Fin.val hvLast; simpa using this
      dsimp only [supportSigmaSO]
      rw [dite_eq_right_of_eq_false (eq_false (by omega : ¬ v.val < bev.fe.np))]
      have hSubCancel : (⟨v.val - bev.fe.np, by
          have hle := supportOrdBefore_mono_len P b syn bev s c g' (show m + 1 ≤ L.length from hm); omega⟩ : Fin (supportOrdBefore P b syn bev s c g' L.length).length) = k :=
        Fin.ext (by dsimp only [k]; omega)
      rw [hSubCancel]
    | cast u =>
      rw [Subst.extend_castSucc]
      have hvVal : v.val = u.val := by
        have := congrArg Fin.val hvLast; simpa using this
      congr 1; ext; exact hvVal

/-- Given `earlier` generic projections for all earlier mentioned ordinary fields of `(s, c)`, the
substitution `σSO` sending each parameter to itself and each support ordinary slot to its
`canonicalProjTerm` is well-formed into `ΓSO₂ = ((supportOrdCtx ...).map stepSig).mapHead r {ls}`. -/
private theorem support_sigmaSO_wf (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ζ₂ : Sigs} {E₂ : Env ζ₂} (hE₂ : EnvWF E₂) (pre₂ : punitEnv.as ⟶ E₂.as)
    (r : HeadRen (P.ζ.snoc (.inductive (blockSig P b syn bev))) ζ₂)
    (hM : Layered.Check.EnvMap (P.E.snoc (.inductive (blockOf P b syn bev))) E₂ r)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    {ℓ : Nat} (ls : Fin (blockSig P b syn bev).nlevels → Level ℓ)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (hΓM_wf : E₂[(E₂.get (r.apply .here)).block.params{ls}.snoc (.ind (r.apply .here) s ls Subst.id hi.elim)] ⊢ ok)
    (earlier : ∀ (j' : Nat) (hjg : j' < g.val) (f : Fin ((blockSig P b syn bev).ctors s c).nfields),
      splitFields (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).ctorPerm (.inl s) c |>.toMeta ⟨j', by omega⟩) = .inl f →
      SrcFieldMentioned (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).srcFields (.inl s) c) j' →
      GenericProjOK E₂ (r.apply .here) (Head.here.map pre₂.sigs) s c hi ls
        ((((E₂.get (r.apply .here)).block.ctors s c).ordinary f).level{ls}) (.inl f)) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
    let L := supportFinsT (syn.pubFields s c) g'.val
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let η₂ := r.apply .here
    let ΓM := (E₂.get η₂).block.params{ls}.snoc (.ind η₂ s ls Subst.id hi.elim)
    E₂[ΓM] ⊢ supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⊣
      (((supportOrdCtx P b syn bev s c hq g' L.length (Nat.le_refl _)).map stepSig).mapHead r){ls} := by
  intro ev g' L stepSig η₂ ΓM
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  have hblk₂ : (E₂.get η₂).block = inductiveMapHead r (E₁.get .here).block := hM.get_block .here
  have hblk₁ : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
  have hInd : ∀ (m : Nat) (hm : m ≤ L.length),
      let Γm₂ := (((supportOrdCtx P b syn bev s c hq g' m hm).map stepSig).mapHead r){ls}
      E₂[ΓM] ⊢ (fun v : Var (bev.fe.np + (supportOrdBefore P b syn bev s c g' m).length) =>
        supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⟨v.val,
          Nat.lt_of_lt_of_le v.isLt
            (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' hm) bev.fe.np)⟩) ⊣ Γm₂ := by
    intro m
    induction m with
    | zero =>
      intro hm Γm₂ v
      have hvLt : v.val < bev.fe.np := by
        have := v.isLt; simp [supportOrdBefore] at this; omega
      have hσv : supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g'
          ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' hm) bev.fe.np)⟩ =
          .var ⟨v.val, by omega⟩ :=
        supportSigmaSO_param P b syn bev E₂ pre₂ r s c hi ls g' _ hvLt
      dsimp only; rw [hσv]
      have hΓ0 : Γm₂ = (E₂.get η₂).block.params{ls}.castEnd (by simp [supportOrdBefore]) := by
        have hstep : ∀ {a b' b'' : Nat} (hb : b' = b'') (G : Ctx P.ζ syn.universes.length a b'),
            (Ctx.mapHead r (Ctx.map stepSig (G.castEnd hb))){ls} = ((Ctx.mapHead r (Ctx.map stepSig G)){ls}).castEnd hb := by
          intro a b' b'' hb G; subst hb; rfl
        have hparams2 : Ctx.mapHead r (Ctx.map stepSig bev.fe.params) = (E₂.get η₂).block.params := by
          rw [hblk₂, hblk₁]; rfl
        simpa only [Γm₂, supportOrdCtx, hparams2] using hstep (by simp [supportOrdBefore]) bev.fe.params
      have hnp : (blockSig P b syn bev).nparams = bev.fe.np := rfl
      have hvar := hΓM_wf.var ⟨v.val, by omega⟩
      have hty : ΓM.get ⟨v.val, by omega⟩ =
          (Γm₂.get v).subst (fun w => supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g'
            ⟨w.val, Nat.lt_of_lt_of_le w.isLt (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' hm) bev.fe.np)⟩) := by
        have hvc : (⟨v.val, by omega⟩ : Var (bev.fe.np + 1)) = (⟨v.val, hvLt⟩ : Var bev.fe.np).castSucc := Fin.ext rfl
        rw [hvc, ctx_get_snoc_castSucc, Expr.wk, Expr.wkFrom]
        have h0 : (supportOrdBefore P b syn bev s c g' 0).length = 0 := by simp [supportOrdBefore]
        have hget : Γm₂.get v = (((E₂.get η₂).block.params{ls}).get ⟨v.val, hvLt⟩).rename
            (Fin.cast (by omega : bev.fe.np = bev.fe.np + (supportOrdBefore P b syn bev s c g' 0).length)) := by
          have hv0 : ∀ (n0 : Nat) (hn0 : n0 = 0) (v0 : Var (bev.fe.np + n0)),
              Ctx.get v0 (((E₂.get η₂).block.params{ls}).castEnd (by omega : bev.fe.np = bev.fe.np + n0)) =
                (((E₂.get η₂).block.params{ls}).get ⟨v0.val, by omega⟩).rename (Fin.cast (by omega)) := by
            intro n0 hn0 v0; subst hn0; rw [Tele.castEnd_rfl, show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
          rw [hΓ0]
          exact hv0 (supportOrdBefore P b syn bev s c g' 0).length h0 v
        rw [hget, Expr.rename_subst, ← Expr.subst_vars]
        congr 1; funext u
        dsimp only [Subst.precomp]
        rw [supportSigmaSO_param P b syn bev E₂ pre₂ r s c hi ls g' _ u.isLt]
        simp only [Ren.wkFrom, u.isLt, ↓reduceDIte]; rfl
      rwa [hty] at hvar
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.le_of_succ_le hm)
      let i : Fin L.length := ⟨m, hm⟩
      let gi := supportField bev.fe g' (L.get i)
      cases hordI : ev.isRec gi with
      | true =>
        have hlenEq : (supportOrdBefore P b syn bev s c g' (m + 1)).length =
            (supportOrdBefore P b syn bev s c g' m).length := by
          have := supportOrdBefore_succ P b syn bev s c g' i
          dsimp only at this; rw [hordI] at this; exact this
        have hctxEq : supportOrdCtx P b syn bev s c hq g' (m + 1) hm =
            (supportOrdCtx P b syn bev s c hq g' m (Nat.le_of_succ_le hm)).castEnd (by omega) :=
          supportOrdCtx_succ_rec P b syn bev s c hq g' m hm hordI
        have htr : ∀ {n1 n2 : Nat} (hn : n1 = n2)
            (hb1 : n1 ≤ bev.fe.np + (supportOrdBefore P b syn bev s c g' L.length).length)
            (hb2 : n2 ≤ bev.fe.np + (supportOrdBefore P b syn bev s c g' L.length).length)
            (G1 : Ctx P.ζ syn.universes.length 0 n1)
            (G2 : Ctx P.ζ syn.universes.length 0 n2) (hG : G2 = G1.castEnd hn)
            (h1 : E₂[ΓM] ⊢ (fun v : Var n1 => supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⟨v.val, Nat.lt_of_lt_of_le v.isLt hb1⟩) ⊣ ((G1.map stepSig).mapHead r){ls}),
            E₂[ΓM] ⊢ (fun v : Var n2 => supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g' ⟨v.val, Nat.lt_of_lt_of_le v.isLt hb2⟩) ⊣ ((G2.map stepSig).mapHead r){ls} := by
          intro n1 n2 hn hb1 hb2 G1 G2 hG h1; subst hn; subst hG; exact h1
        exact htr (by omega)
          (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' (Nat.le_of_succ_le hm)) bev.fe.np)
          (Nat.add_le_add_left (supportOrdBefore_mono_len P b syn bev s c g' hm) bev.fe.np)
          _ _ hctxEq hprev
      | false =>
        exact support_sigmaSO_wf_ord_step P b syn bev hlay hE₂ pre₂ r hM s c hi ls g hq earlier m hm hordI hprev
  exact hInd L.length (Nat.le_refl _)

private theorem blockOf_propProj_here_ord_eqM (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ζ₂ : Sigs} {E₂ : Env ζ₂} (pre₂ : punitEnv.as ⟶ E₂.as)
    (r : HeadRen (P.ζ.snoc (.inductive (blockSig P b syn bev))) ζ₂)
    (hM : Layered.Check.EnvMap (P.E.snoc (.inductive (blockOf P b syn bev))) E₂ r)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    {ℓ : Nat} (ls : Fin (blockSig P b syn bev).nlevels → Level ℓ)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (f : Fin ((blockSig P b syn bev).ctors s c).nfields)
    (hlen : bev.fe.np + ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordBefore
      (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length =
      bev.fe.np + f.val)
    (hOrdType1 : (((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.ctors s c |>.ordinary f).type =
      ((supportPosExpr P b syn bev s c hq (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)).rename
        (supportOrdEmb P b syn bev s c (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)
          (supportFinsT (syn.pubFields s c) (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length)).rename
        (Fin.cast hlen)) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
    let η₂ := r.apply .here
    let ηU₂ := Head.here.map pre₂.sigs
    (((supportPosExpr P b syn bev s c hq g').mapHead r){ls}).subst
        (supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g') =
      canonicalProjMotive E₂ η₂ ηU₂ s c hi ls Subst.id (.inl f) := by
  intro ev g' η₂ ηU₂
  let L := supportFinsT (syn.pubFields s c) g'.val
  have hblk₂ : (E₂.get η₂).block = inductiveMapHead r ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block := hM.get_block .here
  have hOrdType2 : (((E₂.get η₂).block.ctors s c).ordinary f).type =
      ((supportPosExpr P b syn bev s c hq g').mapHead r).rename
        (Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g' L.length)) := by
    rw [hblk₂]; dsimp only [inductiveMapHead, ctorMapHead, fieldMapHead]
    rw [hOrdType1, Expr.mapHead_rename, Expr.mapHead_rename, Expr.rename_rename]
  unfold canonicalProjMotive canonicalOrdProjMotive
  dsimp only
  rw [hOrdType2, Expr.instL_rename, Expr.rename_subst]
  apply Expr.subst_eq_of_agrees_on_mentions
  intro v hvMen
  have hvMen' : ((supportPosExpr P b syn bev s c hq g').mapHead r).mentions v = true := by
    rwa [Expr.mentions_instL] at hvMen
  simp only [Subst.precomp]
  by_cases hv : v.val < bev.fe.np
  · have h2 : (Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g' L.length) v).val = v.val :=
      supportOrdEmb_param P b syn bev s c g' L.length v hv
    have hv2 : Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g' L.length) v =
        Fin.castAdd f.val ⟨v.val, hv⟩ := Fin.ext h2
    rw [hv2, Fin.append_left]
    rw [supportSigmaSO_param P b syn bev E₂ pre₂ r s c hi ls g' v hv]
    simp only [Subst.id, Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom, hv, ↓reduceDIte]; rfl
  · have hvLt : v.val < bev.fe.np + (supportOrdBefore P b syn bev s c g' L.length).length := v.isLt
    let k : Fin (supportOrdBefore P b syn bev s c g' L.length).length := ⟨v.val - bev.fe.np, by omega⟩
    let fk := supportOrdIdxOf P b syn bev s c g' k
    have hEmbV : (Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g' L.length) v).val =
        bev.fe.np + fk.val := by
      simp only [Ren.comp, Fin.val_cast, supportOrdEmb, hv, ↓reduceDIte]; rfl
    have hEmbSplit : Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g' L.length) v =
        Fin.natAdd bev.fe.np ⟨fk.val, by
          have hlt := (Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g' L.length) v).isLt; omega⟩ :=
      Fin.ext hEmbV
    have hEmbMk : Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g' L.length) v =
        ⟨bev.fe.np + fk.val, by
          have hlt := (Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g' L.length) v).isLt; omega⟩ :=
      Fin.ext hEmbV
    have hMenOrd : (Expr.rename (Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g' L.length))
        ((supportPosExpr P b syn bev s c hq g').mapHead r)).mentions
        ⟨bev.fe.np + fk.val, by
          have hlt := (Ren.comp (Fin.cast hlen) (supportOrdEmb P b syn bev s c g' L.length) v).isLt; omega⟩ = true := by
      rw [← hEmbMk]; exact expr_mentions_rename_of_mentions hvMen'
    rw [hEmbSplit, Fin.append_right]
    dsimp only [supportSigmaSO]
    rw [dite_eq_right_of_eq_false (eq_false hv), ite_eq_left hMenOrd]; rfl

private theorem blockOf_propProj_here_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ζ₂ : Sigs} {E₂ : Env ζ₂} (hE₂ : EnvWF E₂) (pre₂ : punitEnv.as ⟶ E₂.as)
    (r : HeadRen (P.ζ.snoc (.inductive (blockSig P b syn bev))) ζ₂)
    (hM : Layered.Check.EnvMap (P.E.snoc (.inductive (blockOf P b syn bev))) E₂ r)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    {ℓ : Nat} (ls : Fin (blockSig P b syn bev).nlevels → Level ℓ)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (hΓM_wf : E₂[(E₂.get (r.apply .here)).block.params{ls}.snoc (.ind (r.apply .here) s ls Subst.id hi.elim)] ⊢ ok)
    (f : Fin ((blockSig P b syn bev).ctors s c).nfields)
    (hsp : splitFields (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).ctorPerm (.inl s) c |>.toMeta g) = .inl f)
    (earlier : ∀ (j' : Nat) (hjg : j' < g.val) (f' : Fin ((blockSig P b syn bev).ctors s c).nfields),
      splitFields (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).ctorPerm (.inl s) c |>.toMeta ⟨j', by omega⟩) = .inl f' →
      SrcFieldMentioned (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).srcFields (.inl s) c) j' →
      GenericProjOK E₂ (r.apply .here) (Head.here.map pre₂.sigs) s c hi ls
        ((((E₂.get (r.apply .here)).block.ctors s c).ordinary f').level{ls}) (.inl f')) :
    let η₂ := r.apply .here
    let ηU₂ := Head.here.map pre₂.sigs
    let ΓM := (E₂.get η₂).block.params{ls}.snoc (.ind η₂ s ls Subst.id hi.elim)
    E₂[ΓM] ⊢ canonicalProjMotive E₂ η₂ ηU₂ s c hi ls Subst.id (.inl f) :
      .sort ((((E₂.get η₂).block.ctors s c).ordinary f).level{ls}) := by
  intro η₂ ηU₂ ΓM
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let rLen := syn.registry.length
  let ev := bev.ctor (Fin.castAdd rLen s) (c.cast (bev.dims_prim_ctors s))
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
  have hblk₂ : (E₂.get η₂).block = inductiveMapHead r (E₁.get .here).block := hM.get_block .here
  have hblk₁ : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
  have hBase := support_fieldBase_eq P b syn bev s c hq g'
  have hTyped := supportPosExpr_typed P b syn bev hlay s c hq g'
  dsimp only at hBase hTyped
  have hσSO := support_sigmaSO_wf P b syn bev hlay hE₂ pre₂ r hM s c hi ls g hq hΓM_wf earlier
  have hsp1 : splitFields ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta (g'.cast ev.ordFields_add_recFields.symm)) = .inl f :=
    hsp
  rw [hsp1] at hBase
  obtain ⟨hlen, hOrdType1⟩ := hBase
  have hnfEq : (blockSig P b syn bev).allCtorNfields (.inl s) c = ev.ordFields.length := rfl
  have hord : ev.isRec g' = false := by
    cases hr : ev.isRec g' with
    | false => rfl
    | true =>
      have h2 := blockDecor_ctorPerm_toMeta_rec P b syn bev s c g' hr
      dsimp only at h2
      have hlt : ¬ ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta (g'.cast ev.ordFields_add_recFields.symm)).val < (blockSig P b syn bev).allCtorNfields (.inl s) c := by
        have hordLen : (bev.ctor (Fin.castAdd (List.length syn.registry) s) (c.cast (bev.dims_prim_ctors s))).ordFields.length = ev.ordFields.length := rfl
        rw [hnfEq, h2]; omega
      simp [splitFields, hlt] at hsp1
  cases hExG : (bev.supported s c hq g').exit with
  | recursive _ _ _ _ _ _ =>
    have h := support_isRec_iff_exit_rec P b syn bev s c hq g'
    rw [hExG] at h; dsimp only at h; rw [hord] at h; cases h
  | ordinary O hconv =>
    rw [hExG] at hTyped
    have hTy2 : E₂[ΓM] ⊢ (((supportPosExpr P b syn bev s c hq g').mapHead r){ls}).subst
        (supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g') : .sort ((ev.u g'){ls}) :=
      ((defeq_mapHead hM hTyped).instLevel ls).substitution hσSO
    have hLvlEq : (((E₂.get η₂).block.ctors s c).ordinary f).level = ev.u g' := by
      rw [hblk₂, hblk₁]
      have htm := blockDecor_ctorPerm_toMeta_ord P b syn bev s c g' hord
      dsimp only at htm
      have hfVal : f.val = (ev.ordBefore g'.val).length := by
        have hlt : ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta (g'.cast ev.ordFields_add_recFields.symm)).val < (blockSig P b syn bev).allCtorNfields (.inl s) c := by
          rw [hnfEq, htm]; exact ev.ordBefore_lt_ordFields g' hord
        simp only [splitFields, hlt, ↓reduceDIte, Sum.inl.injEq] at hsp1
        have := congrArg Fin.val hsp1; dsimp only at this; rw [← this]; exact htm
      have hget := ev.ordFields_get_ordBefore g' hord
      dsimp only [inductiveMapHead, Inductive.map, ctorMapHead, Ctor.map, fieldMapHead, Field.map, I, blockOf]
      have hfLt : f.val < ev.ordFields.length := f.isLt
      have hfin : ev.ordFields[f.val]'hfLt = g' := by
        have : (⟨f.val, hfLt⟩ : Fin ev.ordFields.length) = ⟨(ev.ordBefore g'.val).length, ev.ordBefore_lt_ordFields g' hord⟩ := Fin.ext hfVal
        exact (congrArg (fun x : Fin ev.ordFields.length => ev.ordFields[x]) this).trans hget
      exact congrArg ev.u hfin
    rw [← hLvlEq] at hTy2
    have hEqM := blockOf_propProj_here_ord_eqM P b syn bev pre₂ r hM s c hi ls g hq f hlen hOrdType1
    rwa [hEqM] at hTy2

private theorem blockOf_propProj_here_rec_eqM (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ζ₂ : Sigs} {E₂ : Env ζ₂} (pre₂ : punitEnv.as ⟶ E₂.as)
    (r : HeadRen (P.ζ.snoc (.inductive (blockSig P b syn bev))) ζ₂)
    (hM : Layered.Check.EnvMap (P.E.snoc (.inductive (blockOf P b syn bev))) E₂ r)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    {ℓ : Nat} (ls : Fin (blockSig P b syn bev).nlevels → Level ℓ)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (rIdx : Fin ((blockSig P b syn bev).ctors s c).nrecFields)
    (hBase : recFieldBaseType (P.E.snoc (.inductive (blockOf P b syn bev))) .here s c rIdx =
      ((supportPosExpr P b syn bev s c hq (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)).rename
        (supportOrdEmb P b syn bev s c (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields)
          (supportFinsT (syn.pubFields s c) (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val).length)).rename
        (Fin.castLE (Nat.add_le_add_left ((bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordBefore_le_ordFields
          (g.cast (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).ordFields_add_recFields).val) bev.fe.np))) :
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
    let η₂ := r.apply .here
    let ηU₂ := Head.here.map pre₂.sigs
    (((supportPosExpr P b syn bev s c hq g').mapHead r){ls}).subst
        (supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g') =
      canonicalProjMotive E₂ η₂ ηU₂ s c hi ls Subst.id (.inr rIdx) := by
  intro ev g' η₂ ηU₂
  let L := supportFinsT (syn.pubFields s c) g'.val
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  have hblk₂ : (E₂.get η₂).block = inductiveMapHead r (E₁.get .here).block := hM.get_block .here
  have hRecType2 : recFieldBaseType E₂ η₂ s c rIdx =
      ((supportPosExpr P b syn bev s c hq g').mapHead r).rename
        (Ren.comp (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g'.val) bev.fe.np))
          (supportOrdEmb P b syn bev s c g' L.length)) := by
    have hrecMap : recFieldBaseType E₂ η₂ s c rIdx = (recFieldBaseType E₁ .here s c rIdx).mapHead r := by
      unfold recFieldBaseType
      rw [hblk₂]
      simp [inductiveMapHead, ctorMapHead, recField_instantiatedType_mapHead]
      rfl
    rw [hrecMap, hBase, Expr.mapHead_rename, Expr.mapHead_rename, Expr.rename_rename]
  unfold canonicalProjMotive canonicalRecProjMotive
  dsimp only
  rw [hRecType2, Expr.instL_rename, Expr.rename_subst]
  apply Expr.subst_eq_of_agrees_on_mentions
  intro v hvMen
  have hvMen' : ((supportPosExpr P b syn bev s c hq g').mapHead r).mentions v = true := by
    rwa [Expr.mentions_instL] at hvMen
  simp only [Subst.precomp]
  by_cases hv : v.val < bev.fe.np
  · have h2 : (Ren.comp (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g'.val) bev.fe.np))
        (supportOrdEmb P b syn bev s c g' L.length) v).val = v.val :=
      supportOrdEmb_param P b syn bev s c g' L.length v hv
    have hv2 : Ren.comp (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g'.val) bev.fe.np))
        (supportOrdEmb P b syn bev s c g' L.length) v =
        Fin.castAdd ((blockSig P b syn bev).ctors s c).nfields ⟨v.val, hv⟩ := Fin.ext h2
    rw [hv2, Fin.append_left]
    rw [supportSigmaSO_param P b syn bev E₂ pre₂ r s c hi ls g' v hv]
    simp only [Subst.id, Expr.wk, Expr.wkFrom, Expr.rename.var, Ren.wkFrom, hv, ↓reduceDIte]; rfl
  · have hvLt : v.val < bev.fe.np + (supportOrdBefore P b syn bev s c g' L.length).length := v.isLt
    let k : Fin (supportOrdBefore P b syn bev s c g' L.length).length := ⟨v.val - bev.fe.np, by omega⟩
    let fk := supportOrdIdxOf P b syn bev s c g' k
    have hEmbV : (Ren.comp (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g'.val) bev.fe.np))
        (supportOrdEmb P b syn bev s c g' L.length) v).val =
        bev.fe.np + fk.val := by
      simp only [Ren.comp, Fin.val_castLE, supportOrdEmb, hv, ↓reduceDIte]; rfl
    have hEmbSplit : Ren.comp (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g'.val) bev.fe.np))
        (supportOrdEmb P b syn bev s c g' L.length) v =
        Fin.natAdd bev.fe.np fk := Fin.ext hEmbV
    have hEmbMk : Ren.comp (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g'.val) bev.fe.np))
        (supportOrdEmb P b syn bev s c g' L.length) v =
        ⟨bev.fe.np + fk.val, Nat.add_lt_add_left fk.isLt bev.fe.np⟩ := Fin.ext hEmbV
    have hMenRec : (Expr.rename (Ren.comp (Fin.castLE (Nat.add_le_add_left (ev.ordBefore_le_ordFields g'.val) bev.fe.np))
        (supportOrdEmb P b syn bev s c g' L.length))
        ((supportPosExpr P b syn bev s c hq g').mapHead r)).mentions
        ⟨bev.fe.np + fk.val, Nat.add_lt_add_left fk.isLt bev.fe.np⟩ = true := by
      rw [← hEmbMk]; exact expr_mentions_rename_of_mentions hvMen'
    rw [hEmbSplit, Fin.append_right]
    dsimp only [supportSigmaSO]
    rw [dite_eq_right_of_eq_false (eq_false hv), ite_eq_left hMenRec]; rfl

private theorem blockOf_propProj_here_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ζ₂ : Sigs} {E₂ : Env ζ₂} (hE₂ : EnvWF E₂) (pre₂ : punitEnv.as ⟶ E₂.as)
    (r : HeadRen (P.ζ.snoc (.inductive (blockSig P b syn bev))) ζ₂)
    (hM : Layered.Check.EnvMap (P.E.snoc (.inductive (blockOf P b syn bev))) E₂ r)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hi : IsEmpty (Fin ((blockSig P b syn bev).nindices s)))
    {ℓ : Nat} (ls : Fin (blockSig P b syn bev).nlevels → Level ℓ)
    (g : Fin ((blockSig P b syn bev).allCtorArity (.inl s) c))
    (hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s)
    (hΓM_wf : E₂[(E₂.get (r.apply .here)).block.params{ls}.snoc (.ind (r.apply .here) s ls Subst.id hi.elim)] ⊢ ok)
    (rIdx : Fin ((blockSig P b syn bev).ctors s c).nrecFields)
    (hsp : splitFields (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).ctorPerm (.inl s) c |>.toMeta g) = .inr rIdx)
    (earlier : ∀ (j' : Nat) (hjg : j' < g.val) (f' : Fin ((blockSig P b syn bev).ctors s c).nfields),
      splitFields (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).ctorPerm (.inl s) c |>.toMeta ⟨j', by omega⟩) = .inl f' →
      SrcFieldMentioned (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).srcFields (.inl s) c) j' →
      GenericProjOK E₂ (r.apply .here) (Head.here.map pre₂.sigs) s c hi ls
        ((((E₂.get (r.apply .here)).block.ctors s c).ordinary f').level{ls}) (.inl f')) :
    let η₂ := r.apply .here
    let ηU₂ := Head.here.map pre₂.sigs
    let ΓM := (E₂.get η₂).block.params{ls}.snoc (.ind η₂ s ls Subst.id hi.elim)
    ∃ u : Level ℓ, E₂[ΓM] ⊢ canonicalProjMotive E₂ η₂ ηU₂ s c hi ls Subst.id (.inr rIdx) : .sort u := by
  intro η₂ ηU₂ ΓM
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let rLen := syn.registry.length
  let ev := bev.ctor (Fin.castAdd rLen s) (c.cast (bev.dims_prim_ctors s))
  let g' : Fin ev.nf := g.cast ev.ordFields_add_recFields
  have hBase := support_fieldBase_eq P b syn bev s c hq g'
  have hTyped := supportPosExpr_typed P b syn bev hlay s c hq g'
  dsimp only at hBase hTyped
  have hσSO := support_sigmaSO_wf P b syn bev hlay hE₂ pre₂ r hM s c hi ls g hq hΓM_wf earlier
  have hsp1 : splitFields ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta (g'.cast ev.ordFields_add_recFields.symm)) = .inr rIdx :=
    hsp
  rw [hsp1] at hBase
  have hnfEq : (blockSig P b syn bev).allCtorNfields (.inl s) c = ev.ordFields.length := rfl
  have hrec : ev.isRec g' = true := by
    cases hr : ev.isRec g' with
    | true => rfl
    | false =>
      have h2 := blockDecor_ctorPerm_toMeta_ord P b syn bev s c g' hr
      dsimp only at h2
      have hlt : ((blockDecor P b syn bev).ctorPerm (.inl s) c |>.toMeta (g'.cast ev.ordFields_add_recFields.symm)).val < (blockSig P b syn bev).allCtorNfields (.inl s) c := by
        rw [hnfEq, h2]; exact ev.ordBefore_lt_ordFields g' hr
      simp [splitFields, hlt] at hsp1
  cases hExG : (bev.supported s c hq g').exit with
  | ordinary _ _ =>
    have h := support_isRec_iff_exit_rec P b syn bev s c hq g'
    rw [hExG] at h; dsimp only at h; rw [hrec] at h; cases h
  | recursive arity Δ t κ hΔ hconv =>
    rw [hExG] at hTyped
    obtain ⟨u_r, hTyped⟩ := hTyped
    refine ⟨u_r{ls}, ?_⟩
    have hTy2 : E₂[ΓM] ⊢ (((supportPosExpr P b syn bev s c hq g').mapHead r){ls}).subst
        (supportSigmaSO P b syn bev E₂ pre₂ r s c hi ls g') : .sort (u_r{ls}) :=
      ((defeq_mapHead hM hTyped).instLevel ls).substitution hσSO
    have hEqM := blockOf_propProj_here_rec_eqM P b syn bev pre₂ r hM s c hi ls g hq rIdx hBase
    rwa [hEqM] at hTy2

/-- **P1 (`blockOf_propProj_here`):** The newly installed inductive block `.here` at
`blockDecor P b syn bev` satisfies `PropProjMotiveOKMapStable`. -/
theorem blockOf_propProj_here (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    let I := blockOf P b syn bev
    let E₁ := P.E.snoc (.inductive I)
    PropProjMotiveOKMapStable E₁ P.pre.step .here (blockDecor P b syn bev) := by
  intro I E₁ ζ₂ E₂ hE₂ pre₂ r hM _ s c hi ℓ ls g hlvl0 huniq
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let η₂ : Head ζ₂ (.inductive (blockSig P b syn bev)) := r.apply .here
  have hblk₂ : (E₂.get η₂).block = inductiveMapHead r (E₁.get .here).block := hM.get_block .here
  have hblk₁ : (E₁.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
  have hq : Qualifies bev.fe (fun s => (b.types[s]).ctors.length) s := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hblk₂, hblk₁] at hlvl0; exact hlvl0
    · have hge : 0 < (b.types[s]).ctors.length := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      have hle : (b.types[s]).ctors.length ≤ 1 := by
        by_contra hgt; push Not at hgt
        have h0 : (⟨0, by change 0 < (b.types[s]).ctors.length; omega⟩ : Fin ((blockSig P b syn bev).nctors s)) = c :=
          huniq ⟨0, by change 0 < (b.types[s]).ctors.length; omega⟩
        have h1 : (⟨1, by change 1 < (b.types[s]).ctors.length; omega⟩ : Fin ((blockSig P b syn bev).nctors s)) = c :=
          huniq ⟨1, by change 1 < (b.types[s]).ctors.length; omega⟩
        have h01 : (0 : Nat) = 1 := congrArg Fin.val (h0.trans h1.symm)
        cases h01
      exact Nat.le_antisymm hle hge
    · by_contra hne
      exact hi.elim ⟨0, Nat.pos_of_ne_zero hne⟩
  let ΓM := (E₂.get η₂).block.params{ls}.snoc (.ind η₂ s ls Subst.id hi.elim)
  have hΓM_wf : E₂[ΓM] ⊢ ok := by
    have hB := hE₂.inductiveWF η₂
    have hΓ₀ : E₂[(E₂.get η₂).block.params{ls}] ⊢ ok := by
      have h := (hB.params.instLevel (Q := fun _ => True) ls fun _ => trivial).appendCtxWF .nil
      simpa [Ctx.instL, Tele.map, Tele.nil_append] using h
    have hps₀ : ∀ q : Fin (blockSig P b syn bev).nparams,
        E₂[(E₂.get η₂).block.params{ls}] ⊢ Subst.id q : (E₂.get η₂).block.paramType ls Subst.id q := fun q => by
      have hv := hΓ₀.var q
      have hget : ((E₂.get η₂).block.params{ls}).get q = (E₂.get η₂).block.paramType ls Subst.id q := by
        unfold Inductive.paramType
        rw [Ctx.get_eq_entry_rename _ q q.val (by omega) rfl, Ctx.entry_instL, ← Expr.subst_vars]
        congr 1
      rwa [hget] at hv
    exact hΓ₀.snoc ⟨_, .indDF hps₀ hi.elim⟩
  dsimp only
  cases hsp : splitFields (((blockDecor P b syn bev).mapHead (E₂ := E₂) r).ctorPerm (.inl s) c |>.toMeta g) with
  | inl f => exact blockOf_propProj_here_ord P b syn bev hlay hE₂ pre₂ r hM s c hi ls g hq hΓM_wf f hsp
  | inr rIdx => exact blockOf_propProj_here_rec P b syn bev hlay hE₂ pre₂ r hM s c hi ls g hq hΓM_wf rIdx hsp

end PropProjHere

end Model
