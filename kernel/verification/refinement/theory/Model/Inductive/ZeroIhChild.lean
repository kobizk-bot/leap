module

public import Model.Inductive.ZeroIh
public import Model.Inductive.IhExchange

/-!
# Auxiliary IH children (`Model.Inductive.ZeroIhChild`)

`zero_ihChild`: every IH slot of an auxiliary constructor of `blockOf` is backed by a child field
(`NestedPosField`) or a native recursive field of its container state, with agreeing telescopes
and indices at `.noRec`. The comparison between the collapsed exit (the positive field's data)
and the block's IH telescope (`extMap` of the same exit) is `clean_extMap_eq_collapse_at`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.SessionTheory Leap.EndStatement

/-! ### 1. The ordinary prefix of an auxiliary field context -/

section Prefix

variable {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}

theorem ctx_entry_castEnd_zc {ζ : Sigs} {ℓ a b₁ b₂ p : Nat} (h : b₁ = b₂) (Γ : Ctx ζ ℓ a b₁)
    (ha : a ≤ p) (hp : p < b₂) :
    Ctx.entry (Γ.castEnd h) ha hp = Γ.entry ha (h ▸ hp) := by
  subst h; rfl

/-- The auxiliary field context of `I` at `(a, c)` as the container's field telescope at the
auxiliary state (copy of the `NestedSound` helper of the same shape). -/
theorem allFieldTele_here_eq_fieldTele_zc (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    let st := NestedState.ofAux (E₀ := E₀) I a
    let aux := I.auxSorts a
    let c' := c.cast aux.nctors_eq.symm
    let E' := E₀.snoc (.inductive I)
    let I_a := (E'.get (.there st.head)).block
    I.params.map (.step (sig := .inductive ι) .refl) ++
      E'.allFieldTele .here Level.param .var (.inr a) c =
    (I.params.map (.step (sig := .inductive ι) .refl) ++
      (I_a.ctors st.sort c').fieldTele I_a (.there st.head) st.levels st.params).castEnd
      (by rcases aux.ctorArity_eq c with ⟨h1, h2⟩
          dsimp only [st, NestedState.ofAux, aux, c', IndSig.allCtorNfields, IndSig.allCtorNrecFields] at h1 h2 ⊢; omega) := by
  intro st aux c' E' I_a
  have hAr := aux.ctorArity_eq c
  dsimp only [Env.allFieldTele, st, NestedState.ofAux, aux, c', E', I_a] at hAr ⊢
  have hgen : ∀ (n₁ n₂ m₁ m₂ : Nat) (h1 : n₁ = m₁) (h2 : n₂ = m₂)
      (Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels ι.nparams (ι.nparams + n₁ + n₂)),
      Δ₁ = Δ₂ →
      I.params.map (.step (sig := .inductive ι) .refl) ++
        Δ₁.castEnd (by omega : ι.nparams + n₁ + n₂ = ι.nparams + m₁ + m₂) =
      (I.params.map (.step (sig := .inductive ι) .refl) ++ Δ₂).castEnd (by omega) := by
    intro n₁ n₂ m₁ m₂ h1 h2 Δ₁ Δ₂ hΔ; subst h1; subst h2; subst hΔ; rfl
  refine hgen _ _ _ _ hAr.1 hAr.2 _ _ ?_
  change (I_a.ctors st.sort c').fieldTele I_a (.there st.head)
      ((I.map (.step (sig := .inductive ι) .refl)).auxLevels a Level.param)
      ((I.map (.step (sig := .inductive ι) .refl)).auxParams .here a Level.param .var) =
    (I_a.ctors st.sort c').fieldTele I_a (.there st.head) st.levels st.params
  congr 1
  · funext j; exact Level.inst_id _
  · funext q
    exact (Expr.subst_id _).trans ((Expr.instL_param _).trans (Expr.instSelf_liftSelf_step _))

/-- The first `ι.nparams + k` entries of the auxiliary field context are those of the container
state's ordinary-field context `ctorOrdCtx c k`. -/
theorem auxField_entry_ord_zc (a : Fin ι.nnested) (c : Fin (ι.auxNctors a))
    (k : Nat) (hk : k ≤ ((NestedState.ofAux (E₀ := E₀) I a).sig.ctors (NestedState.ofAux (E₀ := E₀) I a).sort
      (c.cast (I.auxSorts a).nctors_eq.symm)).nfields)
    (p : Nat) (hp₁ : p < ι.nparams + k)
    (hp₂ : p < ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields) :
    (I.params.map (.step (sig := .inductive ι) .refl) ++
        (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c).entry (Nat.zero_le p) hp₂ =
      ((NestedState.ofAux (E₀ := E₀) I a).ctorOrdCtx (c.cast (I.auxSorts a).nctors_eq.symm) k hk).entry
        (Nat.zero_le p) hp₁ := by
  rw [allFieldTele_here_eq_fieldTele_zc, ctx_entry_castEnd_zc]
  unfold NestedState.ctorOrdCtx
  by_cases hpn : p < ι.nparams
  · rw [Ctx.entry_append_left _ _ _ hpn, Ctx.entry_append_left _ _ _ hpn]
  · have hpn' : ι.nparams ≤ p := Nat.le_of_not_lt hpn
    rw [Ctx.entry_append_right _ _ _ hpn', Ctx.entry_append_right _ _ _ hpn']
    obtain ⟨f, rfl⟩ : ∃ f : Fin k, p = ι.nparams + f.val := ⟨⟨p - ι.nparams, by omega⟩, by simp; omega⟩
    unfold Ctor.fieldTele
    erw [Ctx.entry_append_left _ _ hpn' (Nat.lt_of_lt_of_le (Nat.add_lt_add_left f.isLt _) (Nat.add_le_add_left hk _))]
    unfold Ctor.ordinaryFieldTele
    erw [Ctor.ordinaryFieldTeleAux_entry (f := f.castLE hk)]
    have hblk : ((E₀.snoc (.inductive I)).get (.there (NestedState.ofAux (E₀ := E₀) I a).head)).block =
        (E₀.get (NestedState.ofAux (E₀ := E₀) I a).head).block.map (.step .refl) :=
      Entry.block_map _ (.step .refl)
    rw [Ctor.ordinaryTeleAux_map]
    erw [show ∀ (ctor : Ctor (ζ₀.snoc (.inductive ι)) (NestedState.ofAux (E₀ := E₀) I a).sig
          (NestedState.ofAux (E₀ := E₀) I a).sort
          ((NestedState.ofAux (E₀ := E₀) I a).sig.ctors (NestedState.ofAux (E₀ := E₀) I a).sort
            (c.cast (I.auxSorts a).nctors_eq.symm))),
        Ctx.substN (NestedState.ofAux (E₀ := E₀) I a).params k
          ((ctor.ordinaryTeleAux k hk){(NestedState.ofAux (E₀ := E₀) I a).levels}) =
        ctor.ordinaryFieldTeleAux (.there (NestedState.ofAux (E₀ := E₀) I a).head)
          (NestedState.ofAux (E₀ := E₀) I a).levels (NestedState.ofAux (E₀ := E₀) I a).params k hk
        from fun _ => rfl]
    erw [Ctor.ordinaryFieldTeleAux_entry (f := f), hblk]
    rfl

theorem ctxWF_of_teleWF_nil_zc {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, (E[Γ] ⊢ ok) → TeleWF E (fun _ => True) .nil Γ
  | 0, .nil, _ => .nil
  | _ + 1, .snoc _ _, .snoc hΓ ⟨u, ht⟩ =>
    .snoc (ctxWF_of_teleWF_nil_zc hΓ) ⟨u, trivial, by simpa [Tele.nil_append] using ht⟩

/-- The auxiliary field context of `blockOf` at `(a, c)` is well formed at `.noRec`. -/
theorem auxField_ctxWF_noRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    (P.E.snoc (.inductive (blockOf P b syn bev)))[
        (blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c] ⊢[.noRec] ok := by
  let I := blockOf P b syn bev
  let E' := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let e := bev.entry a
  let preStep : P.E.as ⟶ E'.as := Env.Prefix.step .refl
  have hMaps : HeadRuleSet.MapsTo preStep.sigs .all (HeadRuleSet.noRec (ζ₀ := P.ζ) (ι := blockSig P b syn bev)) :=
    fun _ _ _ => trivial
  have hrfe := (aux_container_ctor_spec P b syn bev hlay a c).1
  have hauxP : E'[I.params.map (.step .refl)] ⊢[.noRec] auxParams P b syn bev a ⊣
      ((P.E.get e.η).block.params.map (.step .refl)){e.us} := by
    have hdPub := entryEv_d_substWF P b syn bev a
    intro q
    have hq := primMap_defeq P b syn bev (hdPub q)
    have hG : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length) = I.params.map (.step .refl) := by
      simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
      exact axMapCtx_of_prefix (.step .refl) (primTerm P b syn bev) bev.fe.params
    have hT : primMap P b syn bev
        (((((bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.params){e.us}).get q).subst e.d) =
        ((((P.E.get e.η).block.params.map (.step .refl)){e.us}).get q).subst (auxParams P b syn bev a) := by
      have hblkP : (bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block =
          (P.E.get e.η).block.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
        rw [axEnvAux_get_base]; exact Entry.block_map _ _
      rw [hblkP, primMap, ← axMap_subst]
      congr 1
      change axMap stepSig (primTerm P b syn bev)
          (Ctx.get q ((Ctx.map (famAxPrefix P.ζ syn.universes.length b.types.length) (P.E.get e.η).block.params){e.us})) =
        Ctx.get q ((Ctx.map stepSig (P.E.get e.η).block.params){e.us})
      rw [← Ctx.get_instL, ← Ctx.get_instL, Ctx.get_map, Ctx.get_map,
        ← Expr.map_instL, axMap_of_prefix, Expr.map_instL]
    rw [hG, hT] at hq
    exact hq
  have hPosTele : TeleWFR E' .noRec (fun _ => True)
      (((P.E.get e.η).block.params.map (.step .refl)){e.us})
      (((posFields P.E e.η (.inl e.sort) c).map (.step .refl)){e.us}) := by
    have h1 : TeleWF P.E (fun _ => True) (P.E.get e.η).block.params (posFields P.E e.η (.inl e.sort) c) := by
      simpa [Tele.nil_append] using (teleWF_append_inv (ctxWF_of_teleWF_nil_zc hrfe.2.1)).2
    have h2 := (TeleWFR.map (K₂ := .noRec) preStep hMaps h1).instLevel (Q := fun _ => True) e.us fun _ => trivial
    simpa [preStep, Env.Prefix.sigs] using h2
  have hIparamsWF : E'[I.params.map stepSig] ⊢[.noRec] ok := by
    have h1 := (TeleWFR.map (K₂ := .noRec) preStep hMaps bev.fe.params_wf).appendCtxWF .nil
    have hps : preStep.sigs = stepSig := rfl
    simpa [hps, Tele.nil_append, I, blockOf] using h1
  have hok := (hPosTele.substitution hauxP).appendCtxWF hIparamsWF
  rw [aux_allFieldTele_eq_substN_posFields P b syn bev a c]
  have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
      (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
      (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
      E'[G₁ ++ G₂] ⊢[.noRec] ok → E'[G₁ ++ G₂.castEnd hn] ⊢[.noRec] ok := by
    intro _ _ hn _ _ h; subst hn; exact h
  rw [← Ctx.map_instL] at hok
  exact hcastApp _ _ _ hok

/-- Weakening from the container state's ordinary-field context `ctorOrdCtx c k` into the
auxiliary field context. -/
theorem ctorOrdCtx_auxField_substWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
      (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
      (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).nfields)
    (h : bev.fe.np + k ≤ bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) :
    (P.E.snoc (.inductive (blockOf P b syn bev)))[
        (blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c] ⊢[.noRec]
      (fun v : Var (bev.fe.np + k) => .var (Fin.castLE h v)) ⊣
      (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).ctorOrdCtx
        (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm) k hk := by
  intro v
  have hΓ := auxField_ctxWF_noRec P b syn bev hlay a c
  have hvar := hΓ.var (Fin.castLE h v)
  have hget : Ctx.get (Fin.castLE h v)
      ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c) =
      (Ctx.get v ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).ctorOrdCtx
        (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm) k hk)).subst
        (fun w : Var (bev.fe.np + k) => .var (Fin.castLE h w)) := by
    rw [Ctx.get_eq_entry_rename _ _ v.val (Nat.lt_of_lt_of_le v.isLt h) rfl,
      Ctx.get_eq_entry_rename _ v v.val v.isLt rfl, Expr.subst_vars, Expr.rename_rename]
    erw [auxField_entry_ord_zc (E₀ := P.E) (I := blockOf P b syn bev) a c k hk v.val v.isLt]
    rfl
  rw [hget] at hvar
  exact hvar

end Prefix

/-! ### 2. Readings of an exit telescope and its indices -/

/-- A written recursive field `g` of any member's constructor exits recursively
in the syntax, and the exit's binders and indices are `Reads` of the walked binder and index
trees (generalization of the primary-constructor extraction in `PrimaryExchange`). -/
theorem recExit_reads_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (j : Fin (b.types.length + syn.registry.length)) (cExp : Fin (ctorsOfT syn.outss j.val))
    (g : Fin (bev.ctor j cExp).nf) (hrec : (bev.ctor j cExp).isRec g = true) :
    let ev := bev.ctor j cExp
    let arityR := (ev.recExitAux g hrec).arity
    let t' := (ev.recExitAux g hrec).target
    ∃ tSyn idxSyn,
      syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ = .recursive tSyn idxSyn ∧
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length = arityR ∧
      (match tSyn with | .inl s₀ => s₀.val | .inr a₀ => b.types.length + a₀.val) = t'.val ∧
      (∀ (i : Fin arityR) (hi : i.val < (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ teleTake ((ev.recExitAux g hrec).tele) i.val i.isLt.le))
          (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take i.val).map Prod.fst)
            (bev.fe.np + g.val + i.val))
          (OpenTerm.close bev.priv ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)[i.val]'hi).2)
          (teleAt ((ev.recExitAux g hrec).tele) i)) ∧
      (∀ (i : Fin (bev.fe.nidx t')) (hi : i.val < idxSyn.length),
        Reads bev.fe.expEnv .all
          (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
          syn.universes bev.universes_nodup
          (LocalContext.ofCtx (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ (ev.recExitAux g hrec).tele))
          (localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst)
            (bev.fe.np + g.val + arityR))
          (OpenTerm.close bev.priv (idxSyn[i.val]'hi)) ((ev.recExitAux g hrec).idx i)) := by
  intro ev arityR t'
  have hrecG : ev.isRec g = true := hrec
  have hExRead := bev.reads.2.2.1 j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  dsimp only at hExRead
  cases hs : syn.exits j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ with
  | ordinary =>
    rw [hs] at hExRead
    cases he : ev.exit g with
    | ordinary _ _ => simp [CtorEv.isRec, he] at hrecG
    | recursive _ _ _ _ _ _ => simp [ev, he] at hExRead
  | recursive tSyn idxSyn =>
    rw [hs] at hExRead
    cases he : ev.exit g with
    | ordinary _ _ => simp [CtorEv.isRec, he] at hrecG
    | recursive a0 Δ0 t0 κ0 _ _ =>
      simp only [ev, he] at hExRead
      have h1 : arityR = a0 := by
        dsimp only [arityR, CtorEv.recExitAux]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      have h2 : t' = t0 := by
        dsimp only [t', CtorEv.recExitAux]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      have h3 : HEq ((ev.recExitAux g hrec).tele) Δ0 := by
        dsimp only [CtorEv.recExitAux]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      have h4 : HEq ((ev.recExitAux g hrec).idx) κ0 := by
        dsimp only [CtorEv.recExitAux]
        split
        · rename_i hE; rw [he] at hE; cases hE
        · rename_i a1 Δ1 t1 κ1 _ _ hE; rw [he] at hE; cases hE; rfl
      subst h1; subst h2; cases h3; cases h4
      exact ⟨tSyn, idxSyn, rfl, hExRead.1, hExRead.2.1, fun i hi => (hExRead.2.2.1 i hi).1,
        fun i hi => (hExRead.2.2.2 i hi).1⟩

/-! ### Telescope helpers -/

private theorem ctx_map_teleTake_zc {ζ₁ ζ₂ : Sigs} {ℓ a n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Φ : Ctx ζ₁ ℓ a (a + n)) (m : Nat) (hm : m ≤ n) :
    Ctx.map pre (teleTake Φ m hm) = teleTake (Ctx.map pre Φ) m hm := by
  have hsplit : ∀ (d : Nat) {c : Nat} (hac : a ≤ c) (Ψ : Ctx ζ₁ ℓ a (c + d)),
      Ctx.map pre (Tele.split hac d Ψ).1 = (Tele.split hac d (Ctx.map pre Ψ)).1 := by
    intro d; induction d with
    | zero => intro _ _ _; rfl
    | succ d ihd =>
      intro _ hac Ψ; cases Ψ with
      | nil => omega
      | snoc Ψ' A => exact ihd hac Ψ'
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Ψ : Ctx ζ₁ ℓ a n₁),
      Ctx.map pre (Ψ.castEnd hn) = (Ctx.map pre Ψ).castEnd hn := by
    intro _ _ hn _; subst hn; rfl
  unfold teleTake; rw [hsplit, hcast]

private theorem teleAt_map_zc {ζ₁ ζ₂ : Sigs} {ℓ a n : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Φ : Ctx ζ₁ ℓ a (a + n)) (g : Fin n) :
    (teleAt Φ g).map pre = teleAt (Φ.map pre) g := by
  have h1 := teleTake_succ Φ g
  have h2 := teleTake_succ (Φ.map pre) g
  have h3 := congrArg (Ctx.map pre) h1
  rw [ctx_map_teleTake_zc] at h3
  change teleTake (Φ.map pre) (g.val + 1) _ =
    ((teleTake Φ g.val g.isLt.le).map pre).snoc ((teleAt Φ g).map pre) at h3
  rw [ctx_map_teleTake_zc, h2] at h3
  exact congrArg (fun (Ψ : Ctx ζ₂ ℓ a (a + g.val + 1)) => match Ψ with | .snoc _ A => A) h3.symm

/-! ### more helpers -/

private theorem ctx_substN_toSubst_eq_renameN_zc {ζ : Sigs} {ℓ a b : Nat} (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN (fun v => Expr.var (ρ v)) k Δ = Ctx.renameN ρ Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih =>
    change (Ctx.substN (fun v => Expr.var (ρ v)) k Δ).snoc
        (A.subst (Subst.liftN (fun v => Expr.var (ρ v)) k)) =
      (Ctx.renameN ρ Δ).snoc (A.rename (ρ.liftN k))
    rw [ih, Subst.liftN_vars, Expr.subst_vars]

/-! ### 3. The two renamings of an ordinary prefix agree -/

/-- On the collapsed ordinary prefix before the written position of an ordinary container field
`fd`, the written-to-positional renaming after `toPubPrefix` is the ordinal renaming
`ordToDefAuxRen` (weakened into the full field context). -/
theorem toPubPrefix_auxToPos_zc {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (fd : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (hbase : bev.fe.np + fd.val ≤ bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) :
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let g := evPos bev a c fd
    let perm := (bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c
    let ρ_g : Ren (bev.fe.np + g.val)
        (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
          (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
      auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (Nat.add_assoc _ _ _).symm perm
    ∀ v : Var (bev.fe.np + (ev.ordBefore g.val).length),
      ((toPubPrefix ev g.val g.isLt.le v).subst
          (fun w => (.var (ρ_g w) : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _))) =
        .var (Fin.castLE hbase (ordToDefAuxRen hlay bev hprov a c fd.val (Nat.le_of_lt fd.isLt)
          (v.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) (ordCut_eq_evPos_cv bev a c fd).symm)))) := by
  intro ev g perm ρ_g v
  have hcutEq : ev.ordBefore (ordCut bev a c fd.val (Nat.le_of_lt fd.isLt)) = ev.ordBefore g.val :=
    congrArg ev.ordBefore (ordCut_eq_evPos_cv bev a c fd)
  have hmap := ordBefore_ordCut hlay bev hprov a c fd.val (Nat.le_of_lt fd.isLt)
  rw [hcutEq] at hmap
  unfold toPubPrefix
  by_cases hv : v.val < bev.fe.np
  · simp only [hv, ↓reduceDIte]; change Expr.var _ = Expr.var _
    congr 1
    apply Fin.ext
    simp [ρ_g, auxToPosRen, Perm.invRen, ordToDefAuxRen, hv]
  · simp only [hv, ↓reduceDIte]; change Expr.var _ = Expr.var _
    congr 1
    apply Fin.ext
    have hi : v.val - bev.fe.np < (ev.ordBefore g.val).length := by omega
    have hiN : v.val - bev.fe.np < (nonChildBefore bev a c fd.val (Nat.le_of_lt fd.isLt)).length := by
      have := congrArg List.length hmap; simp only [List.length_map] at this; omega
    have hget : ((ev.ordBefore g.val)[v.val - bev.fe.np]'hi).val =
        (wr bev a c (((nonChildBefore bev a c fd.val (Nat.le_of_lt fd.isLt))[v.val - bev.fe.np]'hiN).castLE
          (Nat.le_of_lt fd.isLt))).val := by
      have h1 := congrArg (fun l => l[v.val - bev.fe.np]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiN,
        Option.map_some, Option.some.injEq] at h1
      exact h1
    simp only [ρ_g, auxToPosRen, Perm.invRen, ordToDefAuxRen, Fin.val_cast, Fin.val_castLE]
    have hge : ¬ (bev.fe.np + ((ev.ordBefore g.val)[v.val - bev.fe.np]'hi).val < bev.fe.np) := by omega
    simp only [hge, ↓reduceDIte, hv, Nat.add_sub_cancel_left]
    congr 1
    have key : ∀ (x y : Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c)),
        x = perm.toLean y → (perm.toMeta x).val = y.val := by
      intro x y h; rw [h, perm.right_inv]
    exact key _ ⟨((nonChildBefore bev a c fd.val (Nat.le_of_lt fd.isLt))[v.val - bev.fe.np]'hiN).val, by
        have := ((nonChildBefore bev a c fd.val (Nat.le_of_lt fd.isLt))[v.val - bev.fe.np]'hiN).isLt
        dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
      (Fin.ext (by rw [hget]; rfl))

theorem toPubPrefix_auxToPos_gen_zc {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos P.rows b syn rs) (bev : BlockEv P b syn) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (k : Nat) (hk : k ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (g : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf)
    (hg : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore g.val =
      (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore (ordCut bev a c k hk))
    (hbase : bev.fe.np + k ≤ bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) :
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let perm := (bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c
    let ρ_g : Ren (bev.fe.np + g.val)
        (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
          (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
      auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (Nat.add_assoc _ _ _).symm perm
    ∀ v : Var (bev.fe.np + (ev.ordBefore g.val).length),
      ((toPubPrefix ev g.val g.isLt.le v).subst
          (fun w => (.var (ρ_g w) : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _))) =
        .var (Fin.castLE hbase (ordToDefAuxRen hlay bev hprov a c k hk
          (v.cast (congrArg (fun l => bev.fe.np + l.length) hg)))) := by
  intro ev perm ρ_g v
  have hcutEq : ev.ordBefore (ordCut bev a c k hk) = ev.ordBefore g.val := hg.symm
  have hmap := ordBefore_ordCut hlay bev hprov a c k hk
  rw [hcutEq] at hmap
  unfold toPubPrefix
  by_cases hv : v.val < bev.fe.np
  · simp only [hv, ↓reduceDIte]; change Expr.var _ = Expr.var _
    congr 1
    apply Fin.ext
    simp [ρ_g, auxToPosRen, Perm.invRen, ordToDefAuxRen, hv]
  · simp only [hv, ↓reduceDIte]; change Expr.var _ = Expr.var _
    congr 1
    apply Fin.ext
    have hi : v.val - bev.fe.np < (ev.ordBefore g.val).length := by omega
    have hiN : v.val - bev.fe.np < (nonChildBefore bev a c k hk).length := by
      have := congrArg List.length hmap; simp only [List.length_map] at this; omega
    have hget : ((ev.ordBefore g.val)[v.val - bev.fe.np]'hi).val =
        (wr bev a c (((nonChildBefore bev a c k hk)[v.val - bev.fe.np]'hiN).castLE
          hk)).val := by
      have h1 := congrArg (fun l => l[v.val - bev.fe.np]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hiN,
        Option.map_some, Option.some.injEq] at h1
      exact h1
    simp only [ρ_g, auxToPosRen, Perm.invRen, ordToDefAuxRen, Fin.val_cast, Fin.val_castLE]
    have hge : ¬ (bev.fe.np + ((ev.ordBefore g.val)[v.val - bev.fe.np]'hi).val < bev.fe.np) := by omega
    simp only [hge, ↓reduceDIte, hv, Nat.add_sub_cancel_left]
    congr 1
    have key : ∀ (x y : Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c)),
        x = perm.toLean y → (perm.toMeta x).val = y.val := by
      intro x y h; rw [h, perm.right_inv]
    exact key _ ⟨((nonChildBefore bev a c k hk)[v.val - bev.fe.np]'hiN).val, by
        have := ((nonChildBefore bev a c k hk)[v.val - bev.fe.np]'hiN).isLt
        dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩
      (Fin.ext (by rw [hget]; rfl))


/-! ### 4. The collapsed and `extMap` exit telescopes agree at `.noRec` -/

/-- Lifting a pointwise-composed substitution through `liftN`. -/
theorem subst_liftN_comp_zc {ζ : Sigs} {ℓ m₁ m₂ m₃ : Nat}
    (σ₁ : Subst ζ ℓ m₁ m₂) (σ₂ : Subst ζ ℓ m₂ m₃) (k : Nat) (v : Var (m₁ + k)) :
    (σ₁.liftN k v).subst (σ₂.liftN k) = Subst.liftN (fun w => (σ₁ w).subst σ₂) k v :=
  congrFun (Subst.liftN_comp σ₁ σ₂ k) v

/-- For a written recursive exit `r` of auxiliary constructor `(a, c)` and any ordinal renaming
`r_ord` of the collapsed ordinary prefix into the auxiliary field context that agrees with the
written-to-positional renaming after `toPubPrefix`, the collapsed exit telescope and the `extMap`
exit telescope are binder-wise convertible at `.noRec`. -/
theorem aux_exit_teleEquiv_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (g : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf)
    (hrec : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).isRec g = true)
    (r_ord : Ren (bev.fe.np + ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
        (g).val).length)
      (bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
        ((blockSig P b syn bev).auxCtors a c).ctorNrecFields))
    (hσ : (P.E.snoc (.inductive (blockOf P b syn bev)))[(blockOf P b syn bev).params.map
        (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c] ⊢[.noRec]
      (fun v => .var (r_ord v)) ⊣
      (ordCtx P (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
        (g).val
        (g).isLt.le).map
        (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl))
    (hag : ∀ v, ((toPubPrefix (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
          (g).val
          (g).isLt.le v).subst
          (fun w => (.var (auxToPosRen
            (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq
              (g).isLt
              (bev.dims_aux_nf a c)))
            (Nat.add_assoc _ _ _).symm ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c) w) :
              Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _))) =
        .var (r_ord v)) :
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let ρ_g : Ren (bev.fe.np + g.val)
        (bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
          ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) :=
      auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (Nat.add_assoc _ _ _).symm ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c)
    Layered.Check.TeleEquivNoRec P.E (blockOf P b syn bev)
      ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c)
      (Ctx.substN (fun v => .var (r_ord v)) ((ev.recExitAux g hrec).arity)
        ((collapseTele P ev g.val g.isLt.le ((ev.recExitAux g hrec).tele)).map
          (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)))
      (Ctx.substN (fun v => .var (ρ_g v)) ((ev.recExitAux g hrec).arity) (extMapCtx P b syn bev ((ev.recExitAux g hrec).tele))) := by
  intro ev ρ_g
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hMaps : HeadRuleSet.MapsTo preStep.sigs .all (HeadRuleSet.noRec (ζ₀ := P.ζ) (ι := blockSig P b syn bev)) :=
    fun _ _ _ => trivial
  let Γ_F := I.params.map stepSig ++ E₁.allFieldTele .here Level.param .var (.inr a) c
  let j := Fin.natAdd b.types.length a
  let cExp := c.cast (bev.dims_aux_ctors a)
  let arity := (ev.recExitAux g hrec).arity
  let Δ := (ev.recExitAux g hrec).tele
  let σ₁ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _ _ := fun v => .var (r_ord v)
  let σ₂ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _ _ := fun v => .var (ρ_g v)
  have hΓF : E₁[Γ_F] ⊢[.noRec] ok := auxField_ctxWF_noRec P b syn bev hlay a c
  have hΓF_tele : TeleWFR E₁ .noRec (fun _ => True) .nil Γ_F := by
    have hgo : ∀ {n : Nat} {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        E₁[Γ] ⊢[.noRec] ok → TeleWFR E₁ .noRec (fun _ => True) .nil Γ := by
      intro n Γ h
      induction Γ with
      | nil => exact .nil
      | snoc Γ' t ih =>
        cases h with
        | snoc h' ht =>
          obtain ⟨u, hu⟩ := ht
          exact .snoc (ih h') ⟨u, trivial, by simpa [Tele.nil_append] using hu⟩
    exact hgo hΓF
  have hrecG : ev.isRec g = true := hrec
  have ⟨hΔ, _⟩ := recExit_spec ev g hrecG
  obtain ⟨tSyn, idxSyn, hsRec, hArgsLen, htSynVal, hArgsRd, hIdxRd⟩ := recExit_reads_zc P b syn bev j cExp g hrec
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have ⟨hArgsCl, _⟩ := fieldWalk_closedAt P b syn hlay j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hArgsAv := ((syn_ctor_avoidsPriv P b syn bev hlay j cExp).2.2.2 ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).1
  have hStage := aux_stagePrefix_substWF P b syn bev hlay a c g
  have hTakeCol : ∀ (k : Nat) (hk : k ≤ arity),
      teleTake ((collapseTele P ev g.val g.isLt.le Δ).map stepSig) k hk =
        (collapseTele P ev g.val g.isLt.le (teleTake Δ k hk)).map stepSig := by
    intro k hk
    rw [← ctx_map_teleTake_zc]
    unfold collapseTele
    rw [teleTake_substN, ← axMapCtx_teleTake]
  have hTakeExt : ∀ (k : Nat) (hk : k ≤ arity),
      teleTake (extMapCtx P b syn bev Δ) k hk = extMapCtx P b syn bev (teleTake Δ k hk) := by
    intro k hk
    unfold extMapCtx
    rw [axMapCtx_teleTake]
  have key : ∀ (k : Nat) (hk : k ≤ arity),
      Layered.Check.TeleEquivNoRec P.E I Γ_F
        (Ctx.substN σ₁ k (teleTake ((collapseTele P ev g.val g.isLt.le Δ).map stepSig) k hk))
        (Ctx.substN σ₂ k (teleTake (extMapCtx P b syn bev Δ) k hk)) := by
    intro k
    induction k with
    | zero => intro hk; rw [teleTake_zero, teleTake_zero]; exact .nil
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      let i : Fin arity := ⟨k, hk⟩
      rw [teleTake_succ _ i, teleTake_succ _ i]
      refine .snoc ihk ?_
      -- the binder `i`
      have hAt₁ : teleAt ((collapseTele P ev g.val g.isLt.le Δ).map stepSig) i =
          ((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (teleAt Δ i)).subst
            ((collapseSubst P ev g.val g.isLt.le).liftN k)).map stepSig := by
        rw [← teleAt_map_zc]
        unfold collapseTele
        rw [teleAt_substN, axMapCtx_teleAt]
      have hAt₂ : teleAt (extMapCtx P b syn bev Δ) i = extMap P b syn bev (teleAt Δ i) := by
        unfold extMapCtx
        rw [axMapCtx_teleAt]; rfl
      rw [hAt₁, hAt₂, hTakeCol k (Nat.le_of_succ_le hk)]
      have hiArgs : k < (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).length := by
        rw [hArgsLen]; exact hk
      let tA : OpenTerm := ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩)[k]'hiArgs).2
      have htA_cl : (OpenTerm.close bev.priv tA).ClosedAt 0 :=
        openTerm_close_closedAt bev.priv (hArgsCl _ (List.getElem_mem hiArgs))
      have htA_avP : tA.AvoidsPriv bev.priv := hArgsAv _ (List.getElem_mem hiArgs)
      have ⟨htA_men, htA_indep⟩ := openTerm_fieldWalk_avoid_indep hWalk.1 _ (List.getElem_mem hiArgs)
      have htA_av := avoidsPriv_close_avoidsNames P b syn bev tA htA_avP htA_men
      have hNdK : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
          ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst).Nodup := by
        have hNdFull := hWalk.2.2.1
        have hsub : (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
            ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst).Sublist
            (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
              (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst) :=
          List.Sublist.append (List.Sublist.refl _) ((List.take_sublist k _).map _)
        exact hNdFull.sublist hsub
      have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay (j := j) (cExp := cExp) g.val g.isLt.le k
        (((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst)
        tA hNdK htA_indep
      have hΔK_wf := teleWF_teleTake hΔ k (Nat.le_of_succ_le hk)
      obtain ⟨uA, huA⟩ := teleWF_teleAt hΔ i
      -- contexts
      have hcolWF := collapse_teleWF P ev g.val g.isLt.le hΔK_wf
      have hcolMap : TeleWFR E₁ .noRec (fun _ => True) ((ordCtx P ev g.val g.isLt.le).map stepSig)
          ((collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map stepSig) :=
        TeleWFR.map (K₂ := .noRec) preStep hMaps hcolWF
      have hΓ : E₁[Γ_F ++ Ctx.substN σ₁ k
          ((collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map stepSig)] ⊢[.noRec] ok :=
        (TeleWFR.substitution hσ hcolMap).appendCtxWF hΓF
      have hσc := SubstWFR.liftN hcolMap hσ
      have hextWF := extMap_teleWF P b syn bev hlay hΔK_wf
      have hρ₀ := SubstWFR.liftN hextWF hStage
      have hCE : Layered.Check.CtxEquivNoRec P.E I
          (Γ_F ++ Ctx.substN σ₂ k (extMapCtx P b syn bev (teleTake Δ k (Nat.le_of_succ_le hk))))
          (Γ_F ++ Ctx.substN σ₁ k
            ((collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map stepSig)) := by
        have h1 := Layered.Check.TeleEquivNoRec.toCtxEquiv (Layered.Check.CtxEquivNoRec.of_teleWF hΓF_tele) ihk
        rw [hTakeCol, hTakeExt] at h1
        exact ctxEquivNoRec_symm h1
      have hρ : E₁[Γ_F ++ Ctx.substN σ₁ k
          ((collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map stepSig)] ⊢[.noRec]
          σ₂.liftN k ⊣ extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
            teleTake ev.Φ g.val g.isLt.le ++ teleTake Δ k (Nat.le_of_succ_le hk)) := by
        have h1 := SubstWFR.comp hρ₀ hCE.substId
        have hid : Subst.comp (σ₂.liftN k) Subst.id = σ₂.liftN k := funext fun v => Expr.subst_id _
        rw [hid] at h1
        unfold extMapCtx
        rw [axMapCtx_append]
        exact h1
      have hσc' : E₁[Γ_F ++ Ctx.substN σ₁ k
          ((collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map stepSig)] ⊢[.noRec]
          σ₁.liftN k ⊣ (ordCtx P ev g.val g.isLt.le ++
            collapseTele P ev g.val g.isLt.le (teleTake Δ k (Nat.le_of_succ_le hk))).map (.step .refl) := by
        rw [Ctx.map_append]; exact hσc
      have hclean := clean_extMap_eq_collapse_at P b syn bev hlay (j := j) (c := cExp) g.val g.isLt.le
        (d := 0) (k := k) (Δ := teleTake Δ k (Nat.le_of_succ_le hk))
        (ρ_exp := σ₂.liftN k) (σ_col := σ₁.liftN k)
        (φ₁ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
          ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst) (bev.fe.np + g.val + k))
        (φ₂ := ordLocalMap ev g.val g.isLt.le k (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
          ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).take k).map Prod.fst))
        (t := OpenTerm.close bev.priv tA) (e := teleAt Δ i) (T := .sort uA)
        hΓ hΔK_wf hρ hσc'
        (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
        htA_cl hFrCol
        (fun x v₁ v₂ h1 h2 => Or.inl (by
          have hv := hPhiEq x v₁ v₂ h1 h2
          change (σ₂.liftN k v₁) = (σ₁.liftN k v₂)
          have e1 : σ₂.liftN k v₁ = (Expr.var v₁).subst (σ₂.liftN k) := rfl
          rw [e1, hv, subst_liftN_comp_zc]
          congr 1
          funext w
          exact hag w))
        htA_av (hArgsRd i hiArgs) huA
      exact .single ⟨_, hclean.symm⟩
  have hfin := key arity le_rfl
  rwa [teleTake_full, teleTake_full] at hfin

/-! ### 5. Index agreement along a convertible prefix -/

/-- `Ctx.get` of an appended telescope at a position in the suffix. -/
theorem ctx_get_append_natAdd_zc {ζ : Sigs} {ℓ a m : Nat} (Θ : Ctx ζ ℓ 0 a) (Δ : Ctx ζ ℓ a (a + m))
    (j : Fin m) :
    (Θ ++ Δ).get (Fin.natAdd a j) = (Δ.proj j).rename (Fin.castLE (by omega)) := by
  rw [Ctx.get_eq_entry_rename _ _ (a + j.val) (by omega) (by simp),
    Ctx.entry_append_right _ _ _ (Nat.le_add_right a j.val), Ctx.proj_eq_entry]

/-- Indices that agree, each at the index type of its own prefix in the second tuple, agree at
the index types of the first tuple (`TeleIdxEqNoRec`), by substitution congruence along the
already-agreeing prefix. -/
theorem teleIdxEqNoRec_of_conv_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n ℓ₀ a : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Θ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ 0 a} {ls : Fin ℓ₀ → Level ℓ}
    {ps : Fin a → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : (E₀.snoc (.inductive I))[Γ] ⊢[.noRec] ps ⊣ Θ{ls}) :
    ∀ {m : Nat} (Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₀ a (a + m)),
      TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True) .nil (Θ ++ Δ) →
      ∀ (is₁ is₂ : Fin m → Expr (ζ₀.snoc (.inductive ι)) ℓ n),
        (∀ i : Fin m, DefeqNoRec E₀ I Γ (is₁ i) (is₂ i)
          (((Δ.proj i){ls}).subst (Fin.append ps fun prev => is₂ (prev.castLE i.isLt.le)))) →
        TeleIdxEqNoRec E₀ I Γ Δ ls ps is₁ is₂ := by
  intro m Δ
  induction Δ using Tele.addInduction with
  | nil => intro _ _ _ _ i; exact i.elim0
  | snoc m Δ' A ih =>
    intro hΘΔ is₁ is₂ h
    have .snoc hΘΔ' hA := hΘΔ
    obtain ⟨u, _, hA⟩ := hA
    have ih' := ih hΘΔ' (fun j => is₁ j.castSucc) (fun j => is₂ j.castSucc) (fun j => by
      have hj := h j.castSucc
      simp only [Ctx.proj_castSucc] at hj
      exact hj)
    intro i
    cases i using Fin.lastCases with
    | cast j =>
      have hj := ih' j
      simp only [Ctx.proj_castSucc]
      exact hj
    | last =>
      have hl := h (Fin.last m)
      simp only [Ctx.proj_last] at hl ⊢
      have hσ : SubstEqR (E₀.snoc (.inductive I)) .noRec ((Θ ++ Δ'){ls}) Γ
          (Fin.append ps fun prev => is₁ (prev.castLE (Fin.last m).isLt.le))
          (Fin.append ps fun prev => is₂ (prev.castLE (Fin.last m).isLt.le)) := by
        intro v
        cases v using Fin.addCases with
        | left p =>
          simp only [Fin.append_left]
          have hp := hps p
          have e1 : ((Θ ++ Δ'){ls}).get (Fin.castAdd m p) = ((Θ{ls}).get p).rename (Fin.castAdd m) := by
            rw [Ctx.instL_append, Ctx.get_eq_entry_rename (Θ{ls} ++ Δ'{ls}) (Fin.castAdd m p) p.val (by omega) rfl,
              Ctx.get_eq_entry_rename (Θ{ls}) p p.val p.isLt rfl, Ctx.entry_append_left _ _ _ p.isLt, Expr.rename_rename]
            rfl
          rw [e1, Expr.rename_subst]
          have e2 : Subst.precomp (Fin.append ps fun prev => is₁ (prev.castLE (Fin.last m).isLt.le))
              (Fin.castAdd m) = ps := funext fun w => by
            change Fin.append ps _ (Fin.castAdd m w) = ps w
            exact Fin.append_left _ _ _
          convert hp using 2
          exact e2
        | right j =>
          simp only [Fin.append_right]
          have hj := ih' j
          have e1 : ((Θ ++ Δ'){ls}).get (Fin.natAdd a j) = ((Ctx.proj j Δ'){ls}).rename (Fin.castLE (by omega)) := by
            rw [← Ctx.get_instL, ctx_get_append_natAdd_zc, Expr.instL_rename]
          rw [e1, Expr.rename_subst]
          have e2 : Subst.precomp (Fin.append ps fun prev => is₁ (prev.castLE (Fin.last m).isLt.le))
              (Fin.castLE (by omega) : Fin (a + j.val) → Fin (a + m)) =
              Fin.append ps fun prev => is₁ ((prev.castLE j.isLt.le).castSucc) := by
            funext w
            cases w using Fin.addCases with
            | left q => simp [Subst.precomp]
            | right q =>
              simp only [Subst.precomp, Fin.append_right]
              have hw : (Fin.castLE (by omega) (Fin.natAdd a q) : Fin (a + m)) = Fin.natAdd a (q.castLE j.isLt.le) :=
                Fin.ext rfl
              rw [hw, Fin.append_right]
              rfl
          convert hj using 2
          all_goals first | exact Fin.ext rfl | exact e2
      have hΓ₁ : (E₀.snoc (.inductive I))[(Θ ++ Δ'){ls}] ⊢[.noRec] ok := by
        have h1 := (TeleWFR.instLevel (Q := fun _ => True) ls (fun _ => trivial)
          (show TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True) .nil (Θ ++ Δ') from hΘΔ')).appendCtxWF .nil
        simpa [Tele.nil_append] using h1
      have hT := TypeEqR.substitution_congr (HeadRuleSet.noRec_quotRegular) hΓ₁ hσ
        (.single ⟨u{ls}, by
          have h := hA.instLevel ls
          simp only [Tele.nil_append] at h
          exact h⟩)
      exact (Layered.Check.typeEqNoRec_symm hT).conv hl

theorem aux_exit_idx_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (g : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf)
    (hrec : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).isRec g = true)
    (r_ord : Ren (bev.fe.np + ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
        (g).val).length)
      (bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
        ((blockSig P b syn bev).auxCtors a c).ctorNrecFields))
    (hσ : (P.E.snoc (.inductive (blockOf P b syn bev)))[(blockOf P b syn bev).params.map
        (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c] ⊢[.noRec]
      (fun v => .var (r_ord v)) ⊣
      (ordCtx P (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
        (g).val
        (g).isLt.le).map
        (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl))
    (hag : ∀ v, ((toPubPrefix (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
          (g).val
          (g).isLt.le v).subst
          (fun w => (.var (auxToPosRen
            (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq
              (g).isLt
              (bev.dims_aux_nf a c)))
            (Nat.add_assoc _ _ _).symm ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c) w) :
              Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _))) =
        .var (r_ord v)) :
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let ρ_g : Ren (bev.fe.np + g.val)
        (bev.fe.np + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
          ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) :=
      auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (Nat.add_assoc _ _ _).symm ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c)
    ∀ i : Fin (bev.fe.nidx ((ev.recExitAux g hrec).target)),
      ∃ T, DefeqNoRec P.E (blockOf P b syn bev)
        ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
          (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c ++
          Ctx.substN (fun v => .var (r_ord v)) ((ev.recExitAux g hrec).arity)
            ((collapseTele P ev g.val g.isLt.le ((ev.recExitAux g hrec).tele)).map
              (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)))
        ((extMap P b syn bev ((ev.recExitAux g hrec).idx i)).subst
          (Subst.liftN (fun v => .var (ρ_g v)) ((ev.recExitAux g hrec).arity)))
        ((((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) ((ev.recExitAux g hrec).idx i)).subst
            ((collapseSubst P ev g.val g.isLt.le).liftN ((ev.recExitAux g hrec).arity))).map
            (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)).subst
          (Subst.liftN (fun v => .var (r_ord v)) ((ev.recExitAux g hrec).arity)))
        T := by
  intro ev ρ_g i
  let I := blockOf P b syn bev
  let E₁ := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let preStep : P.E.as ⟶ E₁.as := Env.Prefix.step .refl
  have hMaps : HeadRuleSet.MapsTo preStep.sigs .all (HeadRuleSet.noRec (ζ₀ := P.ζ) (ι := blockSig P b syn bev)) :=
    fun _ _ _ => trivial
  let Γ_F := I.params.map stepSig ++ E₁.allFieldTele .here Level.param .var (.inr a) c
  let j := Fin.natAdd b.types.length a
  let cExp := c.cast (bev.dims_aux_ctors a)
  let arity := (ev.recExitAux g hrec).arity
  let t' := (ev.recExitAux g hrec).target
  let Δ := (ev.recExitAux g hrec).tele
  let σ₁ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _ _ := fun v => .var (r_ord v)
  let σ₂ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _ _ := fun v => .var (ρ_g v)
  have hΓF : E₁[Γ_F] ⊢[.noRec] ok := auxField_ctxWF_noRec P b syn bev hlay a c
  have hΓF_tele : TeleWFR E₁ .noRec (fun _ => True) .nil Γ_F := by
    have hgo : ∀ {n : Nat} {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        E₁[Γ] ⊢[.noRec] ok → TeleWFR E₁ .noRec (fun _ => True) .nil Γ := by
      intro n Γ h
      induction Γ with
      | nil => exact .nil
      | snoc Γ' t ih =>
        cases h with
        | snoc h' ht =>
          obtain ⟨u, hu⟩ := ht
          exact .snoc (ih h') ⟨u, trivial, by simpa [Tele.nil_append] using hu⟩
    exact hgo hΓF
  have hrecG : ev.isRec g = true := hrec
  have ⟨hΔ, hconv⟩ := recExit_spec ev g hrecG
  obtain ⟨tSyn, idxSyn, hsRec, hArgsLen, htSynVal, hArgsRd, hIdxRd⟩ := recExit_reads_zc P b syn bev j cExp g hrec
  have hWalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j cExp
    ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have ⟨_, hTailCl⟩ := fieldWalk_closedAt P b syn hlay j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩
  have hTailAv := ((syn_ctor_avoidsPriv P b syn bev hlay j cExp).2.2.2 ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).2.1
  have hTailExit := hWalk.2.1; rw [hsRec] at hTailExit
  obtain ⟨hdTail, _, hTailSp, hIdxLen, hIdxClean⟩ := hTailExit
  have hStage := aux_stagePrefix_substWF P b syn bev hlay a c g
  have hTE := aux_exit_teleEquiv_zc P b syn bev hlay a c g hrec r_ord hσ hag
  -- contexts and substitutions
  have hcolWF := collapse_teleWF P ev g.val g.isLt.le hΔ
  have hcolMap : TeleWFR E₁ .noRec (fun _ => True) ((ordCtx P ev g.val g.isLt.le).map stepSig)
      ((collapseTele P ev g.val g.isLt.le Δ).map stepSig) :=
    TeleWFR.map (K₂ := .noRec) preStep hMaps hcolWF
  have hΓ : E₁[Γ_F ++ Ctx.substN σ₁ arity ((collapseTele P ev g.val g.isLt.le Δ).map stepSig)] ⊢[.noRec] ok :=
    (TeleWFR.substitution hσ hcolMap).appendCtxWF hΓF
  have hσc : E₁[Γ_F ++ Ctx.substN σ₁ arity ((collapseTele P ev g.val g.isLt.le Δ).map stepSig)] ⊢[.noRec]
      σ₁.liftN arity ⊣ (ordCtx P ev g.val g.isLt.le ++ collapseTele P ev g.val g.isLt.le Δ).map (.step .refl) := by
    rw [Ctx.map_append]; exact SubstWFR.liftN hcolMap hσ
  have hCE : Layered.Check.CtxEquivNoRec P.E I
      (Γ_F ++ Ctx.substN σ₂ arity (extMapCtx P b syn bev Δ))
      (Γ_F ++ Ctx.substN σ₁ arity ((collapseTele P ev g.val g.isLt.le Δ).map stepSig)) :=
    ctxEquivNoRec_symm (Layered.Check.TeleEquivNoRec.toCtxEquiv (Layered.Check.CtxEquivNoRec.of_teleWF hΓF_tele) hTE)
  have hρ : E₁[Γ_F ++ Ctx.substN σ₁ arity ((collapseTele P ev g.val g.isLt.le Δ).map stepSig)] ⊢[.noRec]
      σ₂.liftN arity ⊣ extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le ++ Δ) := by
    unfold extMapCtx
    rw [axMapCtx_append]
    intro v
    exact Layered.Check.defeqNoRec_ctxEquiv hCE (SubstWFR.liftN (extMap_teleWF P b syn bev hlay hΔ) hStage v)
  -- index syntax
  have hiLen : i.val < idxSyn.length := by
    have h1 := i.isLt; have h2 := bev.dims_idx t'
    have h3 : idxSyn.length = syn.arity t'.val := by
      cases tSyn with
      | inl s₀ =>
        have hv : s₀.val = t'.val := htSynVal
        rw [← hv]; exact hIdxLen
      | inr a₀ =>
        have hv : b.types.length + a₀.val = t'.val := htSynVal
        rw [← hv]; exact hIdxLen
    rw [h3, ← h2]; exact h1
  let tI : OpenTerm := idxSyn[i.val]'hiLen
  have hSubArg : tI ∈ (syn.tails j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).spine.2 := by
    rw [hTailSp]; exact List.mem_append_right _ (List.getElem_mem hiLen)
  have htI_cl : (OpenTerm.close bev.priv tI).ClosedAt 0 :=
    openTerm_close_closedAt bev.priv ((openTerm_closedAt_spine hTailCl).2 tI hSubArg)
  have htI_avP : tI.AvoidsPriv bev.priv := (avoidsPriv_spine hTailAv).2 tI hSubArg
  have ⟨htI_men, htI_indep⟩ := hIdxClean tI (List.getElem_mem hiLen)
  have htI_av := avoidsPriv_close_avoidsNames P b syn bev tI htI_avP htI_men
  have ⟨hFrCol, hPhiEq⟩ := ordLocalMap_spec P b syn bev hlay (j := j) (cExp := cExp) g.val g.isLt.le arity
    ((syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst)
    tI hWalk.2.2.1 htI_indep
  -- expanded typing of the index
  have hΓΔ_exp_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le ++ Δ] ⊢ ok :=
    (bev.fe.exp_to_tele_teleWF hΔ).appendCtxWF (bev.fe.exp_to_tele_ctxWF (ev.ctxWF_prefix g.val g.isLt.le))
  have ⟨uBody, hBody⟩ := pi_body_sort (bev.fe.exp_to_tele hconv.right)
  have ⟨hArgs_tele, _⟩ := famAx_apps_inv P.wf bev.fe hΓΔ_exp_wf t'
    (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) ((ev.recExitAux g hrec).idx) hBody
  have hiExpTy := bev.fe.tele_to_exp (hArgs_tele (Fin.natAdd bev.fe.np i))
  simp only [Fin.append_right] at hiExpTy
  have hclean := clean_extMap_eq_collapse_at P b syn bev hlay (j := j) (c := cExp) g.val g.isLt.le
    (d := 0) (k := arity) (Δ := Δ)
    (ρ_exp := σ₂.liftN arity) (σ_col := σ₁.liftN arity)
    (φ₁ := localMapT (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst) (bev.fe.np + g.val + arity))
    (φ₂ := ordLocalMap ev g.val g.isLt.le arity (syn.P.map Prod.fst ++ ((syn.fields j cExp).take g.val).map Prod.fst ++
      (syn.args j cExp ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩).map Prod.fst))
    (t := OpenTerm.close bev.priv tI) (e := (ev.recExitAux g hrec).idx i)
    hΓ hΔ hρ hσc
    (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    htI_cl hFrCol
    (fun x v₁ v₂ h1 h2 => Or.inl (by
      have hv := hPhiEq x v₁ v₂ h1 h2
      change (σ₂.liftN arity v₁) = (σ₁.liftN arity v₂)
      have e1 : σ₂.liftN arity v₁ = (Expr.var v₁).subst (σ₂.liftN arity) := rfl
      rw [e1, hv, subst_liftN_comp_zc]
      congr 1
      funext w
      exact hag w))
    htI_av (hIdxRd i hiLen) hiExpTy
  exact ⟨_, hclean⟩

/-! ### 6. `zero_ihChild` -/


theorem ctx_renameN_map_zc {ζ ζ' : Sigs} {ℓ m n : Nat} (f : ζ ⟶ ζ') (ρ : Ren m n) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)),
      Ctx.map f (Ctx.renameN ρ Δ) = Ctx.renameN ρ (Ctx.map f Δ) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k' Δ' t ih =>
    change (Ctx.map f (Ctx.renameN ρ Δ')).snoc ((t.rename (ρ.liftN k')).map f) =
      (Ctx.renameN ρ (Ctx.map f Δ')).snoc ((t.map f).rename (ρ.liftN k'))
    rw [ih, Expr.map_rename]

theorem ctx_renameN_renameN_zc {ζ : Sigs} {ℓ m n p : Nat} (ρ₁ : Ren m n) (ρ₂ : Ren n p) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)),
      Ctx.renameN ρ₂ (Ctx.renameN ρ₁ Δ) = Ctx.renameN (fun v => ρ₂ (ρ₁ v)) Δ := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k' Δ' t ih =>
    change (Ctx.renameN ρ₂ (Ctx.renameN ρ₁ Δ')).snoc ((t.rename (ρ₁.liftN k')).rename (ρ₂.liftN k')) =
      (Ctx.renameN (fun v => ρ₂ (ρ₁ v)) Δ').snoc (t.rename (Ren.liftN (fun v => ρ₂ (ρ₁ v)) k'))
    rw [ih, Expr.rename_rename]
    congr 1
    exact congrArg t.rename (Ren.liftN_comp ρ₂ ρ₁ k').symm

theorem teleEqNoRec_of_teleEquiv_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} :
    ∀ {m : Nat} {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m},
      Layered.Check.TeleEquivNoRec E₀ I Γ Δ₁ Δ₂ → TeleEqNoRec E₀ I Γ Δ₁ Δ₂ := by
  intro m Δ₁ Δ₂ h
  induction h with
  | nil => exact .nil
  | snoc _ hAB ih => exact .snoc ih hAB

theorem teleEqNoRec_castEnd_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n m₁ m₂ : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m₁} (h₁ h₂ : m₁ = m₂)
    (h : Layered.Check.TeleEquivNoRec E₀ I Γ Δ₁ Δ₂) :
    TeleEqNoRec E₀ I Γ (Δ₁.castEnd h₁) (Δ₂.castEnd h₂) := by
  subst h₁
  exact teleEqNoRec_of_teleEquiv_zc h


theorem tele_le_zc {T : Nat → Type _} {a : Nat} : ∀ {b : Nat}, Tele T a b → a ≤ b
  | _, .nil => Nat.le_refl _
  | _, .snoc Δ _ => Nat.le_succ_of_le (tele_le_zc Δ)

theorem substWF_castLE_append_zc {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
    {Γ₀ : Ctx ζ ℓ 0 n} : ∀ {m : Nat} (Δ : Ctx ζ ℓ n m), E[Γ₀ ++ Δ] ⊢[K] ok →
      E[Γ₀ ++ Δ] ⊢[K] (fun p : Var n => .var (Fin.castLE (tele_le_zc Δ) p)) ⊣ Γ₀
  | _, .nil, hΓ => SubstWFR.id hΓ
  | _, .snoc Δ t, hΓ => by
    have .snoc hΓ' _ := hΓ
    exact SubstWFR.comp (substWF_castLE_append_zc Δ hΓ') (SubstWFR.wk t hΓ')

theorem teleWF_of_teleEqNoRec_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} :
    ∀ {m : Nat} {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m},
      TeleEqNoRec E₀ I Γ Δ₁ Δ₂ → TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True) Γ Δ₁ := by
  intro m Δ₁ Δ₂ h
  induction h with
  | nil => exact .nil
  | snoc _ hAB ih =>
    obtain ⟨u, hu⟩ := Layered.Check.typeEqNoRec_left_isType hAB
    exact .snoc ih ⟨u, trivial, hu⟩

theorem teleEquiv_of_teleEqNoRec_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} :
    ∀ {m : Nat} {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m},
      TeleEqNoRec E₀ I Γ Δ₁ Δ₂ → Layered.Check.TeleEquivNoRec E₀ I Γ Δ₁ Δ₂ := by
  intro m Δ₁ Δ₂ h
  induction h with
  | nil => exact .nil
  | snoc _ hAB ih => exact .snoc ih hAB


theorem defeqNoRec_castEnd_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n} :
    ∀ {k₁ k₂ : Nat} (h : k₁ = k₂) (Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n k₁)
      {e₁ e₂ T : Expr (ζ₀.snoc (.inductive ι)) ℓ k₁},
      DefeqNoRec E₀ I (Γ ++ Δ) e₁ e₂ T →
      DefeqNoRec E₀ I (Γ ++ Δ.castEnd h) (e₁.rename (Fin.cast h)) (e₂.rename (Fin.cast h))
        (T.rename (Fin.cast h)) := by
  intro k₁ k₂ h
  subst h
  intro Δ e₁ e₂ T hd
  have hid : ∀ e : Expr (ζ₀.snoc (.inductive ι)) ℓ k₁, e.rename (Fin.cast rfl) = e := fun e => Expr.rename_id e
  rw [hid, hid, hid, Tele.castEnd_rfl]
  exact hd


theorem ren_liftN_val_zc {m n : Nat} (ρ : Ren m n) :
    ∀ (k : Nat) (v : Fin (m + k)),
      ((ρ.liftN k) v).val = if h : v.val < m then (ρ ⟨v.val, h⟩).val else v.val - m + n
  | 0, v => by simp [Ren.liftN]
  | k + 1, v => by
    change ((ρ.liftN k).lift v).val = _
    unfold Ren.lift
    by_cases h1 : v.val < m + k
    · simp only [h1, ↓reduceDIte, Fin.val_castSucc]
      exact ren_liftN_val_zc ρ k ⟨v.val, h1⟩
    · have h2 : ¬ v.val < m := by omega
      simp only [h1, h2, ↓reduceDIte, Fin.val_last]
      omega


theorem ren_liftN_castAdd_zc {m n : Nat} (ρ : Ren m n) (k : Nat) (w : Fin m) :
    ρ.liftN k (Fin.castAdd k w) = Fin.castAdd k (ρ w) := by
  apply Fin.ext
  rw [ren_liftN_val_zc]
  simp [w.isLt]

theorem ren_liftN_natAdd_zc {m n : Nat} (ρ : Ren m n) (k : Nat) (w : Fin k) :
    ρ.liftN k (Fin.natAdd m w) = Fin.natAdd n w := by
  apply Fin.ext
  rw [ren_liftN_val_zc]
  simp
  omega


/-- Binder-wise convertibility composes: the second equivalence is moved along the first's prefix
contexts. -/
theorem teleEquiv_trans_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : Layered.Check.CtxEquivNoRec E₀ I Γ Γ) :
    ∀ {m : Nat} {Δ₁ Δ₂ Δ₃ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m},
      Layered.Check.TeleEquivNoRec E₀ I Γ Δ₁ Δ₂ → Layered.Check.TeleEquivNoRec E₀ I Γ Δ₂ Δ₃ →
      Layered.Check.TeleEquivNoRec E₀ I Γ Δ₁ Δ₃ := by
  intro m Δ₁ Δ₂ Δ₃ h₁₂ h₂₃
  induction h₁₂ with
  | nil => cases h₂₃; exact .nil
  | @snoc m Δ₁' Δ₂' A B h₁₂' hAB ih =>
    cases h₂₃ with
    | snoc h₂₃' hBC =>
      have hCE : Layered.Check.CtxEquivNoRec E₀ I (Γ ++ Δ₂') (Γ ++ Δ₁') :=
        ctxEquivNoRec_symm (Layered.Check.TeleEquivNoRec.toCtxEquiv hΓ h₁₂')
      exact .snoc (ih h₂₃') (Layered.Check.typeEqNoRec_trans hAB (Layered.Check.typeEqNoRec_ctxEquiv hCE hBC))

/-- The IH telescope of slot `f` of `blockOf`'s auxiliary constructor, at any written field `G`
equal to `ev.recFields[f]`. -/
theorem ihTele_at_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (G : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf)
    (hG : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).isRec G = true)
    (hGf : G = (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[f]) :
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    ∀ h, (((blockOf P b syn bev).auxSorts a).ctors c).ihTele f =
      (Ctx.substN (fun v => .var (auxToPosRen
          (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq G.isLt (bev.dims_aux_nf a c)))
          (Nat.add_assoc _ _ _).symm ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c) v))
        (ev.recExitAux G hG).arity (extMapCtx P b syn bev (ev.recExitAux G hG).tele)).castEnd h := by
  intro ev h
  subst hGf
  rw [ctx_substN_toSubst_eq_renameN_zc]
  rfl

/-- The IH indices of slot `f` of `blockOf`'s auxiliary constructor, at any written field `G`
equal to `ev.recFields[f]`. -/
theorem ihIndices_at_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (G : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf)
    (hG : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).isRec G = true)
    (hGf : G = (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[f]) :
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    ∀ (h₁ : bev.fe.np + (bev.entry a).J.allCtorNfields (.inl (bev.entry a).sort) c +
          (bev.entry a).J.allCtorNrecFields (.inl (bev.entry a).sort) c + (ev.recExitAux G hG).arity =
        (blockSig P b syn bev).nparams + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
          ((blockSig P b syn bev).auxCtors a c).ctorNrecFields + ((blockSig P b syn bev).auxCtors a c).ihArity f)
      (h₂ : (blockSig P b syn bev).allNindices (((blockSig P b syn bev).auxCtors a c).ihTarget f) =
        bev.fe.nidx (ev.recExitAux G hG).target)
      (i : Fin ((blockSig P b syn bev).allNindices (((blockSig P b syn bev).auxCtors a c).ihTarget f))),
      (((blockOf P b syn bev).auxSorts a).ctors c).ihIndices f i =
        ((extMap P b syn bev ((ev.recExitAux G hG).idx (i.cast h₂))).subst
          (Subst.liftN (fun v => .var (auxToPosRen
            (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq G.isLt (bev.dims_aux_nf a c)))
            (Nat.add_assoc _ _ _).symm ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c) v))
            (ev.recExitAux G hG).arity)).rename (Fin.cast h₁) := by
  intro ev h₁ h₂ i
  subst hGf
  rw [Subst.liftN_vars, Expr.subst_vars, Expr.rename_rename]
  rfl

/-- Per-index conversions at the block's own index types (`allIndexType`, the shape of
`AuxCtorWF.ihIndices`) give `NestedTarget.IdxEqNoRec` at the corresponding container target. -/
theorem idxEqNoRec_of_anchor_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n : Nat} (hn : (blockSig P b syn bev).nparams ≤ n)
    (Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n)
    (hps : (P.E.snoc (.inductive (blockOf P b syn bev)))[Γ] ⊢[.noRec]
      (fun p : Fin (blockSig P b syn bev).nparams => .var ⟨p.val, by omega⟩) ⊣
      (blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl))
    (T : (blockSig P b syn bev).SortIdx)
    (tgt : Sum (Fin (blockSig P b syn bev).nsorts) (Fin syn.registry.length))
    (htgt : (∀ s', T = .inl s' → tgt = .inl s') ∧ (∀ a', T = .inr a' → tgt = .inr a'))
    (is₁ is₂ : Fin (NestedTarget.nindices (nestedStates P b syn bev) tgt) →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n)
    (hidx : NestedTarget.nindices (nestedStates P b syn bev) tgt = (blockSig P b syn bev).allNindices T)
    (h : ∀ i, DefeqNoRec P.E (blockOf P b syn bev) Γ (is₁ i) (is₂ i)
      ((P.E.snoc (.inductive (blockOf P b syn bev))).allIndexType .here Level.param T
        (fun p => .var ⟨p.val, by omega⟩) (fun j => is₂ (j.cast hidx.symm)) (i.cast hidx))) :
    NestedTarget.IdxEqNoRec (nestedStates P b syn bev) hn Γ tgt is₁ is₂ := by
  have hIwf := blockOf_wf P b syn bev hlay
  cases T with
  | inl s' =>
    obtain rfl := htgt.1 s' rfl
    have hΔ₁ : TeleWFR (P.E.snoc (.inductive (blockOf P b syn bev))) .noRec (fun _ => True) .nil
        ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)) :=
      TeleWFR.map (Env.Prefix.step .refl) (fun _ _ _ => trivial) hIwf.params
    have hΔ₂ : TeleWFR (P.E.snoc (.inductive (blockOf P b syn bev))) .noRec (fun _ => True)
        ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl))
        (((blockOf P b syn bev).indices s').map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)) :=
      TeleWFR.map (Env.Prefix.step .refl) (fun _ _ _ => trivial) (hIwf.indices s')
    refine teleIdxEqNoRec_of_conv_zc (ls := Level.param) ?_ _ (hΔ₁.append (by rw [Tele.nil_append]; exact hΔ₂)) is₁ is₂ ?_
    · intro p
      have hp := hps p
      simpa using hp
    · intro i
      have hi := h i
      exact hi
  | inr a' =>
    obtain rfl := htgt.2 a' rfl
    have hB := inductiveWF_stage P.wf hIwf (Or.inl rfl) (Head.there (nestedStates P b syn bev a').head)
    have hblk : ((P.E.snoc (.inductive (blockOf P b syn bev))).get (.there (nestedStates P b syn bev a').head)).block =
        (P.E.get (nestedStates P b syn bev a').head).block.map (.step .refl) := Entry.block_map _ _
    have hP := hB.params
    have hX := hB.indices (nestedStates P b syn bev a').sort
    rw [hblk] at hP hX
    refine teleIdxEqNoRec_of_conv_zc ?_ _ (hP.append (by rw [Tele.nil_append]; exact hX)) is₁ is₂ ?_
    · intro q
      have hq := (nestedStates_paramsTyping P b syn bev a' q).substitution hps
      have ht : ((nestedStates P b syn bev a').params q).subst
          (fun p : Fin (blockSig P b syn bev).nparams =>
            (Expr.var ⟨p.val, by omega⟩ : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n)) =
          ((nestedStates P b syn bev a').params q).rename (Fin.castLE hn) := Expr.subst_vars _ _
      have hty : ((((P.E.snoc (.inductive (blockOf P b syn bev))).get (.there (nestedStates P b syn bev a').head)).block.paramType
            (nestedStates P b syn bev a').levels (nestedStates P b syn bev a').params q).subst
            (fun p : Fin (blockSig P b syn bev).nparams =>
              (Expr.var ⟨p.val, by omega⟩ : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n))) =
          ((((P.E.get (nestedStates P b syn bev a').head).block.map (.step .refl)).params{(nestedStates P b syn bev a').levels}).get q).subst
            (fun q => ((nestedStates P b syn bev a').params q).rename (Fin.castLE hn)) := by
        rw [hblk, ← Inductive.paramType_eq_get_subst, Expr.subst_subst, Ctx.get_instL]
        congr 1; funext x; exact Expr.subst_vars _ _
      rw [ht, hty] at hq
      exact hq
    · intro i
      have hi := h i
      have e_ls : ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.auxLevels a' Level.param =
          (nestedStates P b syn bev a').levels := funext fun l => Level.inst_id _
      have e_ps : ((P.E.snoc (.inductive (blockOf P b syn bev))).get .here).block.auxParams .here a' Level.param
          (fun p => .var ⟨p.val, by omega⟩) =
          fun q => ((nestedStates P b syn bev a').params q).rename (Fin.castLE hn) := funext fun q =>
        (Layered.Check.auxParams_here_var P.E (blockOf P b syn bev) a' Level.param _ q).trans
          (by rw [Expr.instL_param, Expr.subst_vars]; rfl)
      simp only [Env.allIndexType] at hi
      rw [e_ls, e_ps] at hi
      simp only [Entry.block, Inductive.indexType] at hi
      convert hi using 3
      all_goals (try rfl)
      apply heq_of_eq; congr 1
      change Ctx.proj _ _ = Ctx.proj _ (((P.E.snoc (.inductive (blockOf P b syn bev))).get
        (.there (nestedStates P b syn bev a').head)).block.indices (nestedStates P b syn bev a').sort)
      rw [hblk]
      rfl

private theorem ctorEv_recExit_eq_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (g : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf)
    (f : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (hgf : g = (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[f])
    (hrec : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).isRec g = true)
    {arity Δ_ev t' κ hΔwf hconv}
    (he : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).exit g =
      .recursive arity Δ_ev t' κ hΔwf hconv) :
    (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recExitAux g hrec = ⟨arity, t', Δ_ev, κ⟩ ∧
    (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recArity f = arity ∧
    (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin f = t' := by
  let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
  have hAux : ev.recExitAux g hrec = ⟨arity, t', Δ_ev, κ⟩ := by
    unfold CtorEv.recExitAux
    split
    · rename_i hE; rw [he] at hE; cases hE
    · rename_i hE; rw [he] at hE; cases hE; rfl
  have hAtA : ∀ (G : Fin ev.nf) (hG : ev.isRec G = true), G = ev.recFields[f] →
      (ev.recExitAux G hG).arity = ev.recArity f := by
    intro G hG h; subst h; rfl
  have hAtT : ∀ (G : Fin ev.nf) (hG : ev.isRec G = true), G = ev.recFields[f] →
      (ev.recExitAux G hG).target = ev.recTargetFin f := by
    intro G hG h; subst h; rfl
  exact ⟨hAux, by rw [← hAtA g hrec hgf, hAux], by rw [← hAtT g hrec hgf, hAux]⟩

private theorem ord_branch_subst_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (fd : Fin ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (hbase : (blockSig P b syn bev).nparams + fd.val ≤
      (blockSig P b syn bev).nparams + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
        ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) :
    let I := blockOf P b syn bev
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let g := evPos bev a c fd
    let nF := (blockSig P b syn bev).nparams + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
      (P.E.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
    let hcut := ordCut_eq_evPos_cv bev a c fd
    let r_ord : Ren (bev.fe.np + (ev.ordBefore g.val).length) nF := fun v =>
      Fin.castLE hbase (ordToDefAuxRen hlay bev hprov a c fd.val (Nat.le_of_lt fd.isLt)
        (v.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hcut.symm)))
    (P.E.snoc (.inductive I))[Γ_F] ⊢[.noRec] (fun v => .var (r_ord v)) ⊣
      (ordCtx P ev g.val g.isLt.le).map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) := by
  intro I ev g nF Γ_F hcut r_ord
  have h1 := SubstWFR.comp (ordCtx_ren_wf_noRec hlay bev hprov a c fd.val (Nat.le_of_lt fd.isLt))
    (ctorOrdCtx_auxField_substWF P b syn bev hlay a c fd.val (Nat.le_of_lt fd.isLt) hbase)
  have key : ∀ (m : Nat) (hm : m ≤ ev.nf) (hmg : m = g.val)
      (w : Var (bev.fe.np + (ev.ordBefore m).length))
      (τ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length
        (bev.fe.np + (ev.ordBefore m).length) nF),
      (((ordCtx P ev m hm).map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)).get w).subst τ =
        (((ordCtx P ev g.val g.isLt.le).map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)).get
          (w.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hmg))).subst
          (fun u => τ (u.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hmg.symm))) := by
    intro m hm hmg; subst hmg; intro w τ; rfl
  intro v
  have hv := h1 (v.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hcut.symm))
  rw [key _ _ hcut] at hv
  exact hv

private theorem ord_branch_idx_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (fd : Fin ((nestedStates P b syn bev a).sig.ctors (nestedStates P b syn bev a).sort c).nfields)
    (f : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (tgt : Sum (Fin (blockSig P b syn bev).nsorts) (Fin syn.registry.length))
    (htgt : tgt = toSortIdx b.types.length syn.registry.length
      ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin f))
    (hgf : evPos bev a c fd = (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[f])
    (hrec : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).isRec (evPos bev a c fd) = true)
    (his : (nestedCtorValid hlay bev hprov a c).isChild fd = true)
    (arity : Nat)
    (Δ_ev : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length
      (bev.fe.np + (evPos bev a c fd).val) (bev.fe.np + (evPos bev a c fd).val + arity))
    (t' : Fin (b.types.length + syn.registry.length))
    (κ : Fin (bev.fe.nidx t') →
      Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length
        (bev.fe.np + (evPos bev a c fd).val + arity))
    (hΔwf) (hconv)
    (he : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).exit (evPos bev a c fd) =
      .recursive arity Δ_ev t' κ hΔwf hconv)
    (ha : ((nestedCtorValid hlay bev hprov a c).ordChild fd his).arity = arity)
    (htgtpf : ((nestedCtorValid hlay bev hprov a c).ordChild fd his).target = toSortIdx b.types.length syn.registry.length t')
    (hArF : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recArity f = arity)
    (hTgF : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin f = t')
    (hbase : (blockSig P b syn bev).nparams + fd.val ≤
      (blockSig P b syn bev).nparams + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
        ((blockSig P b syn bev).auxCtors a c).ctorNrecFields)
    (hTEq : TeleEqNoRec P.E (blockOf P b syn bev)
      ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c)
      ((Ctx.renameN (Fin.castLE hbase) (((nestedCtorValid hlay bev hprov a c).ordChild fd his).tele.map (.step .refl))).castEnd
        (by rw [ha.trans hArF.symm]))
      ((((blockOf P b syn bev).auxSorts a).ctors c).ihTele f))
    (hidxIh : NestedTarget.nindices (nestedStates P b syn bev) tgt =
      (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin f)))
    (i : Fin (NestedTarget.nindices (nestedStates P b syn bev) tgt)) :
    let I := blockOf P b syn bev
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let hc := nestedCtorValid hlay bev hprov a c
    let nF := (blockSig P b syn bev).nparams + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
      (P.E.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
    let Δ_pf : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length nF
        (nF + ev.recArity f) :=
      (Ctx.renameN (Fin.castLE hbase) ((hc.ordChild fd his).tele.map (.step .refl))).castEnd (by rw [ha.trans hArF.symm])
    DefeqNoRec P.E I (Γ_F ++ Δ_pf)
      ((((hc.ordChild fd his).indices (i.cast (show NestedTarget.nindices (nestedStates P b syn bev) tgt =
          NestedTarget.nindices (nestedStates P b syn bev) (hc.ordChild fd his).target by
            rw [htgtpf, htgt, hTgF]))).map (.step .refl)).rename
        (wkInsertCastRen hbase (ha.trans hArF.symm)))
      (((I.auxSorts a).ctors c).ihIndices f (i.cast hidxIh))
      ((P.E.snoc (.inductive I)).allIndexType .here Level.param
        (toSortIdx b.types.length syn.registry.length (ev.recTargetFin f))
        (fun p => .var ⟨p.val, by omega⟩)
        (fun j => ((I.auxSorts a).ctors c).ihIndices f ((j.cast hidxIh.symm).cast hidxIh))
        (i.cast hidxIh)) := by
  intro I ev hc nF Γ_F Δ_pf
  let g := evPos bev a c fd
  obtain ⟨_, _, htele, hidx⟩ := cert_child_data hlay bev hprov a c fd his arity Δ_ev t' κ hΔwf hconv he
  obtain ⟨hAux, _, _⟩ := ctorEv_recExit_eq_zc P b syn bev a c g f hgf hrec he
  have hcut := ordCut_eq_evPos_cv bev a c fd
  let r_ord : Ren (bev.fe.np + (ev.ordBefore g.val).length) nF := fun v =>
    Fin.castLE hbase (ordToDefAuxRen hlay bev hprov a c fd.val (Nat.le_of_lt fd.isLt)
      (v.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hcut.symm)))
  have hσ := ord_branch_subst_zc P b syn bev hlay hprov a c fd hbase
  have hag := toPubPrefix_auxToPos_zc hlay bev hprov a c fd hbase
  have hΓF := auxField_ctxWF_noRec P b syn bev hlay a c
  have hΓF_tele : TeleWFR (P.E.snoc (.inductive I)) .noRec (fun _ => True) .nil Γ_F := by
    have hgo : ∀ {n : Nat} {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n},
        (P.E.snoc (.inductive I))[Γ] ⊢[.noRec] ok → TeleWFR (P.E.snoc (.inductive I)) .noRec (fun _ => True) .nil Γ := by
      intro n Γ h
      induction Γ with
      | nil => exact .nil
      | snoc Γ' t ih =>
        cases h with
        | snoc h' ht =>
          obtain ⟨u, hu⟩ := ht
          exact .snoc (ih h') ⟨u, trivial, by simpa [Tele.nil_append] using hu⟩
    exact hgo hΓF
  have hok : (P.E.snoc (.inductive I))[Γ_F ++ Δ_pf] ⊢[.noRec] ok :=
    (teleWF_of_teleEqNoRec_zc hTEq).appendCtxWF hΓF
  have hA := (((blockOf_wf P b syn bev hlay).auxSorts a).ctors c).ihIndices f (i.cast hidxIh)
  have hCE : Layered.Check.CtxEquivNoRec P.E I (Γ_F ++ ((I.auxSorts a).ctors c).ihTele f) (Γ_F ++ Δ_pf) :=
    ctxEquivNoRec_symm (Layered.Check.TeleEquivNoRec.toCtxEquiv
      (Layered.Check.CtxEquivNoRec.of_teleWF hΓF_tele) (teleEquiv_of_teleEqNoRec_zc hTEq))
  have hA' := Layered.Check.defeqNoRec_ctxEquiv hCE hA
  have hcast : bev.fe.np + (bev.entry a).J.allCtorNfields (.inl (bev.entry a).sort) c +
        (bev.entry a).J.allCtorNrecFields (.inl (bev.entry a).sort) c +
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recExitAux g hrec).arity =
      nF + ((blockSig P b syn bev).auxCtors a c).ihArity f := by
    rw [hAux]; change _ + arity = _ + ev.recArity f; rw [hArF]
  have h₂ : (blockSig P b syn bev).allNindices (((blockSig P b syn bev).auxCtors a c).ihTarget f) =
      bev.fe.nidx ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recExitAux g hrec).target := by
    rw [hAux]
    change (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length (ev.recTargetFin f)) = _
    rw [hTgF]; exact blockSig_allNindices_toSortIdx P b syn bev t'
  have hcT : ∃ T', DefeqNoRec P.E I (Γ_F ++ Δ_pf) (((I.auxSorts a).ctors c).ihIndices f (i.cast hidxIh))
      ((((hc.ordChild fd his).indices (i.cast (show NestedTarget.nindices (nestedStates P b syn bev) tgt =
        NestedTarget.nindices (nestedStates P b syn bev) (hc.ordChild fd his).target by
          rw [htgtpf, htgt, hTgF]))).map (.step .refl)).rename
        (wkInsertCastRen hbase (ha.trans hArF.symm))) T' := by
    rw [ihIndices_at_zc P b syn bev a c f g hrec hgf hcast h₂]
    obtain ⟨T, hT⟩ := aux_exit_idx_zc P b syn bev hlay a c g hrec r_ord hσ hag ((i.cast hidxIh).cast h₂)
    dsimp only at hT
    revert hcast h₂ T
    rw [hAux]
    intro hcast h₂ T hT
    subst ha
    dsimp only at hT hcast ⊢
    have ht : (hc.ordChild fd his).tele = _ := htele
    simp only [Δ_pf]
    rw [ht, ctx_renameN_map_zc, ctx_renameN_map_zc, ctx_renameN_renameN_zc, ctx_renameN_renameN_zc]
    rw [ctx_substN_toSubst_eq_renameN_zc] at hT
    refine ⟨T.rename (Fin.cast hcast), ?_⟩
    convert defeqNoRec_castEnd_zc (Γ := Γ_F) hcast _ hT using 1
    have hti : ∀ i hi, (hc.ordChild fd his).indices i = _ := hidx
    rw [hti _ ((i.cast hidxIh).cast h₂).isLt]
    rw [Expr.map_rename, Expr.map_rename, Expr.rename_rename, Expr.rename_rename,
      Subst.liftN_vars, Expr.subst_vars, Expr.rename_rename]
    congr 1
    funext v
    apply Fin.ext
    cases v using Fin.addCases with
    | left w =>
      simp only [Ren.comp, wkInsertCastRen, Fin.val_cast, ren_liftN_castAdd_zc, r_ord, Fin.val_castLE,
        Fin.val_castAdd]
    | right w =>
      simp only [Ren.comp, wkInsertCastRen, Fin.val_cast, ren_liftN_natAdd_zc, Fin.val_natAdd]
      erw [ren_liftN_natAdd_zc]
      simp only [Fin.val_natAdd]
  obtain ⟨T', hcT⟩ := hcT
  have hr := retype_at P.wf (blockOf_wf P b syn bev hlay) (Or.inl rfl) hok hcT hA'
  exact DefeqR.symm hr

/-- The ordinary-child branch of `NestedIhChild`: the IH slot `f` sits at the positional
ordinary field `fd`. -/
theorem ord_branch_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (a' : Fin syn.registry.length) (ha' : a' = a)
    (c' : Fin ((nestedStates P b syn bev a').sig.nctors (nestedStates P b syn bev a').sort))
    (hc' : c'.val = c.val)
    (fd : Fin ((nestedStates P b syn bev a').sig.ctors (nestedStates P b syn bev a').sort c').nfields)
    (f : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (hfd : (evPos bev a c ⟨fd.val, by subst ha'; obtain rfl : c' = c := Fin.ext hc'; exact fd.isLt⟩).val =
      ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[f]).val)
    (tgt : Sum (Fin (blockSig P b syn bev).nsorts) (Fin syn.registry.length))
    (htgt : tgt = toSortIdx b.types.length syn.registry.length
      ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin f)) :
    let I := blockOf P b syn bev
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let hc := nestedCtorValid hlay bev hprov a' c'
    let nF := (blockSig P b syn bev).nparams + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
      (P.E.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
    ∃ (his : hc.isChild fd = true),
      let pf := hc.ordChild fd his
      pf.target = tgt ∧
      ∃ (harity : pf.arity = ev.recArity f),
        let hbase : (blockSig P b syn bev).nparams + fd.val ≤ nF := by
          subst ha'; obtain rfl : c' = c := Fin.ext hc'
          exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt fd.isLt) _) (Nat.le_add_right _ _)
        let Δ_pf : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length nF
            (nF + ev.recArity f) :=
          (Ctx.renameN (Fin.castLE hbase) (pf.tele.map (.step .refl))).castEnd (by rw [harity])
        TeleEqNoRec P.E I Γ_F Δ_pf (((I.auxSorts a).ctors c).ihTele f) ∧
        ∃ (hidxPf : NestedTarget.nindices (nestedStates P b syn bev) tgt =
              NestedTarget.nindices (nestedStates P b syn bev) pf.target)
          (hidxIh : NestedTarget.nindices (nestedStates P b syn bev) tgt =
              (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length (ev.recTargetFin f))),
          NestedTarget.IdxEqNoRec (nestedStates P b syn bev) (by omega) (Γ_F ++ Δ_pf) tgt
            (fun i => ((pf.indices (i.cast hidxPf)).map (.step .refl)).rename
              (wkInsertCastRen hbase harity))
            (fun i => ((I.auxSorts a).ctors c).ihIndices f (i.cast hidxIh)) := by
  intro I ev hc nF Γ_F
  subst a'
  have hcc : c' = c := Fin.ext hc'
  subst c'
  let g := evPos bev a c fd
  have hgf : g = ev.recFields[f] := Fin.ext hfd
  have hrec : ev.isRec g = true := by rw [hgf]; exact ev.recFields_get_isRec f
  obtain ⟨tSyn, idxSyn, hsRec, _, _, _, _⟩ :=
    recExit_reads_zc P b syn bev (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)) g hrec
  have his : hc.isChild fd = true := by
    change auxIsChild P b syn bev a c fd = true
    unfold auxIsChild
    rw [show wr bev a c fd = ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ from Fin.ext rfl, hsRec]
  refine ⟨his, ?_⟩
  cases he : ev.exit g with
  | ordinary O hO =>
    exfalso
    have : ev.isRec g = false := by simp [CtorEv.isRec, he]
    rw [hrec] at this; cases this
  | recursive arity Δ_ev t' κ hΔwf hconv =>
    obtain ⟨ha, htgtpf, htele, hidx⟩ := cert_child_data hlay bev hprov a c fd his arity Δ_ev t' κ hΔwf hconv he
    obtain ⟨hAux, hArF, hTgF⟩ := ctorEv_recExit_eq_zc P b syn bev a c g f hgf hrec he
    refine ⟨?_, ha.trans hArF.symm, ?_⟩
    · rw [htgtpf, htgt, hTgF]
    intro hbase Δ_pf
    have hcut := ordCut_eq_evPos_cv bev a c fd
    let r_ord : Ren (bev.fe.np + (ev.ordBefore g.val).length) nF := fun v =>
      Fin.castLE hbase (ordToDefAuxRen hlay bev hprov a c fd.val (Nat.le_of_lt fd.isLt)
        (v.cast (congrArg (fun m => bev.fe.np + (ev.ordBefore m).length) hcut.symm)))
    have hσ := ord_branch_subst_zc P b syn bev hlay hprov a c fd hbase
    have hag := toPubPrefix_auxToPos_zc hlay bev hprov a c fd hbase
    have hTE := aux_exit_teleEquiv_zc P b syn bev hlay a c g hrec r_ord hσ hag
    have hTEq : TeleEqNoRec P.E I Γ_F Δ_pf (((I.auxSorts a).ctors c).ihTele f) := by
      have hcast : bev.fe.np + (bev.entry a).J.allCtorNfields (.inl (bev.entry a).sort) c +
            (bev.entry a).J.allCtorNrecFields (.inl (bev.entry a).sort) c +
            ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recExitAux g hrec).arity =
          nF + ((blockSig P b syn bev).auxCtors a c).ihArity f := by
        rw [hAux]; change _ + arity = _ + ev.recArity f; rw [hArF]
      rw [ihTele_at_zc P b syn bev a c f g hrec hgf hcast]
      simp only [Δ_pf]
      dsimp only at hTE
      revert hcast
      rw [hAux] at hTE ⊢
      intro hcast
      subst ha
      have ht : (hc.ordChild fd his).tele = _ := htele
      rw [ht, ctx_renameN_map_zc, ctx_renameN_map_zc, ctx_renameN_renameN_zc, ctx_renameN_renameN_zc]
      rw [ctx_substN_toSubst_eq_renameN_zc] at hTE
      exact teleEqNoRec_castEnd_zc _ _ hTE
    refine ⟨hTEq, ?_⟩
    have hidxIh : NestedTarget.nindices (nestedStates P b syn bev) tgt =
        (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length (ev.recTargetFin f)) := by
      rw [htgt]
      rcases toSortIdx b.types.length syn.registry.length (ev.recTargetFin f) with s' | a'
      · rfl
      · exact ((blockOf P b syn bev).auxSorts a').nindices_eq
    refine ⟨by rw [htgtpf, htgt, hTgF], hidxIh, ?_⟩
    refine idxEqNoRec_of_anchor_zc P b syn bev hlay _ _ ?hps
      (toSortIdx b.types.length syn.registry.length (ev.recTargetFin f)) tgt
      ⟨fun s' h => by rw [htgt, h], fun a' h => by rw [htgt, h]⟩ _ _ hidxIh ?h
    case hps =>
      have hok : (P.E.snoc (.inductive I))[Γ_F ++ Δ_pf] ⊢[.noRec] ok :=
        (teleWF_of_teleEqNoRec_zc hTEq).appendCtxWF (auxField_ctxWF_noRec P b syn bev hlay a c)
      have h1 := substWF_castLE_append_zc (Γ₀ := I.params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl))
        ((P.E.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c ++ Δ_pf)
        (by rw [← Tele.append_assoc]; exact hok)
      rw [← Tele.append_assoc] at h1
      exact h1
    case h =>
      intro i
      exact ord_branch_idx_zc P b syn bev hlay hprov a c fd f tgt htgt hgf hrec his arity Δ_ev t' κ
        hΔwf hconv he ha htgtpf hArF hTgF hbase hTEq hidxIh i


theorem recFields_idx_inj_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ p r : Nat} {fe : FormerEv E₀ ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) (f₁ f₂ : Fin ev.recFields.length)
    (h : (ev.recFields[f₁]).val = (ev.recFields[f₂]).val) : f₁ = f₂ := by
  have hnd : ev.recFields.Nodup := (List.nodup_finRange _).filter _
  exact Fin.ext ((hnd.getElem_inj_iff).mp (Fin.ext h))

theorem ctx_substN_proj_zc {ζ : Sigs} {ℓ a b k : Nat} (σ : Subst ζ ℓ a b)
    (Δ : Ctx ζ ℓ a (a + k)) (f : Fin k) :
    (Ctx.substN σ k Δ).proj f = (Δ.proj f).subst (Subst.liftN σ f.val) := by
  induction f using Fin.lastInduction with
  | last k =>
    cases Δ with
    | snoc Δ t => simp [Ctx.substN]
  | cast f ih =>
    cases Δ with
    | snoc Δ t => simpa [Ctx.substN] using ih Δ

theorem ctx_proj_instL_zc {ζ : Sigs} {ℓ ℓ' a k : Nat} (ls : Param ℓ → Level ℓ')
    (f : Fin k) (Δ : Ctx ζ ℓ a (a + k)) :
    (Δ.proj f){ls} = (Δ{ls}).proj f := by
  rw [Ctx.proj_eq_entry, Ctx.proj_eq_entry, Ctx.entry_instL]

theorem ctx_substN_take_zc {ζ : Sigs} {ℓ a b d : Nat} (σ : Subst ζ ℓ a b)
    (Δ : Ctx ζ ℓ a (a + d)) (k : Nat) (hk : k ≤ d) :
    (Ctx.substN σ d Δ).take k hk = Ctx.substN σ k (Δ.take k hk) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Ctx.take_succ, Ctx.take_succ, ih (by omega), ctx_substN_proj_zc]
    rfl

theorem substTele₂_take_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (st : NestedState E₀ I) {k₁ d : Nat}
    (Δ : Ctx ζ₀ st.sig.nlevels (st.sig.nparams + k₁) (st.sig.nparams + k₁ + d)) (k : Nat) (hk : k ≤ d) :
    st.substTele₂ (Δ.take k hk) = (st.substTele₂ Δ).take k hk := by
  unfold NestedState.substTele₂
  rw [ctx_substN_take_zc, ← Ctx.take_instL, ← Ctx.take_map]

theorem substParams₂_proj_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (st : NestedState E₀ I) {k₁ d : Nat}
    (Δ : Ctx ζ₀ st.sig.nlevels (st.sig.nparams + k₁) (st.sig.nparams + k₁ + d)) (j : Fin d) :
    st.substParams₂ (Δ.proj j) = (st.substTele₂ Δ).proj j := by
  unfold NestedState.substTele₂ NestedState.substParams₂
  rw [ctx_substN_proj_zc, ← ctx_proj_instL_zc, ← Ctx.map_proj]

/-- Binder-wise conversions of `L` against renamed binders of `R` over `Γ₀` make `L` well formed
over `Γ₀` and give a `TeleEquivNoRec` over any `Γ` that `Γ₀` renames into. -/
theorem teleEquiv_of_binders_renameN_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n₀ n n_R : Nat} {Γ₀ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n₀}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (ρ : Ren n₀ n)
    (hρ : (E₀.snoc (.inductive I))[Γ] ⊢[.noRec] (fun v => .var (ρ v)) ⊣ Γ₀)
    (τ : Ren n_R n₀) (ρτ : Ren n_R n) (hρτ : ∀ v, ρτ v = ρ (τ v))
    {m₁ m₂ : Nat} (hm : m₁ = m₂)
    (L : Ctx (ζ₀.snoc (.inductive ι)) ℓ n₀ (n₀ + m₁))
    (R : Ctx (ζ₀.snoc (.inductive ι)) ℓ n_R (n_R + m₂))
    (h : ∀ j : Fin m₁, TypeEqNoRec E₀ I (Γ₀ ++ L.take j.val (Nat.le_of_lt j.isLt)) (L.proj j)
      ((R.proj (j.cast hm)).rename (τ.liftN j.val))) :
    TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True) Γ₀ L ∧
    Layered.Check.TeleEquivNoRec E₀ I Γ ((Ctx.renameN ρ L).castEnd (by rw [hm]))
      (Ctx.renameN ρτ R) := by
  subst hm
  have hρτ' : ρτ = Ren.comp ρ τ := funext hρτ
  subst hρτ'
  rw [Tele.castEnd_rfl]
  have key : ∀ (k : Nat) (hk : k ≤ m₁),
      TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True) Γ₀ (L.take k hk) ∧
      Layered.Check.TeleEquivNoRec E₀ I Γ (Ctx.renameN ρ (L.take k hk))
        (Ctx.renameN (Ren.comp ρ τ) (R.take k hk)) := by
    intro k
    induction k with
    | zero => intro hk; exact ⟨.nil, .nil⟩
    | succ k ih =>
      intro hk
      obtain ⟨hwf, heq⟩ := ih (by omega)
      have hj := h ⟨k, hk⟩
      obtain ⟨u, hu⟩ := Layered.Check.typeEqNoRec_left_isType hj
      refine ⟨.snoc hwf ⟨u, trivial, hu⟩, ?_⟩
      have hσ := SubstWFR.liftN hwf hρ
      rw [ctx_substN_toSubst_eq_renameN_zc] at hσ
      have hs := Layered.Check.typeEqNoRec_substitution hσ hj
      rw [Subst.liftN_vars, Expr.subst_vars, Expr.subst_vars, Expr.rename_rename, ← Ren.liftN_comp] at hs
      exact .snoc heq hs
  have hfin := key m₁ le_rfl
  rwa [Ctx.take_full, Ctx.take_full] at hfin

/-- Weakening a conversion over `Γ₀ ++ L` into `Γ ++ L` renamed by `Fin.castLE`, with the
binder count of the right-hand side cast along `hm`. -/
theorem rename3_eq_zc {ζ : Sigs} {ℓ m n₁ n₂ n₃ : Nat} (X : Ren m n₁) (Y : Ren n₁ n₂) (Z : Ren n₂ n₃)
    (W : Ren m n₃) (k : Nat) (h : ∀ v, (W v).val = (Z (Y (X v))).val) (e : Expr ζ ℓ (m + k)) :
    ((e.rename (X.liftN k)).rename (Y.liftN k)).rename (Z.liftN k) = e.rename (W.liftN k) := by
  rw [Expr.rename_rename, Expr.rename_rename, ← Ren.liftN_comp, ← Ren.liftN_comp]
  congr 2
  funext v
  exact (Fin.ext (h v)).symm

theorem defeq_weaken_cast_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n₀ n : Nat} {Γ₀ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n₀}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hbase : n₀ ≤ n)
    (hρ : (E₀.snoc (.inductive I))[Γ] ⊢[.noRec] (fun v => .var (Fin.castLE hbase v)) ⊣ Γ₀)
    {m₁ m₂ : Nat} (hm : m₂ = m₁)
    (L : Ctx (ζ₀.snoc (.inductive ι)) ℓ n₀ (n₀ + m₁))
    (hL : TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True) Γ₀ L)
    (e₁ : Expr (ζ₀.snoc (.inductive ι)) ℓ (n₀ + m₁)) (e₂ : Expr ζ₀ ℓ (n₀ + m₂))
    (T : Expr (ζ₀.snoc (.inductive ι)) ℓ (n₀ + m₁))
    (hd : DefeqNoRec E₀ I (Γ₀ ++ L) e₁ ((hm ▸ e₂).map (.step .refl)) T) :
    ∃ T', DefeqNoRec E₀ I (Γ ++ (Ctx.renameN (Fin.castLE hbase) L).castEnd (by rw [hm]))
      ((e₂.map (.step .refl)).rename (Ren.liftN (Fin.castLE hbase) m₂))
      (e₁.rename (wkInsertCastRen hbase hm.symm)) T' := by
  subst hm
  have hσ := SubstWFR.liftN hL hρ
  rw [ctx_substN_toSubst_eq_renameN_zc] at hσ
  have hs := hd.substitution hσ
  rw [Subst.liftN_vars, Expr.subst_vars, Expr.subst_vars] at hs
  exact ⟨_, DefeqR.symm hs⟩

private theorem ctxWF_to_teleWFR_noRec_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ : Nat} :
    ∀ {n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n},
      (E₀.snoc (.inductive I))[Γ] ⊢[.noRec] ok →
      TeleWFR (E₀.snoc (.inductive I)) .noRec (fun _ => True) .nil Γ
  | _, .nil, _ => .nil
  | _, .snoc Γ' _, h => by
    cases h with
    | snoc h' ht =>
      obtain ⟨u, hu⟩ := ht
      exact .snoc (ctxWF_to_teleWFR_noRec_zc h') ⟨u, trivial, by simpa [Tele.nil_append] using hu⟩

private theorem substWF_castEnd_zc {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {ℓ n₁ n₂ nF : Nat} {Γ_F : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 nF}
    (hn : n₁ = n₂) (G₁ : Ctx ζ₀ ℓ 0 n₁) (G₂ : Ctx ζ₀ ℓ 0 n₂) (hG : G₁ = G₂.castEnd hn.symm)
    (τ : Ren n₂ nF)
    (h : (E₀.snoc (.inductive I))[Γ_F] ⊢[.noRec] (fun v => .var (τ v)) ⊣
      G₂.map (Sigs.Prefix.step (sig := .inductive ι) .refl)) :
    (E₀.snoc (.inductive I))[Γ_F] ⊢[.noRec] (fun v => .var (τ (v.cast hn))) ⊣
      G₁.map (Sigs.Prefix.step (sig := .inductive ι) .refl) := by
  subst hn; subst hG; exact h

private theorem rec_branch_hwr_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (r : Fin (((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields))
    (hr : r.val + ((bev.entry a).J.ctors (bev.entry a).sort c).nfields =
      (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toMeta
        (((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[f]).cast
          (bev.dims_aux_nf a c))).val) :
    (((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[f])).val =
      (wrRec bev a c r).val := by
  simp only [wrRec, Fin.val_cast]
  have hx : (⟨((bev.entry a).J.ctors (bev.entry a).sort c).nfields + r.val, by
      have hrl : r.val < ((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields := r.isLt
      dsimp [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩ :
        Fin ((bev.entry a).J.allCtorArity (.inl (bev.entry a).sort) c)) =
      ((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toMeta
        (((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[f]).cast
          (bev.dims_aux_nf a c)) := Fin.ext (by simp only; omega)
  rw [hx, Perm.left_inv]
  rfl

private theorem rec_branch_target_eq_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (g : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).nf)
    (hrec : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).isRec g = true)
    (w : Fin (syn.fields (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).length)
    (hrv : g.val = w.val)
    {tgtIdx : Fin syn.registry.length} {idxR : List OpenTerm}
    (hexR : syn.exits (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)) w =
      .recursive (.inr tgtIdx) idxR) :
    ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recExitAux g hrec).target =
      Fin.natAdd b.types.length tgtIdx := by
  obtain ⟨tSyn, idxSyn, hsRec, _, htSynVal, _, _⟩ := recExit_reads_zc P b syn bev (Fin.natAdd b.types.length a)
    (c.cast (bev.dims_aux_ctors a)) g hrec
  have hwfin : w = ⟨g.val, by rw [← bev.dims_ctor]; exact g.isLt⟩ := Fin.ext hrv.symm
  rw [hwfin, hsRec] at hexR
  cases hexR
  exact Fin.ext (htSynVal.symm.trans (Fin.val_natAdd _ _).symm)

private theorem rec_branch_target_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (r : Fin (((bev.entry a).J.ctors (bev.entry a).sort c).nrecFields))
    (hr : r.val + ((bev.entry a).J.ctors (bev.entry a).sort c).nfields =
      (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toMeta
        (((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[f]).cast
          (bev.dims_aux_nf a c))).val)
    {r_ev : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length}
    (hrv : ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r_ev]).val =
      (wrRec bev a c r).val) :
    r_ev = f ∧
    (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin r_ev =
      Fin.natAdd b.types.length ((nestedCtorValid hlay bev hprov a c).recTargetIdx r) := by
  let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
  obtain ⟨idxR, hexR⟩ := cert_rec_exit hlay bev hprov a c r
  exact ⟨recFields_idx_inj_zc ev r_ev f (hrv.trans (rec_branch_hwr_zc P b syn bev a c f r hr).symm),
    rec_branch_target_eq_zc P b syn bev a c (ev.recFields[r_ev]) (ev.recFields_get_isRec r_ev)
      (wrRec bev a c r) hrv hexR⟩

private theorem rec_branch_hG_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (r : Fin ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
      (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
      (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).nrecFields)
    (r_ev : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (k_K : Nat) (hk_K : k_K ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (hordCut_eq : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r_ev]).val =
      (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore (ordCut bev a c k_K hk_K))
    (harity_ev : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recArity r_ev =
      ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
        (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
        (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).recursiveArity r)
    (hTj : ∀ j' : Fin (((bev.entry a).J.ctors (bev.entry a).sort c).recursiveArity r),
      let e := bev.entry a
      let I := blockOf P b syn bev
      let ι := blockSig P b syn bev
      let st := nestedStates P b syn bev a
      let nOrd := (e.J.ctors e.sort c).nfields
      let rfd := ((P.E.get e.η).block.ctors e.sort c).recursive r
      let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
      let ι_full : Ren (bev.fe.np + (ev.ordBefore (ordCut bev a c k_K hk_K)).length) (bev.fe.np + nOrd) :=
        fun v => Fin.castLE (Nat.add_le_add_left hk_K bev.fe.np) (ordToDefAuxRen hlay bev hprov a c k_K hk_K v)
      let Δ_col_raw := collapseTele P ev (ev.recFields[r_ev]).val (ev.recFields[r_ev]).isLt.le (ev.recTele r_ev)
      let b₀ : Expr P.ζ ι.nlevels (ι.nparams + nOrd + j'.val) :=
        ((Δ_col_raw.proj (j'.cast harity_ev.symm)).rename
          (Ren.liftN (Fin.cast (congrArg (bev.fe.np + ·) (congrArg List.length hordCut_eq))) j'.val)).rename
          (ι_full.liftN j'.val)
      TypeEqNoRec P.E I
        (st.ctorOrdCtx c nOrd le_rfl ++ st.substTele₂ (rfd.tele.take j'.val (Nat.le_of_lt j'.isLt)))
        (st.substParams₂ (rfd.tele.proj j'))
        (b₀.map (.step .refl))) :
    let I := blockOf P b syn bev
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let st := NestedState.ofAux (E₀ := P.E) I a
    let cs := c.cast (I.auxSorts a).nctors_eq.symm
    let nF := (blockSig P b syn bev).nparams + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
      (P.E.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
    let rfd := ((P.E.get st.head).block.ctors st.sort cs).recursive r
    let hbase : (blockSig P b syn bev).nparams + (st.sig.ctors st.sort cs).nfields ≤ nF := Nat.le_add_right _ _
    let hbaseK : (blockSig P b syn bev).nparams + k_K ≤ nF := Nat.le_trans (Nat.add_le_add_left hk_K _) hbase
    let g := ev.recFields[r_ev]
    let r_ord : Ren (bev.fe.np + (ev.ordBefore g.val).length) nF := fun v =>
      Fin.castLE hbaseK (ordToDefAuxRen hlay bev hprov a c k_K hk_K
        (v.cast (congrArg (fun l => bev.fe.np + l.length) hordCut_eq)))
    let Δ_r : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length nF (nF + ev.recArity r_ev) :=
      (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (congrArg (nF + ·) harity_ev.symm)
    TeleWFR (P.E.snoc (.inductive I)) .noRec (fun _ => True)
      (st.ctorOrdCtx cs (st.sig.ctors st.sort cs).nfields le_rfl) (st.substTele₂ rfd.tele) ∧
    Layered.Check.TeleEquivNoRec P.E I Γ_F Δ_r
      (Ctx.renameN r_ord ((collapseTele P ev g.val g.isLt.le (ev.recTele r_ev)).map
        (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl))) := by
  intro I ev st cs nF Γ_F rfd hbase hbaseK g r_ord Δ_r
  have hρ := ctorOrdCtx_auxField_substWF P b syn bev hlay a c (st.sig.ctors st.sort cs).nfields le_rfl hbase
  exact teleEquiv_of_binders_renameN_zc (E₀ := P.E) (I := I) (Fin.castLE hbase) hρ
    (Ren.comp (fun v => Fin.castLE (Nat.add_le_add_left hk_K bev.fe.np) (ordToDefAuxRen hlay bev hprov a c k_K hk_K v))
      (Fin.cast (congrArg (bev.fe.np + ·) (congrArg List.length hordCut_eq))))
    r_ord (fun v => Fin.ext rfl) harity_ev.symm (st.substTele₂ rfd.tele)
    ((collapseTele P ev g.val g.isLt.le (ev.recTele r_ev)).map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl))
    (fun j' => by
      have htj := hTj j'
      dsimp only at htj
      erw [substTele₂_take_zc, substParams₂_proj_zc] at htj
      rw [Ren.liftN_comp, ← Expr.rename_rename, ← Ctx.map_proj, ← Expr.map_rename, ← Expr.map_rename]
      exact htj)

private theorem rec_branch_hTEq_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (r : Fin ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
      (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
      (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).nrecFields)
    (r_ev : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (k_K : Nat) (hk_K : k_K ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (hordCut_eq : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r_ev]).val =
      (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore (ordCut bev a c k_K hk_K))
    (harity_ev : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recArity r_ev =
      ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
        (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
        (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).recursiveArity r)
    (hG2 : Layered.Check.TeleEquivNoRec P.E (blockOf P b syn bev)
      ((blockOf P b syn bev).params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
        (P.E.snoc (.inductive (blockOf P b syn bev))).allFieldTele .here Level.param .var (.inr a) c)
      ((Ctx.renameN (Fin.castLE (Nat.le_add_right _ _))
        ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).substTele₂
          (((P.E.get (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).head).block.ctors
            (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
            (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).recursive r).tele)).castEnd
        (congrArg (((blockSig P b syn bev).nparams + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
          ((blockSig P b syn bev).auxCtors a c).ctorNrecFields) + ·) harity_ev.symm))
      (Ctx.renameN (fun v => Fin.castLE (Nat.le_trans (Nat.add_le_add_left hk_K _) (Nat.le_add_right _ _))
          (ordToDefAuxRen hlay bev hprov a c k_K hk_K (v.cast (congrArg (fun l => bev.fe.np + l.length) hordCut_eq))))
        ((collapseTele P (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a)))
          ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r_ev]).val
          ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r_ev]).isLt.le
          ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTele r_ev)).map
          (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)))) :
    let I := blockOf P b syn bev
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let st := NestedState.ofAux (E₀ := P.E) I a
    let cs := c.cast (I.auxSorts a).nctors_eq.symm
    let nF := (blockSig P b syn bev).nparams + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
      (P.E.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
    let rfd := ((P.E.get st.head).block.ctors st.sort cs).recursive r
    let hbase : (blockSig P b syn bev).nparams + (st.sig.ctors st.sort cs).nfields ≤ nF := Nat.le_add_right _ _
    let hbaseK : (blockSig P b syn bev).nparams + k_K ≤ nF := Nat.le_trans (Nat.add_le_add_left hk_K _) hbase
    let g := ev.recFields[r_ev]
    let r_ord : Ren (bev.fe.np + (ev.ordBefore g.val).length) nF := fun v =>
      Fin.castLE hbaseK (ordToDefAuxRen hlay bev hprov a c k_K hk_K
        (v.cast (congrArg (fun l => bev.fe.np + l.length) hordCut_eq)))
    let Δ_r : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length nF (nF + ev.recArity r_ev) :=
      (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (congrArg (nF + ·) harity_ev.symm)
    ((P.E.snoc (.inductive I))[Γ_F] ⊢[.noRec] (fun v => .var (r_ord v)) ⊣
      (ordCtx P ev g.val g.isLt.le).map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl)) ∧
    TeleEqNoRec P.E I Γ_F Δ_r (((I.auxSorts a).ctors c).ihTele r_ev) := by
  intro I ev st cs nF Γ_F rfd hbase hbaseK g r_ord Δ_r
  have hrec : ev.isRec g = true := ev.recFields_get_isRec r_ev
  have hΓF := auxField_ctxWF_noRec P b syn bev hlay a c
  have hΓF_tele := ctxWF_to_teleWFR_noRec_zc hΓF
  have hσ : (P.E.snoc (.inductive I))[Γ_F] ⊢[.noRec] (fun v => .var (r_ord v)) ⊣
      (ordCtx P ev g.val g.isLt.le).map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) :=
    substWF_castEnd_zc (congrArg (fun l => bev.fe.np + l.length) hordCut_eq) _ _
      (ordCtx_eq_of_ordBefore_eq_cv P ev g.isLt.le (ordCut_le_nf bev a c k_K hk_K) hordCut_eq)
      (fun v => Fin.castLE hbaseK (ordToDefAuxRen hlay bev hprov a c k_K hk_K v))
      (SubstWFR.comp (ordCtx_ren_wf_noRec hlay bev hprov a c k_K hk_K)
        (ctorOrdCtx_auxField_substWF P b syn bev hlay a c k_K hk_K hbaseK))
  have hag := toPubPrefix_auxToPos_gen_zc hlay bev hprov a c k_K hk_K g hordCut_eq hbaseK
  have hTE := aux_exit_teleEquiv_zc P b syn bev hlay a c g hrec r_ord hσ hag
  dsimp only at hTE
  rw [ctx_substN_toSubst_eq_renameN_zc r_ord] at hTE
  have hT := teleEquiv_trans_zc (Layered.Check.CtxEquivNoRec.of_teleWF hΓF_tele) hG2 hTE
  have hcast : bev.fe.np + (bev.entry a).J.allCtorNfields (.inl (bev.entry a).sort) c +
        (bev.entry a).J.allCtorNrecFields (.inl (bev.entry a).sort) c + (ev.recExitAux g hrec).arity =
      nF + ((blockSig P b syn bev).auxCtors a c).ihArity r_ev := rfl
  have hTEq : TeleEqNoRec P.E I Γ_F Δ_r (((I.auxSorts a).ctors c).ihTele r_ev) := by
    rw [ihTele_at_zc P b syn bev a c r_ev g hrec rfl hcast]
    have := teleEqNoRec_castEnd_zc rfl hcast hT
    rwa [Tele.castEnd_rfl] at this
  exact ⟨hσ, hTEq⟩

private theorem rec_branch_idx_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (r : Fin ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
      (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
      (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).nrecFields)
    (r_ev : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (k_K : Nat) (hk_K : k_K ≤ ((bev.entry a).J.ctors (bev.entry a).sort c).nfields)
    (hordCut_eq : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[r_ev]).val =
      (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).ordBefore (ordCut bev a c k_K hk_K))
    (harity_ev : (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recArity r_ev =
      ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
        (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
        (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).recursiveArity r)
    (tgt : Sum (Fin (blockSig P b syn bev).nsorts) (Fin syn.registry.length))
    (hidxR : NestedTarget.nindices (nestedStates P b syn bev) tgt =
      (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.allNindices
        (((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
          (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
          (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).recursiveTarget r))
    (hidxIh : NestedTarget.nindices (nestedStates P b syn bev) tgt =
      (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length
        ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin r_ev)))
    (i : Fin (NestedTarget.nindices (nestedStates P b syn bev) tgt)) :
    let e := bev.entry a
    let I := blockOf P b syn bev
    let ι := blockSig P b syn bev
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let st := NestedState.ofAux (E₀ := P.E) I a
    let cs := c.cast (I.auxSorts a).nctors_eq.symm
    let nOrd := (e.J.ctors e.sort c).nfields
    let nF := ι.nparams + (ι.auxCtors a c).ctorNfields + (ι.auxCtors a c).ctorNrecFields
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive ι) .refl) ++
      (P.E.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
    let rfd := ((P.E.get st.head).block.ctors st.sort cs).recursive r
    let hbase : ι.nparams + (st.sig.ctors st.sort cs).nfields ≤ nF := Nat.le_add_right _ _
    let hbaseK : ι.nparams + k_K ≤ nF := Nat.le_trans (Nat.add_le_add_left hk_K _) hbase
    let g := ev.recFields[r_ev]
    let r_ord : Ren (bev.fe.np + (ev.ordBefore g.val).length) nF := fun v =>
      Fin.castLE hbaseK (ordToDefAuxRen hlay bev hprov a c k_K hk_K
        (v.cast (congrArg (fun l => bev.fe.np + l.length) hordCut_eq)))
    let Δ_r : Ctx (P.ζ.snoc (.inductive ι)) syn.universes.length nF (nF + ev.recArity r_ev) :=
      (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (congrArg (nF + ·) harity_ev.symm)
    let ι_full : Ren (bev.fe.np + (ev.ordBefore (ordCut bev a c k_K hk_K)).length) (bev.fe.np + nOrd) :=
      fun v => Fin.castLE (Nat.add_le_add_left hk_K bev.fe.np) (ordToDefAuxRen hlay bev hprov a c k_K hk_K v)
    TeleWFR (P.E.snoc (.inductive I)) .noRec (fun _ => True)
      (st.ctorOrdCtx cs (st.sig.ctors st.sort cs).nfields le_rfl) (st.substTele₂ rfd.tele) →
    Layered.Check.TeleEquivNoRec P.E I Γ_F Δ_r
      (Ctx.renameN r_ord ((collapseTele P ev g.val g.isLt.le (ev.recTele r_ev)).map (.step .refl))) →
    ((P.E.snoc (.inductive I))[Γ_F] ⊢[.noRec] (fun v => .var (r_ord v)) ⊣
      (ordCtx P ev g.val g.isLt.le).map (.step .refl)) →
    TeleEqNoRec P.E I Γ_F Δ_r (((I.auxSorts a).ctors c).ihTele r_ev) →
    (∃ (hi_ev : (i.cast hidxR).val < bev.fe.nidx (ev.recTargetFin r_ev))
        (T : Expr (P.ζ.snoc (.inductive ι)) ι.nlevels (ι.nparams + nOrd + (e.J.ctors e.sort c).recursiveArity r)),
      let rfd0 := ((P.E.get e.η).block.ctors e.sort c).recursive r
      let r₀_raw : Expr P.ζ ι.nlevels (ι.nparams + nOrd + ev.recArity r_ev) :=
        (((axMap Sigs.Prefix.refl (collapseTerm P bev.fe) (ev.recIndices r_ev ⟨(i.cast hidxR).val, hi_ev⟩)).subst
          ((collapseSubst P ev g.val g.isLt.le).liftN (ev.recArity r_ev))).rename
          (Ren.liftN (Fin.cast (congrArg (bev.fe.np + ·) (congrArg List.length hordCut_eq))) (ev.recArity r_ev))).rename
          (ι_full.liftN (ev.recArity r_ev))
      DefeqNoRec P.E I
        ((nestedStates P b syn bev a).ctorOrdCtx c nOrd le_rfl ++ (nestedStates P b syn bev a).substTele₂ rfd0.tele)
        ((nestedStates P b syn bev a).substParams₂ ((rfd0.indices (i.cast hidxR)).instSelf e.η))
        ((harity_ev ▸ r₀_raw).map (.step .refl)) T) →
    DefeqNoRec P.E I (Γ_F ++ Δ_r)
      ((st.substParams₂ ((rfd.indices (i.cast hidxR)).instSelf st.head)).rename (wkInsertCastRen hbase harity_ev.symm))
      (((I.auxSorts a).ctors c).ihIndices r_ev (i.cast hidxIh))
      ((P.E.snoc (.inductive I)).allIndexType .here Level.param
        (toSortIdx b.types.length syn.registry.length (ev.recTargetFin r_ev))
        (fun p => .var ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩)
        (fun j => ((I.auxSorts a).ctors c).ihIndices r_ev ((j.cast hidxIh.symm).cast hidxIh))
        (i.cast hidxIh)) := by
  intro e I ι ev st cs nOrd nF Γ_F rfd hbase hbaseK g r_ord Δ_r ι_full hG1 hG2 hσ hTEq hIdx_i
  have hrec : ev.isRec g = true := ev.recFields_get_isRec r_ev
  have hΓF := auxField_ctxWF_noRec P b syn bev hlay a c
  have hΓF_tele := ctxWF_to_teleWFR_noRec_zc hΓF
  have hag := toPubPrefix_auxToPos_gen_zc hlay bev hprov a c k_K hk_K g hordCut_eq hbaseK
  have hcast : bev.fe.np + (bev.entry a).J.allCtorNfields (.inl (bev.entry a).sort) c +
        (bev.entry a).J.allCtorNrecFields (.inl (bev.entry a).sort) c + (ev.recExitAux g hrec).arity =
      nF + (ι.auxCtors a c).ihArity r_ev := rfl
  have hok : (P.E.snoc (.inductive I))[Γ_F ++ Δ_r] ⊢[.noRec] ok :=
    (teleWF_of_teleEqNoRec_zc hTEq).appendCtxWF hΓF
  have hA := (((blockOf_wf P b syn bev hlay).auxSorts a).ctors c).ihIndices r_ev (i.cast hidxIh)
  have hCE : Layered.Check.CtxEquivNoRec P.E I (Γ_F ++ ((I.auxSorts a).ctors c).ihTele r_ev) (Γ_F ++ Δ_r) :=
    ctxEquivNoRec_symm (Layered.Check.TeleEquivNoRec.toCtxEquiv
      (Layered.Check.CtxEquivNoRec.of_teleWF hΓF_tele) (teleEquiv_of_teleEqNoRec_zc hTEq))
  have hA' := Layered.Check.defeqNoRec_ctxEquiv hCE hA
  have hCE₂ := ctxEquivNoRec_symm (Layered.Check.TeleEquivNoRec.toCtxEquiv
      (Layered.Check.CtxEquivNoRec.of_teleWF hΓF_tele) hG2)
  have h₂ : ι.allNindices ((ι.auxCtors a c).ihTarget r_ev) =
      bev.fe.nidx (ev.recExitAux g hrec).target := blockSig_allNindices_toSortIdx P b syn bev _
  obtain ⟨T₁, hXY⟩ := aux_exit_idx_zc P b syn bev hlay a c g hrec r_ord hσ hag ((i.cast hidxIh).cast h₂)
  dsimp only at hXY
  rw [ctx_substN_toSubst_eq_renameN_zc r_ord, Subst.liftN_vars r_ord, Expr.subst_vars] at hXY
  have hXY' := Layered.Check.defeqNoRec_ctxEquiv hCE₂ hXY
  have hid : ∀ x : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length
      (bev.fe.np + (bev.entry a).J.allCtorNfields (.inl (bev.entry a).sort) c +
        (bev.entry a).J.allCtorNrecFields (.inl (bev.entry a).sort) c + (ev.recExitAux g hrec).arity),
      x.rename (Fin.cast hcast) = x :=
    fun x => Expr.rename_id x
  have hX := (ihIndices_at_zc P b syn bev a c r_ev g hrec rfl hcast h₂ (i.cast hidxIh)).trans (hid _)
  have hr₁₀ := retype_at P.wf (blockOf_wf P b syn bev hlay) (Or.inl rfl) hok hXY' (hX ▸ hA')
  have key : ∀ {x y z T : Expr (P.ζ.snoc (.inductive ι)) syn.universes.length (nF + (ι.auxCtors a c).ihArity r_ev)},
      x = y → DefeqNoRec P.E I (Γ_F ++ Δ_r) y z T → DefeqNoRec P.E I (Γ_F ++ Δ_r) x z T := by
    intro x y z T h hd; subst h; exact hd
  have hr₁ := key hX hr₁₀
  obtain ⟨hi_ev, T₂, hd⟩ := hIdx_i
  have hρ := ctorOrdCtx_auxField_substWF P b syn bev hlay a c (st.sig.ctors st.sort cs).nfields le_rfl hbase
  obtain ⟨T₃, hW⟩ := defeq_weaken_cast_zc hbase hρ harity_ev (st.substTele₂ rfd.tele) hG1 _ _ T₂ hd
  have hYeq : ∀ x : Expr P.ζ syn.universes.length
      (bev.fe.np + (ev.ordBefore g.val).length + ev.recArity r_ev),
      (((x.rename (Ren.liftN (Fin.cast (congrArg (bev.fe.np + ·) (congrArg List.length hordCut_eq))) (ev.recArity r_ev))).rename
        (Ren.liftN ι_full (ev.recArity r_ev))).map
        (Sigs.Prefix.step (sig := .inductive ι) .refl)).rename
        (Ren.liftN (Fin.castLE hbase) (ev.recArity r_ev)) =
      (x.map (Sigs.Prefix.step (sig := .inductive ι) .refl)).rename
        (Ren.liftN r_ord (ev.recArity r_ev)) := by
    intro x
    rw [Expr.map_rename, Expr.map_rename]
    exact rename3_eq_zc _ _ _ _ _ (fun _ => rfl) _
  erw [hYeq] at hW
  have hr₂ := retype_at P.wf (blockOf_wf P b syn bev hlay) (Or.inl rfl) hok hW (DefeqR.right hr₁)
  exact DefeqR.symm (DefeqR.trans hr₁ hr₂)

/-- The native-recursive branch of `NestedIhChild`: the IH slot `f` sits at the positional
recursive field `r`. -/
theorem rec_branch_zc (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (a' : Fin syn.registry.length) (ha' : a' = a)
    (c' : Fin ((nestedStates P b syn bev a').sig.nctors (nestedStates P b syn bev a').sort))
    (hc' : c'.val = c.val)
    (f : Fin (bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields.length)
    (r : Fin ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
      (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
      (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).nrecFields)
    (hr : r.val + ((bev.entry a).J.ctors (bev.entry a).sort c).nfields =
      (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).toMeta
        (((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recFields[f]).cast
          (bev.dims_aux_nf a c))).val)
    (hrc : ((NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sig.ctors
        (NestedState.ofAux (E₀ := P.E) (blockOf P b syn bev) a).sort
        (c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm)).nrecFields =
      ((nestedStates P b syn bev a').sig.ctors (nestedStates P b syn bev a').sort c').nrecFields)
    (tgt : Sum (Fin (blockSig P b syn bev).nsorts) (Fin syn.registry.length))
    (htgt : tgt = toSortIdx b.types.length syn.registry.length
      ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin f)) :
    let I := blockOf P b syn bev
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let hc := nestedCtorValid hlay bev hprov a' c'
    let st := NestedState.ofAux (E₀ := P.E) I a
    let cs := c.cast (I.auxSorts a).nctors_eq.symm
    let nF := (blockSig P b syn bev).nparams + ((blockSig P b syn bev).auxCtors a c).ctorNfields +
      ((blockSig P b syn bev).auxCtors a c).ctorNrecFields
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
      (P.E.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c
    let rfd := ((P.E.get st.head).block.ctors st.sort cs).recursive r
    (∃ a'' : Fin syn.registry.length,
      toSortIdx b.types.length syn.registry.length (ev.recTargetFin f) = .inr a'' ∧
      hc.recTargetIdx (r.cast hrc) = id a'') ∧
    ∃ (harity : (st.sig.ctors st.sort cs).recursiveArity r = ev.recArity f),
      let hbase : (blockSig P b syn bev).nparams + (st.sig.ctors st.sort cs).nfields ≤ nF :=
        Nat.le_add_right _ _
      let Δ_r : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length nF
          (nF + ev.recArity f) :=
        (Ctx.renameN (Fin.castLE hbase) (st.substTele₂ rfd.tele)).castEnd (by rw [harity])
      TeleEqNoRec P.E I Γ_F Δ_r (((I.auxSorts a).ctors c).ihTele f) ∧
      ∃ (hidxR : NestedTarget.nindices (nestedStates P b syn bev) tgt =
            st.sig.allNindices ((st.sig.ctors st.sort cs).recursiveTarget r))
        (hidxIh : NestedTarget.nindices (nestedStates P b syn bev) tgt =
            (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length (ev.recTargetFin f))),
        NestedTarget.IdxEqNoRec (nestedStates P b syn bev) (by omega) (Γ_F ++ Δ_r) tgt
          (fun i => (st.substParams₂ ((rfd.indices (i.cast hidxR)).instSelf st.head)).rename
            (wkInsertCastRen hbase harity))
          (fun i => ((I.auxSorts a).ctors c).ihIndices f (i.cast hidxIh)) := by
  intro I ev hc st cs nF Γ_F rfd
  subst a'
  have hcc : c' = c := Fin.ext hc'
  subst c'
  let inst := Classical.choice (hprov (bev.entry a).η (auxEntry_not_seed P b syn bev a))
  obtain ⟨r_ev, hrv, k_K, hk_K, hordCut_eq, harity_ev, hTj, hIdx⟩ := aux_recField_eq_exit hlay bev hprov a c r inst
  obtain ⟨hrf, hTgt⟩ := rec_branch_target_zc P b syn bev hlay hprov a c f r hr hrv
  subst hrf
  refine ⟨⟨_, by rw [hTgt, toSortIdx_natAdd]; rfl, rfl⟩, harity_ev.symm, ?_⟩
  intro hbase Δ_r
  have hΓF := auxField_ctxWF_noRec P b syn bev hlay a c
  obtain ⟨hG1, hG2⟩ := rec_branch_hG_zc P b syn bev hlay hprov a c r r_ev k_K hk_K hordCut_eq harity_ev (fun j' => (hTj j').1)
  obtain ⟨hσ, hTEq⟩ := rec_branch_hTEq_zc P b syn bev hlay hprov a c r r_ev k_K hk_K hordCut_eq harity_ev hG2
  refine ⟨hTEq, ?_⟩
  have hidxIh : NestedTarget.nindices (nestedStates P b syn bev) tgt =
      (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length (ev.recTargetFin r_ev)) := by
    rw [htgt]
    rcases toSortIdx b.types.length syn.registry.length (ev.recTargetFin r_ev) with s' | a'
    · rfl
    · exact ((blockOf P b syn bev).auxSorts a').nindices_eq
  have hidxR : NestedTarget.nindices (nestedStates P b syn bev) tgt =
      st.sig.allNindices ((st.sig.ctors st.sort cs).recursiveTarget r) := by
    rw [htgt, hTgt, toSortIdx_natAdd]
    exact ((nestedCtorValid hlay bev hprov a c).recTargetMatch r).nindices_eq.trans
      ((nestedStates P b syn bev a).fam_nindices _)
  refine ⟨hidxR, hidxIh, ?_⟩
  refine idxEqNoRec_of_anchor_zc P b syn bev hlay _ _ ?hps
    (toSortIdx b.types.length syn.registry.length (ev.recTargetFin r_ev)) tgt
    ⟨fun s' h => by rw [htgt, h], fun a' h => by rw [htgt, h]⟩ _ _ hidxIh ?h
  case hps =>
    have hok : (P.E.snoc (.inductive I))[Γ_F ++ Δ_r] ⊢[.noRec] ok :=
      (teleWF_of_teleEqNoRec_zc hTEq).appendCtxWF hΓF
    have h1 := substWF_castLE_append_zc (Γ₀ := I.params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl))
      ((P.E.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c ++ Δ_r)
      (by rw [← Tele.append_assoc]; exact hok)
    rw [← Tele.append_assoc] at h1
    exact h1
  case h =>
    intro i
    exact rec_branch_idx_zc P b syn bev hlay hprov a c r r_ev k_K hk_K hordCut_eq harity_ev tgt hidxR hidxIh i hG1 hG2 hσ hTEq (hIdx (i.cast hidxR))

private theorem zero_ihChild_ord_inl (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin (blockSig P b syn bev).nnested) (c : Fin ((blockSig P b syn bev).auxNctors a))
    (f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs)
    (hpos : (((blockSig P b syn bev).auxCtors a c).ihFieldPos f).val < ((blockSig P b syn bev).auxCtors a c).ctorNfields)
    (s' : Fin (blockSig P b syn bev).nsorts)
    (ht : toSortIdx b.types.length syn.registry.length
      ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin f) = .inl s') :
    NestedIhChild (nestedStates P b syn bev) id (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
      (nestedStates_haux P b syn bev) a c f := by
  unfold NestedIhChild
  dsimp only
  rw [dite_eq_left hpos]
  simp only [nestedStateValid₀_ctors]
  split
  next s₀ h₀ =>
    rw [ht] at h₀; cases h₀
    refine ord_branch_zc P b syn bev hlay hprov a c (id a) rfl
      ((c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm).cast (nestedStates_haux P b syn bev a).nctors_eq.symm)
      rfl _ f ?hfd (.inl s') ht.symm
    case hfd =>
      simp only [evPos, wr, Fin.val_cast]
      exact congrArg Fin.val (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).left_inv _)
  next a₀ h₀ => rw [ht] at h₀; cases h₀

private theorem zero_ihChild_ord_inr (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin (blockSig P b syn bev).nnested) (c : Fin ((blockSig P b syn bev).auxNctors a))
    (f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs)
    (hpos : (((blockSig P b syn bev).auxCtors a c).ihFieldPos f).val < ((blockSig P b syn bev).auxCtors a c).ctorNfields)
    (a' : Fin syn.registry.length)
    (ht : toSortIdx b.types.length syn.registry.length
      ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin f) = .inr a') :
    NestedIhChild (nestedStates P b syn bev) id (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
      (nestedStates_haux P b syn bev) a c f := by
  unfold NestedIhChild
  dsimp only
  rw [dite_eq_left hpos]
  simp only [nestedStateValid₀_ctors]
  split
  next s₀ h₀ => rw [ht] at h₀; cases h₀
  next a₀ h₀ =>
    rw [ht] at h₀; cases h₀
    refine ord_branch_zc P b syn bev hlay hprov a c (id a) rfl
      ((c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm).cast (nestedStates_haux P b syn bev a).nctors_eq.symm)
      rfl _ f ?hfd (.inr (id a')) ht.symm
    case hfd =>
      simp only [evPos, wr, Fin.val_cast]
      exact congrArg Fin.val (((bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c).left_inv _)

private theorem zero_ihChild_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin (blockSig P b syn bev).nnested) (c : Fin ((blockSig P b syn bev).auxNctors a))
    (f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs)
    (hpos : (((blockSig P b syn bev).auxCtors a c).ihFieldPos f).val < ((blockSig P b syn bev).auxCtors a c).ctorNfields) :
    NestedIhChild (nestedStates P b syn bev) id (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
      (nestedStates_haux P b syn bev) a c f := by
  cases ht : toSortIdx b.types.length syn.registry.length
      ((bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))).recTargetFin f) with
  | inl s' => exact zero_ihChild_ord_inl P b syn bev hlay hprov a c f hpos s' ht
  | inr a' => exact zero_ihChild_ord_inr P b syn bev hlay hprov a c f hpos a' ht

private theorem zero_ihChild_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin (blockSig P b syn bev).nnested) (c : Fin ((blockSig P b syn bev).auxNctors a))
    (f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs)
    (hpos : ¬ (((blockSig P b syn bev).auxCtors a c).ihFieldPos f).val < ((blockSig P b syn bev).auxCtors a c).ctorNfields) :
    NestedIhChild (nestedStates P b syn bev) id (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
      (nestedStates_haux P b syn bev) a c f := by
  unfold NestedIhChild
  dsimp only
  split
  case isTrue hp => exact absurd hp hpos
  case isFalse _ =>
  simp only [nestedStateValid₀_ctors]
  split
  next s' ht =>
    exact rec_branch_zc P b syn bev hlay hprov a c (id a) rfl
      ((c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm).cast (nestedStates_haux P b syn bev a).nctors_eq.symm)
      rfl f _ (by simp only; omega) _ (.inl s') ht.symm
  next a' ht =>
    exact rec_branch_zc P b syn bev hlay hprov a c (id a) rfl
      ((c.cast ((blockOf P b syn bev).auxSorts a).nctors_eq.symm).cast (nestedStates_haux P b syn bev a).nctors_eq.symm)
      rfl f _ (by simp only; omega) _ (.inr (id a')) ht.symm

theorem zero_ihChild (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) (hprov : P.Provenance)
    (a : Fin (blockSig P b syn bev).nnested) (c : Fin ((blockSig P b syn bev).auxNctors a))
    (f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs) :
    NestedIhChild (nestedStates P b syn bev) id (fun k => nestedStateValid₀ P b syn bev hlay hprov k)
      (nestedStates_haux P b syn bev) a c f := by
  by_cases hpos : (((blockSig P b syn bev).auxCtors a c).ihFieldPos f).val < ((blockSig P b syn bev).auxCtors a c).ctorNfields
  · exact zero_ihChild_ord P b syn bev hlay hprov a c f hpos
  · exact zero_ihChild_rec P b syn bev hlay hprov a c f hpos

end Model
