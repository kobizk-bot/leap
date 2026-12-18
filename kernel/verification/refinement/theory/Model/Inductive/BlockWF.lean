/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Model.Inductive.ReplaceTheory

/-!
# Block Well-Formedness (`InductiveBlockWF` & `RecAllowed`)

Establishes `InductiveBlockWF P.E (blockOf P b syn bev)`, `EnvWF (P.E.snoc (.inductive (blockOf P b syn bev)))`,
and `(blockOf P b syn bev).RecAllowed ls l` from `BlockEv P b syn` and `BlockLayoutPos P.rows b syn rs`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (famIndTerm famAuxTerm auxParams_here_var
  famIndTerm_apps_defeqNoRec famAuxTerm_apps_defeqNoRec
  CtxEquivNoRec TeleEquivNoRec
  defeqNoRec_ctxEquiv typeEqNoRec_ctxEquiv teleWFNoRec_ctxEquiv
  typeEqNoRec_substitution typeEqNoRec_trans typeEqNoRec_symm typeEqNoRec_pi_congr
  typeEqNoRec_left_isType)
open Leap.SessionTheory (FormerEv EntryEv ExitEv CtorEv PubCtorEv teleTake teleAt
  famAxSigs famAxPrefix famAxHeadOf classifyFamAxHead unstepFamAxHead famAxConst paramVars
  sigsPrefix_eq axEnvPrefix axEnvPrefix_sigs axEnvAux_get_base)

section Helpers

theorem toSortIdx_castAdd (p r : Nat) (s : Fin p) :
    toSortIdx p r (Fin.castAdd r s) = .inl s := by
  unfold toSortIdx
  simp [s.isLt]

theorem toSortIdx_natAdd (p r : Nat) (a : Fin r) :
    toSortIdx p r (Fin.natAdd p a) = .inr a := by
  unfold toSortIdx
  have h : ¬ (p + a.val < p) := by omega
  simp only [Fin.val_natAdd, h, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem ctxEquivNoRec_symm {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ : Nat} :
    ∀ {n : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n},
      CtxEquivNoRec E₀ I Γ₁ Γ₂ → CtxEquivNoRec E₀ I Γ₂ Γ₁
  | _, _, _, .nil => .nil
  | _, _, _, .snoc hΓ hAB =>
    .snoc (ctxEquivNoRec_symm hΓ) (typeEqNoRec_ctxEquiv hΓ (typeEqNoRec_symm hAB))

private theorem typeEqNoRec_wk {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A X Y : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (h : TypeEqNoRec E₀ I Γ X Y) :
    TypeEqNoRec E₀ I (Γ.snoc A) X.wk Y.wk := by
  induction h with
  | single d => obtain ⟨u, hd⟩ := d; exact .single ⟨u, hd.wk A⟩
  | tail _ d ih => obtain ⟨u, hd⟩ := d; exact .tail ih ⟨u, hd.wk A⟩

theorem ctxEquivNoRec_get {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {ℓ : Nat} :
    ∀ {n : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n},
      CtxEquivNoRec E₀ I Γ₁ Γ₂ →
      ∀ v : Var n, TypeEqNoRec E₀ I Γ₁ (Γ₁.get v) (Γ₂.get v)
  | 0, _, _, .nil, v => v.elim0
  | n + 1, _, _, .snoc hΓ hAB, v => by
    cases v using Fin.lastCases with
    | last =>
      simpa [Ctx.get_last] using typeEqNoRec_wk (A := _) hAB
    | cast v =>
      simpa [Ctx.get_castSucc] using typeEqNoRec_wk (A := _) (ctxEquivNoRec_get hΓ v)

/-- Shared index-typing helper for both primary `RecFieldWF.indices` and auxiliary `AuxCtorWF.ihIndices`:
given a `DefeqNoRec` substitution `(ps, is) ⊣ (bev.fe.params ++ bev.fe.indices t).map (.step .refl)`,
every index `is i` is typed at `E'.allIndexType .here Level.param (toSortIdx p r t) ps is i`. -/
theorem allIndexType_of_substWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n : Nat} {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n}
    (t : Fin (b.types.length + syn.registry.length))
    (ps : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n)
    (is : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t)) →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n)
    (hSub : SubstWFR (P.E.snoc (.inductive (blockOf P b syn bev))) .noRec
      ((bev.fe.params ++ bev.fe.indices t).map (.step .refl)) Γ
      (Fin.append ps (fun i => is (i.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))))
    (i : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t))) :
    let I := blockOf P b syn bev
    let E' := P.E.snoc (.inductive I)
    DefeqNoRec P.E I Γ (is i) (is i)
      (E'.allIndexType .here Level.param (toSortIdx b.types.length syn.registry.length t) ps is i) := by
  intro I E'
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  cases t using Fin.addCases with
  | left s₀ =>
    have hts : toSortIdx b.types.length syn.registry.length (Fin.castAdd syn.registry.length s₀) = .inl s₀ :=
      toSortIdx_castAdd b.types.length syn.registry.length s₀
    have hEqIdx : (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length
        (Fin.castAdd syn.registry.length s₀)) = bev.fe.nidx (Fin.castAdd syn.registry.length s₀) :=
      blockSig_allNindices_toSortIdx P b syn bev _
    let i0 : Fin (bev.fe.nidx (Fin.castAdd syn.registry.length s₀)) := i.cast hEqIdx
    have hi := hSub (Fin.natAdd bev.fe.np i0)
    rw [Fin.append_right] at hi
    have hisEq : is (i0.cast hEqIdx.symm) = is i := congrArg is (Fin.ext rfl)
    rw [hisEq] at hi
    have hty : (((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s₀)).map stepSig).get
          (Fin.natAdd bev.fe.np i0)).subst
        (Fin.append ps (fun j => is (j.cast hEqIdx.symm))) =
        E'.allIndexType .here Level.param (.inl s₀) ps
          (fun j : Fin ((blockSig P b syn bev).nindices s₀) => is (j.cast (by rw [hts])))
          (i.cast (by rw [hts])) := by
      rw [Env.allIndexType_inl]
      have hblk : (E'.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
      rw [hblk]
      unfold Inductive.indexType
      dsimp only [Inductive.map, I, blockOf]
      rw [Expr.instL_param]
      rw [Ctx.get_eq_entry_rename _ _ (bev.fe.np + i0.val) (Nat.add_lt_add_left i0.isLt bev.fe.np) rfl,
        Ctx.proj_eq_entry, Ctx.map_append]
      rw [Ctx.entry_append_right (bev.fe.params.map stepSig)
        ((bev.fe.indices (Fin.castAdd syn.registry.length s₀)).map stepSig)
        (Nat.zero_le _) (Nat.le_add_right bev.fe.np i0.val) (Nat.add_lt_add_left i0.isLt bev.fe.np)]
      rw [Expr.rename_subst]
      congr 1
      funext v
      cases v using Fin.addCases with
      | left q =>
        simp only [Subst.precomp]
        have : Fin.castLE (show bev.fe.np + i0.val ≤ bev.fe.np + bev.fe.nidx (Fin.castAdd syn.registry.length s₀) by omega)
            (Fin.castAdd i0.val q) = Fin.castAdd (bev.fe.nidx (Fin.castAdd syn.registry.length s₀)) q :=
          Fin.ext rfl
        rw [this, Fin.append_left, Fin.append_left]
      | right j =>
        simp only [Subst.precomp, Fin.append_right]
        have : Fin.castLE (show bev.fe.np + i0.val ≤ bev.fe.np + bev.fe.nidx (Fin.castAdd syn.registry.length s₀) by omega)
            (Fin.natAdd bev.fe.np j) = Fin.natAdd bev.fe.np ⟨j.val, by omega⟩ :=
          Fin.ext rfl
        rw [this, Fin.append_right]
        exact congrArg is (Fin.ext rfl)
    have hgoal : ∀ (s' : (blockSig P b syn bev).SortIdx) (hs : toSortIdx b.types.length syn.registry.length
        (Fin.castAdd syn.registry.length s₀) = s'),
        DefeqNoRec P.E I Γ (is i) (is i)
          (E'.allIndexType .here Level.param s' ps (fun j => is (j.cast (by rw [hs]))) (i.cast (by rw [hs]))) →
        DefeqNoRec P.E I Γ (is i) (is i)
          (E'.allIndexType .here Level.param (toSortIdx b.types.length syn.registry.length
            (Fin.castAdd syn.registry.length s₀)) ps is i) := by
      intro s' hs h; subst hs; exact h
    apply hgoal (.inl s₀) hts
    rwa [hty] at hi
  | right a' =>
    have hts : toSortIdx b.types.length syn.registry.length (Fin.natAdd b.types.length a') = .inr a' :=
      toSortIdx_natAdd b.types.length syn.registry.length a'
    let e' := bev.entry a'
    have hEqIdx : (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length
        (Fin.natAdd b.types.length a')) = bev.fe.nidx (Fin.natAdd b.types.length a') :=
      blockSig_allNindices_toSortIdx P b syn bev _
    let i0 : Fin (bev.fe.nidx (Fin.natAdd b.types.length a')) := i.cast hEqIdx
    have hi := hSub (Fin.natAdd bev.fe.np i0)
    rw [Fin.append_right] at hi
    have hisEq : is (i0.cast hEqIdx.symm) = is i := congrArg is (Fin.ext rfl)
    rw [hisEq] at hi
    have hAuxEq := typeEqNoRec_substitution hSub
      (auxIdxEq_noRec P b syn bev hlay a' (i0.cast e'.nidx_eq.symm))
    have hgetEq : (((I.params ++ bev.fe.indices (Fin.natAdd b.types.length a')).map stepSig).get
        ⟨(blockSig P b syn bev).nparams + ((i0.cast e'.nidx_eq.symm).cast (I.auxSorts a').nindices_eq).val, by
          have := ((i0.cast e'.nidx_eq.symm).cast (I.auxSorts a').nindices_eq).isLt
          dsimp [blockSig, I, blockOf] at *; omega⟩) =
        ((bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a')).map stepSig).get
          (Fin.natAdd bev.fe.np i0) := by
      congr 1
    rw [hgetEq] at hAuxEq
    have hrhsEq : (((E'.get (.there (I.auxSorts a').head)).block.indexType
          (I.auxSorts a').levels (I.auxSorts a').sort
          (fun q => ((I.auxSorts a').params q).subst (fun p => .var ⟨p.val, by dsimp [blockSig, I, blockOf] at *; omega⟩))
          (fun j => .var ⟨(blockSig P b syn bev).nparams + (j.cast (I.auxSorts a').nindices_eq).val, by
            have := (j.cast (I.auxSorts a').nindices_eq).isLt; dsimp [blockSig, I, blockOf] at *; omega⟩)
          (i0.cast e'.nidx_eq.symm)).subst
        (Fin.append ps (fun j => is (j.cast hEqIdx.symm)))) =
        E'.allIndexType .here Level.param (.inr a') ps
          (fun j : Fin ((blockSig P b syn bev).auxNindices a') => is (j.cast (by rw [hts])))
          (i.cast (by rw [hts])) := by
      unfold Env.allIndexType
      dsimp only
      have hauxL : (E'.get .here).block.auxLevels a' Level.param = (I.auxSorts a').levels := by
        funext k; simp only [Inductive.auxLevels]; exact Level.inst_id _
      have hauxP : (E'.get .here).block.auxParams .here a' Level.param ps =
          fun q => ((I.auxSorts a').params q).subst ps := by
        funext q
        have h1 := auxParams_here_var P.E I a' Level.param ps q
        rwa [Expr.instL_param] at h1
      rw [Inductive.indexType_subst, hauxL, hauxP]
      change ((E'.get (.there (I.auxSorts a').head)).block.indexType (I.auxSorts a').levels (I.auxSorts a').sort _ _ _) =
        ((E'.get (.there (I.auxSorts a').head)).block.indexType (I.auxSorts a').levels (I.auxSorts a').sort _ _ _)
      congr 1
      · funext q
        rw [Expr.subst_subst]
        congr 1; funext p
        change (Fin.append ps (fun j => is (j.cast hEqIdx.symm))) (Fin.castAdd _ p) = ps p
        rw [Fin.append_left]
      · funext j
        change (Fin.append ps (fun j => is (j.cast hEqIdx.symm))) (Fin.natAdd bev.fe.np (j.cast e'.nidx_eq)) =
          is ((j.cast (I.auxSorts a').nindices_eq).cast (by rw [hts]))
        rw [Fin.append_right]
        exact congrArg is (Fin.ext rfl)
    have hgoal : ∀ (s' : (blockSig P b syn bev).SortIdx) (hs : toSortIdx b.types.length syn.registry.length
        (Fin.natAdd b.types.length a') = s'),
        DefeqNoRec P.E I Γ (is i) (is i)
          (E'.allIndexType .here Level.param s' ps (fun j => is (j.cast (by rw [hs]))) (i.cast (by rw [hs]))) →
        DefeqNoRec P.E I Γ (is i) (is i)
          (E'.allIndexType .here Level.param (toSortIdx b.types.length syn.registry.length
            (Fin.natAdd b.types.length a')) ps is i) := by
      intro s' hs h; subst hs; exact h
    apply hgoal (.inr a') hts
    have hAuxEq' : TypeEqNoRec P.E I Γ
        ((((bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a')).map stepSig).get
          (Fin.natAdd bev.fe.np i0)).subst (Fin.append ps (fun j => is (j.cast hEqIdx.symm))))
        (E'.allIndexType .here Level.param (.inr a') ps
          (fun j : Fin ((blockSig P b syn bev).auxNindices a') => is (j.cast (by rw [hts])))
          (i.cast (by rw [hts]))) := by
      rw [← hrhsEq]; exact hAuxEq
    exact hAuxEq'.conv hi

/-- β-reduction of `(extTerm P b syn bev t' Level.param).wkClosed.apps (Fin.append ps is)` to
`((E'.get .here).block.sortType .here (toSortIdx p r t') Level.param ps is)` at `.sort I.level`. -/
theorem extTerm_apps_defeqNoRec (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n : Nat} {Γ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n}
    (t' : Fin (b.types.length + syn.registry.length))
    (ps : Fin bev.fe.np → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n)
    (is : Fin ((blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length t')) →
      Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n)
    (hSub : SubstWFR (P.E.snoc (.inductive (blockOf P b syn bev))) .noRec
      ((bev.fe.params ++ bev.fe.indices t').map (.step .refl)) Γ
      (Fin.append ps (fun i => is (i.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm)))) :
    let I := blockOf P b syn bev
    let E' := P.E.snoc (.inductive I)
    DefeqNoRec P.E I Γ
      (((extTerm P b syn bev t' Level.param).wkClosed (n := n)).apps
        (Fin.append ps (fun i => is (i.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm))))
      ((E'.get .here).block.sortType .here (toSortIdx b.types.length syn.registry.length t')
        Level.param ps is)
      (.sort I.level) := by
  intro I E'
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  cases t' using Fin.addCases with
  | left s₀ =>
    have hts : toSortIdx b.types.length syn.registry.length (Fin.castAdd syn.registry.length s₀) = .inl s₀ :=
      toSortIdx_castAdd b.types.length syn.registry.length s₀
    have hextEq : extTerm P b syn bev (Fin.castAdd syn.registry.length s₀) Level.param =
        famIndTerm P.E I s₀ Level.param := by
      unfold extTerm; rw [hts]; exact (famIndTerm_eq_primTerm P b syn bev s₀ Level.param).symm
    rw [hextEq]
    have hps : ∀ q : Fin (blockSig P b syn bev).nparams,
        DefeqNoRec P.E I Γ (ps q) (ps q)
          ((E'.get .here).block.paramType Level.param ps q) := fun q => by
      have hq := hSub (Fin.castAdd (bev.fe.nidx (Fin.castAdd syn.registry.length s₀)) q)
      rw [Fin.append_left] at hq
      have hty : (((bev.fe.params ++ bev.fe.indices (Fin.castAdd syn.registry.length s₀)).map stepSig).get
            (Fin.castAdd _ q)).subst
          (Fin.append ps (fun i => is (i.cast (blockSig_allNindices_toSortIdx P b syn bev _).symm))) =
          (E'.get .here).block.paramType Level.param ps q := by
        have hqLt : q.val < bev.fe.np := q.isLt
        have hblk : (E'.get .here).block = I.map stepSig := Entry.block_map (.inductive I) stepSig
        rw [hblk]; unfold Inductive.paramType; dsimp only [Inductive.map, I, blockOf]
        rw [Expr.instL_param, Ctx.get_eq_entry_rename _ (Fin.castAdd _ q) q.val (by omega) rfl, Ctx.map_append]
        rw [Ctx.entry_append_left (bev.fe.params.map stepSig)
          ((bev.fe.indices (Fin.castAdd syn.registry.length s₀)).map stepSig) (Nat.zero_le _) hqLt (by omega)]
        rw [Expr.rename_subst]
        congr 1
        funext v
        simp only [Subst.precomp]
        have hv1 : Fin.castLE (show q.val ≤ bev.fe.np + bev.fe.nidx (Fin.castAdd syn.registry.length s₀) by omega) v =
            Fin.castAdd (bev.fe.nidx (Fin.castAdd syn.registry.length s₀)) ⟨v.val, by have := v.isLt; omega⟩ := Fin.ext rfl
        rw [hv1]
        change (Fin.append ps _) (Fin.castAdd (bev.fe.nidx (Fin.castAdd syn.registry.length s₀)) ⟨v.val, by have := v.isLt; omega⟩) = _
        rw [Fin.append_left]
        rfl
      rwa [hty] at hq
    have hNiEq : (blockSig P b syn bev).nindices s₀ =
        (blockSig P b syn bev).allNindices (toSortIdx b.types.length syn.registry.length (Fin.castAdd syn.registry.length s₀)) := by
      rw [hts]
    have his : ∀ i : Fin ((blockSig P b syn bev).nindices s₀),
        DefeqNoRec P.E I Γ (is (i.cast hNiEq)) (is (i.cast hNiEq))
          ((E'.get .here).block.indexType Level.param s₀ ps (fun j => is (j.cast hNiEq)) i) := fun i => by
      have hi := allIndexType_of_substWF P b syn bev hlay (Fin.castAdd syn.registry.length s₀) ps is hSub
        (i.cast hNiEq)
      have hgoal : ∀ (s' : (blockSig P b syn bev).SortIdx) (hs : s' = .inl s₀)
          (is' : Fin ((blockSig P b syn bev).allNindices s') → _)
          (i' : Fin ((blockSig P b syn bev).allNindices s')),
          DefeqNoRec P.E I Γ (is' i') (is' i') (E'.allIndexType .here Level.param s' ps is' i') →
          DefeqNoRec P.E I Γ (is' i') (is' i')
            ((E'.get .here).block.indexType Level.param s₀ ps
              (fun j => is' (j.cast (by rw [hs]))) (i'.cast (by rw [hs]))) := by
        intro s' hs is' i' h; subst hs; exact h
      exact hgoal _ hts is (i.cast hNiEq) hi
    have hbeta := famIndTerm_apps_defeqNoRec (I := I) bev.fe.params_wf
      (fun s => bev.fe.indices_wf (Fin.castAdd syn.registry.length s))
      s₀ Level.param ps (fun j => is (j.cast hNiEq)) hps his
    rw [Level.inst_id] at hbeta
    have happs : (((famIndTerm P.E I s₀ Level.param).wkClosed (n := n)).apps
        (Fin.append ps (fun i => is (i.cast (blockSig_allNindices_toSortIdx P b syn bev _).symm)))) =
        (((famIndTerm P.E I s₀ Level.param).wkClosed (n := n)).apps
          (Fin.append ps (fun j => is (j.cast hNiEq)))) := rfl
    have hsort : ((E'.get .here).block.sortType .here
        (toSortIdx b.types.length syn.registry.length (Fin.castAdd syn.registry.length s₀))
        Level.param ps is) =
        .ind .here s₀ Level.param ps (fun j => is (j.cast hNiEq)) := by
      have hg : ∀ (s' : (blockSig P b syn bev).SortIdx) (hs : s' = .inl s₀)
          (is' : Fin ((blockSig P b syn bev).allNindices s') → _),
          (E'.get .here).block.sortType .here s' Level.param ps is' =
          .ind .here s₀ Level.param ps (fun j => is' (j.cast (by rw [hs]))) := by
        intro s' hs is'; subst hs; rfl
      exact hg _ hts is
    rw [happs, hsort]
    exact hbeta
  | right a' =>
    have hts : toSortIdx b.types.length syn.registry.length (Fin.natAdd b.types.length a') = .inr a' :=
      toSortIdx_natAdd b.types.length syn.registry.length a'
    let auxIndices : (a : Fin syn.registry.length) →
        Ctx P.ζ syn.universes.length bev.fe.np (bev.fe.np + (blockSig P b syn bev).auxNindices a) :=
      fun a => bev.fe.indices (Fin.natAdd b.types.length a)
    have hextEq : extTerm P b syn bev (Fin.natAdd b.types.length a') Level.param =
        famAuxTerm P.E I auxIndices a' Level.param := by
      unfold extTerm; rw [hts]; exact (famAuxTerm_eq_extAuxTerm P b syn bev a' Level.param).symm
    rw [hextEq]
    have hSub' : SubstWFR E' .noRec (((I.params ++ auxIndices a'){Level.param (ℓ := syn.universes.length)}).map stepSig) Γ
        (Fin.append ps (fun j : Fin ((blockSig P b syn bev).auxNindices a') => is (j.cast (by rw [hts])))) := by
      have hctx : (((I.params ++ auxIndices a'){Level.param (ℓ := syn.universes.length)}).map stepSig) =
          (bev.fe.params ++ bev.fe.indices (Fin.natAdd b.types.length a')).map stepSig := by
        rw [Ctx.instL_param]; rfl
      rw [hctx]
      exact hSub
    have hbeta := famAuxTerm_apps_defeqNoRec (I := I) auxIndices bev.fe.params_wf a'
      (bev.fe.indices_wf (Fin.natAdd b.types.length a'))
      (auxSort_params_typed P b syn bev a')
      (auxIdxEq_noRec P b syn bev hlay a')
      (bev.entry a').level_eq
      Level.param ps (fun j => is (j.cast (by rw [hts]))) hSub'
    rw [Level.inst_id] at hbeta
    have happs : (((famAuxTerm P.E I auxIndices a' Level.param).wkClosed (n := n)).apps
        (Fin.append ps (fun i => is (i.cast (blockSig_allNindices_toSortIdx P b syn bev _).symm)))) =
        (((famAuxTerm P.E I auxIndices a' Level.param).wkClosed (n := n)).apps
          (Fin.append ps (fun j => is (j.cast (by rw [hts]))))) := rfl
    have hsort : ((E'.get .here).block.sortType .here
        (toSortIdx b.types.length syn.registry.length (Fin.natAdd b.types.length a'))
        Level.param ps is) =
        ((E'.get .here).block.sortType .here (.inr a') Level.param ps
          (fun j => is (j.cast (by rw [hts])))) := by
      have hg : ∀ (s' : (blockSig P b syn bev).SortIdx) (hs : s' = .inr a')
          (is' : Fin ((blockSig P b syn bev).allNindices s') → _),
          (E'.get .here).block.sortType .here s' Level.param ps is' =
          (E'.get .here).block.sortType .here (.inr a') Level.param ps
            (fun j => is' (j.cast (by rw [hs]))) := by
        intro s' hs is'; subst hs; rfl
      exact hg _ hts is
    rw [happs, hsort]
    exact hbeta

end Helpers

/-! ### Primary Constructors (`CtorWF`) -/

theorem blockOf_ctorWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length) :
    CtorWF P.E (blockOf P b syn bev) ((blockOf P b syn bev).ctors s c) := by
  let I := blockOf P b syn bev
  let E' := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  refine ⟨?_, ?_, ?_⟩
  · intro f
    exact primary_ordinary_fieldWF P b syn bev s c f
  · intro f
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let g := ev.recFields[f]
    have hspec := recExit_spec ev g (ev.recFields_get_isRec f)
    refine ⟨primary_recursive_teleWF P b syn bev s c f hspec.1, ?_⟩
    intro i
    have hpre := primary_recursive_indices_pre P b syn bev s c f
    let preStep : P.E.as ⟶ E'.as := Env.Prefix.step .refl
    have hMaps : HeadRuleSet.MapsTo preStep.sigs .all
        (HeadRuleSet.noRec (ζ₀ := P.ζ) (ι := blockSig P b syn bev)) :=
      fun _ _ _ => trivial
    have hSub : SubstWFR E' .noRec
        ((bev.fe.params ++ bev.fe.indices (ev.recTargetFin f)).map stepSig)
        ((I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele).map stepSig)
        (Fin.append (fun p : Fin bev.fe.np => .var ⟨p.val, by dsimp [blockSig]; omega⟩)
          (fun j : Fin (bev.fe.nidx (ev.recTargetFin f)) =>
            (((I.ctors s c).recursive f).indices
              (j.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin f)).symm)))) := by
      intro w
      have hw := DefeqR.map preStep hMaps (hpre w)
      have hps : preStep.sigs = stepSig := rfl
      rw [hps, Expr.map_subst, ← Ctx.get_map] at hw
      have hmapSub : Subst.map stepSig
          (Fin.append (fun p : Fin bev.fe.np => (Expr.var ⟨p.val, by dsimp [blockSig]; omega⟩ : Expr P.ζ _ _))
            (fun j => primaryRecIdxPre P b syn bev s c f
              (j.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin f)).symm))) =
          Fin.append (fun p : Fin bev.fe.np => .var ⟨p.val, by dsimp [blockSig]; omega⟩)
            (fun j => ((I.ctors s c).recursive f).indices
              (j.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin f)).symm)) := by
        funext v; cases v using Fin.addCases with
        | left q => simp [Subst.map, Fin.append_left]
        | right j => simp [Subst.map, Fin.append_right]; rfl
      have hmapVal : Expr.map stepSig
          (Fin.append (fun p : Fin bev.fe.np => (Expr.var ⟨p.val, by dsimp [blockSig]; omega⟩ : Expr P.ζ _ _))
            (fun j => primaryRecIdxPre P b syn bev s c f
              (j.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin f)).symm)) w) =
          Fin.append (fun p : Fin bev.fe.np => .var ⟨p.val, by dsimp [blockSig]; omega⟩)
            (fun j => ((I.ctors s c).recursive f).indices
              (j.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin f)).symm)) w :=
        congrFun hmapSub w
      change DefeqR E' .noRec _ _ _ _ at hw ⊢
      rwa [hmapSub, hmapVal] at hw
    exact allIndexType_of_substWF P b syn bev hlay (ev.recTargetFin f)
      (fun p => .var ⟨p.val, by dsimp [blockSig]; omega⟩) (((I.ctors s c).recursive f).indices) hSub i
  · exact primary_targetIndices_idxWF P b syn bev s c

/-! ### Auxiliary Constructors (`AuxCtorWF`) and Auxiliary Sorts (`AuxSortWF`) -/

private theorem substWFR_castCtx {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ m n₁ n₂ : Nat}
    (hn : n₁ = n₂) {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n₁} {σ : Subst ζ ℓ n₁ m}
    (h : E[Γ] ⊢[K] σ ⊣ Δ) :
    E[Γ] ⊢[K] (fun v : Var n₂ => σ (v.cast hn.symm)) ⊣ Δ.castEnd hn := by
  subst hn; exact h

private theorem ctx_substN_toSubst_eq_renameN {ζ : Sigs} {ℓ a b : Nat} (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) :
    Ctx.substN (fun v => Expr.var (ρ v)) k Δ = Ctx.renameN ρ Δ := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ A ih =>
    change (Ctx.substN (fun v => Expr.var (ρ v)) k Δ).snoc
        (A.subst (Subst.liftN (fun v => Expr.var (ρ v)) k)) =
      (Ctx.renameN ρ Δ).snoc (A.rename (ρ.liftN k))
    rw [ih, Subst.liftN_vars, Expr.subst_vars]

private theorem substWFR_liftN {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ m n : Nat}
    {Γ : Ctx ζ ℓ 0 m} {Δ : Ctx ζ ℓ 0 n} {σ : Subst ζ ℓ m n}
    (hσ : E[Δ] ⊢[K] σ ⊣ Γ) {k : Nat} {Θ : Ctx ζ ℓ m (m + k)}
    (hΘ : TeleWFR E K (fun _ => True) Γ Θ) :
    E[Δ ++ Ctx.substN σ k Θ] ⊢[K] Subst.liftN σ k ⊣ (Γ ++ Θ) := by
  induction Θ using Tele.addInduction with
  | nil => exact hσ
  | snoc k Θ A ih =>
    cases hΘ with
    | snoc hΘ' hA =>
      obtain ⟨u, _, hA'⟩ := hA
      have hprev := ih hΘ'
      exact SubstWFR.lift ⟨u, hA'⟩ hprev

private theorem ctx_pi_rename {ζ : Sigs} {ℓ a b : Nat} (ρ : Ren a b)
    {k : Nat} (Δ : Ctx ζ ℓ a (a + k)) (body : Expr ζ ℓ (a + k)) :
    (Δ.pi body).rename ρ = (Ctx.renameN ρ Δ).pi (body.rename (ρ.liftN k)) := by
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ' A ih =>
    change (Ctx.pi (.forallE A body) Δ').rename ρ =
      Ctx.pi (.forallE (A.rename (ρ.liftN k)) (body.rename (ρ.liftN (k + 1)))) (Ctx.renameN ρ Δ')
    exact ih (.forallE A body)

/-- `axMapCtx` commutes with reading a telescope entry. -/
theorem axMapCtx_entry {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ a b : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → ∀ {ℓ' : Nat}, (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b) {p : Nat} (hap : a ≤ p) (hpb : p < b) :
    (axMapCtx pre target Δ).entry hap hpb = axMap pre target (Δ.entry hap hpb) := by
  induction Δ with
  | nil => omega
  | @snoc m Δ' A ih =>
    by_cases h : p = m
    · subst h; simp [axMapCtx, Ctx.entry]
    · have hlt : p < m := by omega
      change Ctx.entry ((axMapCtx pre target Δ').snoc (axMap pre target A)) hap hpb = _
      simp only [Ctx.entry, h, ↓reduceDIte]
      exact ih hlt

/-- `axMapCtx` commutes with taking a telescope prefix. -/
theorem axMapCtx_teleTake {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ a m : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → ∀ {ℓ' : Nat}, (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (Φ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a (a + m)) :
    ∀ (n : Nat) (hn : n ≤ m),
      axMapCtx pre target (teleTake Φ n hn) = teleTake (axMapCtx pre target Φ) n hn
  | 0, _ => by rw [teleTake_zero, teleTake_zero]; rfl
  | n + 1, hn => by
    rw [teleTake_succ Φ ⟨n, hn⟩, teleTake_succ (axMapCtx pre target Φ) ⟨n, hn⟩]
    change (axMapCtx pre target (teleTake Φ n (Nat.le_of_succ_le hn))).snoc
        (axMap pre target (teleAt Φ ⟨n, hn⟩)) = _
    rw [axMapCtx_teleTake pre target Φ n (Nat.le_of_succ_le hn), teleTake_entry, teleTake_entry,
      axMapCtx_entry]

/-- `axMapCtx` commutes with reading a telescope position. -/
theorem axMapCtx_teleAt {ζ₀ ζ₁ : Sigs} {ℓ₀ k ℓ a n : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ' : Nat} → (Fin ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a (a + n)) (i : Fin n) :
    teleAt (axMapCtx pre target Δ) i = axMap pre target (teleAt Δ i) := by
  rw [teleTake_entry, teleTake_entry, axMapCtx_entry]

/-- A variable of a telescope prefix reads in the full telescope as its prefix reading, renamed
along the inclusion. -/
theorem ctx_get_teleTake_castLE {ζ : Sigs} {ℓ a n : Nat}
    (G₁ : Ctx ζ ℓ 0 a) (Φ : Ctx ζ ℓ a (a + n)) (m : Nat) (hm : m ≤ n) (v : Var (a + m)) :
    (G₁ ++ Φ).get (v.castLE (Nat.add_le_add_left hm a)) =
      ((G₁ ++ teleTake Φ m hm).get v).rename (Fin.castLE (Nat.add_le_add_left hm a)) := by
  symm
  have hgen : ∀ (d : Nat) {c : Nat} (hac : a ≤ c) (Ψ : Ctx ζ ℓ a (c + d)) (w : Var c),
      ((G₁ ++ (Tele.split hac d Ψ).1).get w).rename (Fin.castLE (Nat.le_add_right c d)) =
        (G₁ ++ Ψ).get (w.castLE (Nat.le_add_right c d)) := by
    intro d; induction d with
    | zero => intro _ _ _ _; exact Expr.rename_id _
    | succ d ihd =>
      intro c hac Ψ w; cases Ψ with
      | nil => omega
      | snoc Ψ' A =>
        have h1 := ihd hac Ψ' w
        have hEq : w.castLE (Nat.le_add_right c (d + 1)) = (w.castLE (Nat.le_add_right c d)).castSucc := Fin.ext rfl
        rw [hEq]
        change ((G₁ ++ (Tele.split hac d Ψ').1).get w).rename _ = ((G₁ ++ Ψ').snoc A).get _
        rw [Ctx.get_castSucc, ← h1, Expr.wk, Expr.wkFrom, Expr.rename_rename]
        congr 1; funext u; apply Fin.ext; simp [Ren.comp, Ren.wkFrom, Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right c d)]
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (Ψ : Ctx ζ ℓ a n₁) (w : Var n₂),
      (G₁ ++ Ψ.castEnd hn).get w = ((G₁ ++ Ψ).get (w.cast hn.symm)).rename (Fin.cast hn) := by
    intro _ _ hn _ _; subst hn; exact (Expr.rename_id _).symm
  unfold teleTake
  have h := hgen (n - m) (Nat.le_add_right a m) (Φ.castEnd (by omega)) v
  rw [hcast (show a + n = a + m + (n - m) by omega)] at h
  have hren : ∀ (e : Expr ζ ℓ (a + n)),
      (e.rename (Fin.cast (show a + n = a + m + (n - m) by omega))).rename
        (Fin.cast (show a + m + (n - m) = a + n by omega)) = e := by
    intro e; rw [Expr.rename_rename]; exact Expr.rename_id e
  have h2 := congrArg (Expr.rename (Fin.cast (show a + m + (n - m) = a + n by omega))) h
  rw [Expr.rename_rename, hren] at h2
  exact h2

/-- The positional renaming `auxToPosRen` restricted to the first `g` written fields is a `.noRec`
substitution from the stage prefix `extMapCtx (params ++ Φ[0:g])` into the auxiliary field context. -/
theorem aux_stagePrefix_substWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let E' := P.E.snoc (.inductive I)
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let perm := (bev.entryDecor a).ctorPerm (.inl (bev.entry a).sort) c
    let Γ_F := I.params.map (Sigs.Prefix.step (sig := .inductive (blockSig P b syn bev)) .refl) ++
      E'.allFieldTele .here Level.param .var (.inr a) c
    ∀ (g : Fin ev.nf),
      let ρ_g : Ren (bev.fe.np + g.val)
          (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
            (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
        auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
          (Nat.add_assoc _ _ _).symm perm
      E'[Γ_F] ⊢[.noRec] (fun v : Var (bev.fe.np + g.val) => .var (ρ_g v)) ⊣
        extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
          teleTake ev.Φ g.val g.isLt.le) := by
  intro I E' ev perm Γ_F
  let I := blockOf P b syn bev
  let E' := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let e := bev.entry a
  let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
  let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
  let arity := e.J.allCtorArity (.inl e.sort) c
  let hnf : arity = ev.nf := (bev.dims_aux_nf a c).symm
  let Γ_F := I.params.map stepSig ++ E'.allFieldTele .here Level.param .var (.inr a) c
  let Γ_src := I.params.map stepSig ++ (blockDecor P b syn bev).srcFields (.inr a) c
  let Γ_stage := I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
  let ρ_full : Ren (bev.fe.np + arity)
      (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
        (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
    auxToPosRen (Nat.le_refl arity) (Nat.add_assoc _ _ _).symm perm
  -- Step 1: `aux_field_exchange_noRec` + `aux_ctxEquivNoRec` give `ρ_full` typed into `Γ_stage`.
  obtain ⟨hExSub, hExEntry⟩ := aux_field_exchange_noRec P b syn bev hlay a c
  have hCtxEq := aux_ctxEquivNoRec P b syn bev hlay a c
  have hExSub_cast : E'[Γ_F] ⊢[.noRec] (fun v : Var (bev.fe.np + ev.nf) => .var (ρ_full (v.cast (congrArg (bev.fe.np + ·) hnf.symm)))) ⊣
      (I.params.map stepSig ++ ((blockDecor P b syn bev).srcFields (.inr a) c).castEnd (congrArg (bev.fe.np + ·) hnf)) := by
    have h1 := substWFR_castCtx (congrArg (bev.fe.np + ·) hnf) hExSub
    have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
        (G₁ ++ G₂).castEnd hn = G₁ ++ G₂.castEnd hn := by intro _ _ hn _ _; subst hn; rfl
    rw [hcastApp (congrArg (bev.fe.np + ·) hnf)] at h1
    exact h1
  have hSub_stage : E'[Γ_F] ⊢[.noRec]
      (fun v : Var (bev.fe.np + ev.nf) => .var (ρ_full (v.cast (congrArg (bev.fe.np + ·) hnf.symm)))) ⊣ Γ_stage := by
    intro v
    have hv := hExSub_cast v
    have hgetEq := ctxEquivNoRec_get (ctxEquivNoRec_symm hCtxEq) v
    have hgetSub := typeEqNoRec_substitution hExSub_cast hgetEq
    exact hgetSub.conv hv
  intro g ρ_g
  have hPrefEq : extMapCtx P b syn bev (bev.fe.paramsUp (b.types.length + syn.registry.length) ++
        teleTake ev.Φ g.val g.isLt.le) =
      I.params.map stepSig ++ teleTake (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le := by
    rw [extMapCtx, axMapCtx_append]
    congr 1
    · simp only [FormerEv.paramsUp, I, blockOf]
      exact axMapCtx_of_prefix stepSig (extTerm P b syn bev) bev.fe.params
    · exact axMapCtx_teleTake stepSig (extTerm P b syn bev) ev.Φ g.val g.isLt.le
  rw [hPrefEq]
  intro v
  let v' : Var (bev.fe.np + ev.nf) := v.castLE (Nat.add_le_add_left g.isLt.le _)
  have hv := hSub_stage v'
  have hρEq : ρ_full (v'.cast (congrArg (bev.fe.np + ·) hnf.symm)) = ρ_g v := by
    simp only [ρ_full, ρ_g, auxToPosRen, v']
    congr 2
  dsimp only at hv
  rw [hρEq] at hv
  rw [ctx_get_teleTake_castLE (I.params.map stepSig) (extMapCtx P b syn bev ev.Φ) g.val g.isLt.le v,
    Expr.rename_subst] at hv
  have hpreEq : Subst.precomp
      (fun w : Var (bev.fe.np + ev.nf) =>
        (Expr.var (ρ_full (w.cast (congrArg (bev.fe.np + ·) hnf.symm))) :
          Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length _))
      (Fin.castLE (Nat.add_le_add_left g.isLt.le _)) =
      fun w : Var (bev.fe.np + g.val) => .var (ρ_g w) := by
    funext w; simp only [Subst.precomp, ρ_full, ρ_g, auxToPosRen]
    congr 3
  rwa [hpreEq] at hv

private theorem auxToPosRen_liftN_param {a k g n₁ n₂ : Nat}
    {hg : g ≤ k} {hkn : a + k = a + n₁ + n₂} (perm : Perm k)
    (j : Nat) (q : Fin a) :
    (auxToPosRen (a := a) hg hkn perm).liftN j ⟨q.val, by have := q.isLt; omega⟩ =
      ⟨q.val, by have := q.isLt; omega⟩ := by
  have hqCast : (⟨q.val, by have := q.isLt; omega⟩ : Var (a + g + j)) =
      (⟨q.val, by have := q.isLt; omega⟩ : Var (a + g)).castAdd j := Fin.ext rfl
  rw [hqCast, ren_liftN_castAdd_apply]
  apply Fin.ext
  simp only [Fin.val_castAdd, auxToPosRen, Fin.val_cast, Perm.invRen, Fin.val_castLE, q.isLt, ↓reduceDIte]

private theorem blockOf_auxCtorWF_ihSub (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs) :
    let I := blockOf P b syn bev
    let E' := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let t' := ev.recTargetFin f
    let Γ_F := I.params.map stepSig ++ E'.allFieldTele .here Level.param .var (.inr a) c
    let ac := (I.auxSorts a).ctors c
    SubstWFR E' .noRec ((bev.fe.params ++ bev.fe.indices t').map stepSig) (Γ_F ++ ac.ihTele f)
      (Fin.append (fun p : Fin bev.fe.np => .var ⟨p.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
        (fun i => ac.ihIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm))) := by
  intro I E' stepSig ev t' Γ_F ac
  let e := bev.entry a
  let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
  let g := ev.recFields[f]
  let ρ_g : Ren (bev.fe.np + g.val)
      (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
        (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
    auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
      (Nat.add_assoc _ _ _).symm perm
  have hSub_prefix := aux_stagePrefix_substWF P b syn bev hlay a c g
  have ⟨hΔ, hconv⟩ := recExit_spec ev g (ev.recFields_get_isRec f)
  have hΓexp_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le] ⊢ ok :=
    bev.fe.exp_to_tele_ctxWF (ev.ctxWF_prefix g.val g.isLt.le)
  have hΓΔ_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le ++ ev.recTele f] ⊢ ok :=
    (bev.fe.exp_to_tele_teleWF hΔ).appendCtxWF hΓexp_wf
  have ⟨uBody, hBody⟩ := pi_body_sort (bev.fe.exp_to_tele hconv.right)
  have ⟨hArgs_tele, _⟩ := famAx_apps_inv P.wf bev.fe hΓΔ_wf t'
    (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (ev.recIndices f) hBody
  have hΔstage := extMap_teleWF P b syn bev hlay hΔ
  have hLift := substWFR_liftN hSub_prefix hΔstage
  rw [ctx_substN_toSubst_eq_renameN ρ_g, Subst.liftN_vars] at hLift
  intro w
  have hw0 := axInst_sound (extAxInst P b syn bev hlay) (hArgs_tele w)
  have hpre : (Env.Prefix.step (E₁ := P.E) (E₂ := P.E) (entry := .inductive I) .refl).sigs = stepSig :=
    sigsPrefix_eq _ _
  simp only [extAxInst, hpre] at hw0
  rw [axMapCtx_append] at hw0
  have hw := hw0.substitution hLift
  have hsubEq : (fun v : Var (bev.fe.np + bev.fe.nidx t') =>
      (extMap P b syn bev (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (ev.recIndices f) v)).subst (fun u => .var (ρ_g.liftN (ev.recArity f) u))) =
      Fin.append (fun p : Fin bev.fe.np => .var ⟨p.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
        (fun i => ac.ihIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm)) := by
    funext v; cases v using Fin.addCases with
    | left q =>
      rw [Fin.append_left, Fin.append_left, Expr.subst_vars]
      dsimp only [paramVars, extMap, axMap]
      rw [Expr.rename.var]
      exact congrArg Expr.var (auxToPosRen_liftN_param perm (ev.recArity f) q)
    | right j =>
      rw [Fin.append_right, Fin.append_right, Expr.subst_vars]
      dsimp only [ac, I, blockOf]
      congr 2
  have hgetEq : (extMap P b syn bev (((bev.fe.params ++ bev.fe.indices t').map
        (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w)).subst
      (fun v => (extMap P b syn bev (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (ev.recIndices f) v)).subst (fun u => .var (ρ_g.liftN (ev.recArity f) u))) =
      (((bev.fe.params ++ bev.fe.indices t').map stepSig).get w).subst
        (Fin.append (fun p : Fin bev.fe.np => .var ⟨p.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
          (fun i => ac.ihIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm))) := by
    rw [hsubEq]; congr 1
    rw [Ctx.get_map, Ctx.get_map]
    exact axMap_of_prefix stepSig (extTerm P b syn bev) _
  have hvalEq := congrFun hsubEq w
  have htyEq : (axMap stepSig (extTerm P b syn bev)
      ((((bev.fe.params ++ bev.fe.indices t').map
        (famAxPrefix P.ζ syn.universes.length (b.types.length + syn.registry.length))).get w).subst
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ev.recIndices f)))).subst (fun u => .var (ρ_g.liftN (ev.recArity f) u)) =
      (((bev.fe.params ++ bev.fe.indices t').map stepSig).get w).subst
        (Fin.append (fun p : Fin bev.fe.np => .var ⟨p.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
          (fun i => ac.ihIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev t').symm))) := by
    rw [← axMap_subst, Expr.subst_subst]
    exact hgetEq
  change DefeqR E' .noRec (Γ_F ++ ac.ihTele f) _ _ _ at hw ⊢
  dsimp only [extMap, ρ_g, CtorEv.recArity] at hvalEq htyEq
  change (axMap stepSig (extTerm P b syn bev) (Fin.append (paramVars bev.fe.np _) (ev.recIndices f) w)).subst
      (fun u => .var ((auxToPosRen _ _ perm).liftN (ev.recExitAux g _).arity u)) = _ at hvalEq
  rw [hvalEq] at hw
  exact (congrArg (DefeqR E' .noRec (Γ_F ++ ac.ihTele f) _ _) htyEq).mp hw

private theorem blockOf_auxCtorWF_ihConv_partAB (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs) :
    let I := blockOf P b syn bev
    let E' := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let e := bev.entry a
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
    let Γ_F := I.params.map stepSig ++ E'.allFieldTele .here Level.param .var (.inr a) c
    let g := ev.recFields[f]
    let jPos := ((blockSig P b syn bev).auxCtors a c).ihFieldPos f
    let ρ_g : Ren (bev.fe.np + g.val)
        (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
          (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
      auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (Nat.add_assoc _ _ _).symm perm
    TypeEqNoRec P.E I Γ_F
      (Γ_F.get ⟨bev.fe.np + jPos.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields, jPos] at *; omega⟩)
      ((extMap P b syn bev (teleAt ev.Φ g)).rename ρ_g) := by
  intro I E' stepSig e ev perm Γ_F g jPos ρ_g
  let arity := e.J.allCtorArity (.inl e.sort) c
  let hnf : arity = ev.nf := (bev.dims_aux_nf a c).symm
  let Γ_src := I.params.map stepSig ++ (blockDecor P b syn bev).srcFields (.inr a) c
  let Γ_stage := I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ
  let ρ_full : Ren (bev.fe.np + arity)
      (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
        (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
    auxToPosRen (Nat.le_refl arity) (Nat.add_assoc _ _ _).symm perm
  obtain ⟨hExSub, hExEntry⟩ := aux_field_exchange_noRec P b syn bev hlay a c
  have hCtxEq := aux_ctxEquivNoRec P b syn bev hlay a c
  have hExSub_cast : E'[Γ_F] ⊢[.noRec] (fun v : Var (bev.fe.np + ev.nf) => .var (ρ_full (v.cast (congrArg (bev.fe.np + ·) hnf.symm)))) ⊣
      (I.params.map stepSig ++ ((blockDecor P b syn bev).srcFields (.inr a) c).castEnd (congrArg (bev.fe.np + ·) hnf)) := by
    have h1 := substWFR_castCtx (congrArg (bev.fe.np + ·) hnf) hExSub
    have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
        (G₁ ++ G₂).castEnd hn = G₁ ++ G₂.castEnd hn := by intro _ _ hn _ _; subst hn; rfl
    rw [hcastApp (congrArg (bev.fe.np + ·) hnf)] at h1
    exact h1
  have hPermInv : perm.toLean jPos = g.cast (bev.dims_aux_nf a c) :=
    perm.left_inv (g.cast (bev.dims_aux_nf a c))
  have hgArity : g.val < (blockSig P b syn bev).allCtorArity (.inr a) c := by
    have h1 := g.isLt; have h2 := bev.dims_aux_nf a c
    dsimp only [blockSig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, e, ev] at h1 h2 ⊢
    omega
  have hnpEq : (blockSig P b syn bev).nparams = bev.fe.np := rfl
  have hA : TypeEqNoRec P.E I Γ_F
      (Γ_F.get ⟨bev.fe.np + jPos.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields, jPos] at *; omega⟩)
      ((Γ_src.get ⟨bev.fe.np + g.val, by rw [hnpEq]; omega⟩).rename ρ_full) := by
    have h1 := hExEntry jPos
    have hgVal : (perm.toLean jPos).val = g.val := congrArg Fin.val hPermInv
    have hIdxEq : (⟨bev.fe.np + (perm.toLean jPos).val, by
        have hlt := (perm.toLean jPos).isLt
        dsimp [blockSig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, e] at hlt ⊢; omega⟩ :
        Var (bev.fe.np + (blockSig P b syn bev).allCtorArity (.inr a) c)) =
        ⟨bev.fe.np + g.val, by omega⟩ :=
      Fin.ext (by simp [hgVal])
    rwa [hIdxEq] at h1
  have hB : TypeEqNoRec P.E I Γ_F
      ((Γ_src.get ⟨bev.fe.np + g.val, by rw [hnpEq]; omega⟩).rename ρ_full)
      ((extMap P b syn bev (teleAt ev.Φ g)).rename ρ_g) := by
    have hgNf : g.val < ev.nf := g.isLt
    have hgetEq := ctxEquivNoRec_get (ctxEquivNoRec_symm hCtxEq) ⟨bev.fe.np + g.val, Nat.add_lt_add_left hgNf bev.fe.np⟩
    have hsub := typeEqNoRec_substitution hExSub_cast hgetEq
    have hL : (((I.params.map stepSig ++ ((blockDecor P b syn bev).srcFields (.inr a) c).castEnd
          (congrArg (bev.fe.np + ·) hnf)).get ⟨bev.fe.np + g.val, by omega⟩).subst
        (fun v : Var (bev.fe.np + ev.nf) => .var (ρ_full (v.cast (congrArg (bev.fe.np + ·) hnf.symm))))) =
        (Γ_src.get ⟨bev.fe.np + g.val, by rw [hnpEq]; omega⟩).rename ρ_full := by
      rw [Expr.subst_vars]
      have hcastGet : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
          (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁)
          (v : Var n₂),
          (I.params.map stepSig ++ G.castEnd hn).get v =
            ((I.params.map stepSig ++ G).get (v.cast hn.symm)).rename (Fin.cast hn) := by
        intro n₁ _ hn G v; subst hn
        have hfid : ∀ x : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁,
            x.rename (Fin.cast (rfl : n₁ = n₁)) = x := fun x => Expr.rename_id x
        simp only [Tele.castEnd, hfid]; rfl
      rw [hcastGet (congrArg (bev.fe.np + ·) hnf), Expr.rename_rename]
      rfl
    have hR : ((Γ_stage.get ⟨bev.fe.np + g.val, by omega⟩).subst
        (fun v : Var (bev.fe.np + ev.nf) => .var (ρ_full (v.cast (congrArg (bev.fe.np + ·) hnf.symm))))) =
        (extMap P b syn bev (teleAt ev.Φ g)).rename ρ_g := by
      rw [Expr.subst_vars]
      have hgetAt : Γ_stage.get ⟨bev.fe.np + g.val, by omega⟩ =
          (extMap P b syn bev (teleAt ev.Φ g)).rename (Fin.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega)) := by
        have h1 : Γ_stage.get ⟨bev.fe.np + g.val, by omega⟩ =
            ((extMapCtx P b syn bev ev.Φ).entry (Nat.le_add_right bev.fe.np g.val) (Nat.add_lt_add_left g.isLt _)).rename
              (Fin.castLE (show bev.fe.np + g.val ≤ bev.fe.np + ev.nf by omega)) := by
          rw [Ctx.get_eq_entry_rename _ _ (bev.fe.np + g.val) (Nat.add_lt_add_left g.isLt _) rfl,
            Ctx.entry_append_right (I.params.map stepSig)
              (extMapCtx P b syn bev ev.Φ) (Nat.zero_le _) (Nat.le_add_right bev.fe.np g.val) (Nat.add_lt_add_left g.isLt _)]
        rw [h1]
        congr 1
        rw [teleTake_entry, extMap, extMapCtx, axMapCtx_entry]
      rw [hgetAt, Expr.rename_rename]
      rfl
    rwa [hL, hR] at hsub
  exact typeEqNoRec_trans hA hB

private theorem blockOf_auxCtorWF_ihConv_partC1 (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort))
    (f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs) :
    let I := blockOf P b syn bev
    let E' := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let e := bev.entry a
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
    let Γ_F := I.params.map stepSig ++ E'.allFieldTele .here Level.param .var (.inr a) c
    let g := ev.recFields[f]
    let ac := (I.auxSorts a).ctors c
    let ρ_g : Ren (bev.fe.np + g.val)
        (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
          (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
      auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (Nat.add_assoc _ _ _).symm perm
    TypeEqNoRec P.E I Γ_F
      ((extMap P b syn bev (teleAt ev.Φ g)).rename ρ_g)
      ((ac.ihTele f).pi
        (((extTerm P b syn bev (ev.recTargetFin f) Level.param).wkClosed).apps
          (Fin.append (fun p : Fin bev.fe.np => .var ⟨p.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
            (fun i => ac.ihIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin f)).symm))))) := by
  intro I E' stepSig e ev perm Γ_F g ac ρ_g
  have hSub_prefix := aux_stagePrefix_substWF P b syn bev hlay a c g
  have ⟨_, hconv⟩ := recExit_spec ev g (ev.recFields_get_isRec f)
  have hconvAt : bev.fe.expEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le] ⊢
      teleAt ev.Φ g ≡
      (ev.recTele f).pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length)
        (ev.recTargetFin f)).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ev.recIndices f))) : .sort (ev.u g) :=
    (ev.ann_conv g).symm.trans hconv
  have hStage := extMap_typeEq P b syn bev hlay (.single ⟨ev.u g, hconvAt⟩)
  have hSub := typeEqNoRec_substitution hSub_prefix hStage
  rw [Expr.subst_vars] at hSub
  have hR : (extMap P b syn bev ((ev.recTele f).pi
      ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length)
        (ev.recTargetFin f)).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ev.recIndices f))))).subst (fun v => .var (ρ_g v)) =
      (ac.ihTele f).pi
        (((extTerm P b syn bev (ev.recTargetFin f) Level.param).wkClosed).apps
          (Fin.append (fun p : Fin bev.fe.np => .var ⟨p.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
            (fun i => ac.ihIndices f (i.cast (blockSig_allNindices_toSortIdx P b syn bev (ev.recTargetFin f)).symm)))) := by
    rw [Expr.subst_vars, extMap, axMap_pi, ctx_pi_rename]
    congr 1
    unfold famAxConst
    have hAppsRen : ∀ {m n k : Nat} (ρ : Ren m n)
        (fn : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length m)
        (xs : Fin k → Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length m),
        (fn.apps xs).rename ρ = (fn.rename ρ).apps (fun i => (xs i).rename ρ) := by
      intro m n k ρ fn xs
      rw [← Expr.subst_vars, Expr.subst_apps, Expr.subst_vars]
      congr 1; funext i; rw [Expr.subst_vars]
    rw [axMap_apps, axMap_const_fam, hAppsRen, Expr.wkClosed_rename]
    congr 1; funext v; cases v using Fin.addCases with
    | left q =>
      rw [Fin.append_left, Fin.append_left]
      dsimp only [paramVars, axMap]
      rw [Expr.rename.var]
      exact congrArg Expr.var (auxToPosRen_liftN_param perm (ev.recArity f) q)
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      dsimp only [ac, I, blockOf, extMap]
      congr 2
  rwa [hR] at hSub

theorem blockOf_auxCtorWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    AuxCtorWF P.E (blockOf P b syn bev) a c := by
  let I := blockOf P b syn bev
  let E' := P.E.snoc (.inductive I)
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  let e := bev.entry a
  let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
  let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
  let Γ_F := I.params.map stepSig ++ E'.allFieldTele .here Level.param .var (.inr a) c
  have hIH_tele : ∀ f : Fin ((blockSig P b syn bev).auxCtors a c).nIhs,
      TeleWFNoRec P.E I (fun _ => True) Γ_F (((I.auxSorts a).ctors c).ihTele f) := by
    intro f
    let g := ev.recFields[f]
    let ρ_g : Ren (bev.fe.np + g.val)
        (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
          (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
      auxToPosRen (hg := Nat.le_of_lt (Nat.lt_of_lt_of_eq g.isLt (bev.dims_aux_nf a c)))
        (Nat.add_assoc _ _ _).symm perm
    have ⟨hΔ, _⟩ := recExit_spec ev g (ev.recFields_get_isRec f)
    have hΔstage := extMap_teleWF P b syn bev hlay hΔ
    have hsub := teleWFR_substN (aux_stagePrefix_substWF P b syn bev hlay a c g) hΔstage
    rwa [ctx_substN_toSubst_eq_renameN ρ_g] at hsub
  refine ⟨hIH_tele, ?_, ?_⟩
  · intro f i
    exact allIndexType_of_substWF P b syn bev hlay (ev.recTargetFin f)
      (fun p => .var ⟨p.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
      (((I.auxSorts a).ctors c).ihIndices f) (blockOf_auxCtorWF_ihSub P b syn bev hlay a c f) i
  · intro f
    let ac := (I.auxSorts a).ctors c
    have hAB := blockOf_auxCtorWF_ihConv_partAB P b syn bev hlay a c f
    have hC1 := blockOf_auxCtorWF_ihConv_partC1 P b syn bev hlay a c f
    have hBeta := extTerm_apps_defeqNoRec P b syn bev hlay (ev.recTargetFin f)
      (fun p => .var ⟨p.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩)
      (ac.ihIndices f) (blockOf_auxCtorWF_ihSub P b syn bev hlay a c f)
    have hC2 := typeEqNoRec_pi_congr (TeleEquivNoRec.of_teleWF (hIH_tele f)) (.single ⟨I.level, hBeta⟩)
    exact typeEqNoRec_trans hAB (typeEqNoRec_trans hC1 hC2)

theorem blockOf_auxSortWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) :
    AuxSortWF P.E (blockOf P b syn bev) a where
  relevance _ := by
    dsimp only [blockOf]
    rw [(bev.entry a).level_eq]
    exact Level.le_imax_iff.mpr fun _ h => h
  params := auxSort_params_typed P b syn bev a
  ctors c := blockOf_auxCtorWF P b syn bev hlay a c

/-! ### Top-Level Block Well-Formedness (`blockOf_wf` & `blockOf_envWF`) -/

/-- **`blockOf_wf`:** The constructed block `blockOf P b syn bev` satisfies
`InductiveBlockWF P.E`. -/
theorem blockOf_wf (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    InductiveBlockWF P.E (blockOf P b syn bev) where
  params := bev.fe.params_wf
  indices s := bev.fe.indices_wf (Fin.castAdd syn.registry.length s)
  ctors s c := blockOf_ctorWF P b syn bev hlay s c
  auxSorts a := blockOf_auxSortWF P b syn bev hlay a

/-- The extended environment `P.E.snoc (.inductive (blockOf P b syn bev))` is well-formed. -/
theorem blockOf_envWF (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    EnvWF (P.E.snoc (.inductive (blockOf P b syn bev))) :=
  .snoc P.wf (.inductive (blockOf_wf P b syn bev hlay))

/-! ### Elimination Permission (`blockOf_recAllowed`) -/

private theorem level_eq_zero_of_pi_sort_zero {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ a : Nat} :
    ∀ {b : Nat} {Γ : Ctx ζ ℓ 0 a} (Δ : Ctx ζ ℓ a b) {B : Expr ζ ℓ b} {uB : Level ℓ},
      (E[Γ] ⊢ ok) →
      TeleWF E (fun _ => True) Γ Δ →
      (E[Γ ++ Δ] ⊢ B : .sort uB) →
      (E[Γ] ⊢ Δ.pi B : .sort .zero) →
      uB = .zero
  | _, _, .nil, _, _, hΓ, .nil, hB, hpi =>
    TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hB hpi)
  | _, Γ, .snoc Δ A, B, uB, hΓ, .snoc hΔ ⟨uA, _, hA⟩, hB, hpi => by
    have hΓΔ : E[Γ ++ Δ] ⊢ ok := TeleWFR.appendCtxWF hΔ hΓ
    have hForall : E[Γ ++ Δ] ⊢ .forallE A B : .sort (uA.imax uB) :=
      Defeq.forallEDF hA hB hB
    have hImax0 : uA.imax uB = .zero :=
      level_eq_zero_of_pi_sort_zero hE Δ hΓ hΔ hForall hpi
    exact (Level.imax_eq_zero_iff uA uB).mp hImax0

private theorem list_idxOf?_getElem_wf {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, l.Nodup → ∀ {i : Nat} (hi : i < l.length), l.idxOf? (l[i]'hi) = some i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: t, _, 0, _ => by simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
  | a :: t, hnd, i + 1, hi => by
    obtain ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
    have hne : (a == t[i]'(by simpa using hi)) = false := by
      cases h : (a == t[i]'(by simpa using hi)) with
      | false => rfl
      | true =>
        have heq := beq_iff_eq.mp h
        exact absurd (heq ▸ List.getElem_mem (by simpa using hi)) hna
    simp only [List.getElem_cons_succ, List.idxOf?_cons, hne, Bool.false_eq_true, ↓reduceIte,
      list_idxOf?_getElem_wf hndt (by simpa using hi), Option.map_some]

private theorem collapseSubst_succ_ord_wf (P : Pred) {ℓ₀ p r : Nat}
    {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (hm : m + 1 ≤ ev.nf)
    (O : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m))
    (hconv : fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ m (Nat.le_of_succ_le hm)] ⊢
      ev.Φw ⟨m, hm⟩ ≡ O : .sort (ev.u ⟨m, hm⟩))
    (hExit : ev.exit ⟨m, hm⟩ = .ordinary O hconv)
    (hle : fe.np + (ev.ordBefore m).length ≤ fe.np + (ev.ordBefore (m + 1)).length)
    (hlt_last : fe.np + (ev.ordBefore m).length < fe.np + (ev.ordBefore (m + 1)).length) :
    collapseSubst P ev (m + 1) hm = fun v : Var (fe.np + (m + 1)) =>
      if hv : v.val < fe.np + m then
        (collapseSubst P ev m (Nat.le_of_succ_le hm) ⟨v.val, hv⟩).rename (Fin.castLE hle)
      else
        .var ⟨fe.np + (ev.ordBefore m).length, hlt_last⟩ := by
  dsimp only [collapseSubst]
  split
  · rfl
  · rename_i _ _ _ _ _ _ h'; rw [hExit] at h'; cases h'

private theorem collapseSubst_succ_rec_wf (P : Pred) {ℓ₀ p r : Nat}
    {fe : FormerEv P.E ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (m : Nat) (hm : m + 1 ≤ ev.nf)
    (arity : Nat)
    (Δ : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m) (fe.np + m + arity))
    (t : Fin (p + r))
    (κ : Fin (fe.nidx t) → Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (fe.np + m + arity))
    (hΔ : TeleWF fe.expEnv (fun _ => True) (fe.paramsUp (p + r) ++ teleTake ev.Φ m (Nat.le_of_succ_le hm)) Δ)
    (hconv : fe.expEnv[fe.paramsUp (p + r) ++ teleTake ev.Φ m (Nat.le_of_succ_le hm)] ⊢
      ev.Φw ⟨m, hm⟩ ≡ Δ.pi ((famAxConst P.ζ ℓ₀ (p + r) t).apps (Fin.append (paramVars fe.np (by omega)) κ)) :
      .sort (ev.u ⟨m, hm⟩))
    (hExit : ev.exit ⟨m, hm⟩ = .recursive arity Δ t κ hΔ hconv)
    (hEq : fe.np + (ev.ordBefore m).length = fe.np + (ev.ordBefore (m + 1)).length) :
    collapseSubst P ev (m + 1) hm = fun v : Var (fe.np + (m + 1)) =>
      let prev := collapseSubst P ev m (Nat.le_of_succ_le hm)
      let Δ' := Ctx.substN prev arity (axMapCtx Sigs.Prefix.refl (collapseTerm P fe) Δ)
      if hv : v.val < fe.np + m then
        (prev ⟨v.val, hv⟩).rename (Fin.cast hEq)
      else
        (Δ'.lam (Metalean.Checker.Value.PUnit.unit (punitHead P) fe.level)).rename (Fin.cast hEq) := by
  dsimp only [collapseSubst]
  split
  · rename_i _ _ h'; rw [hExit] at h'; cases h'
  · rename_i _ _ _ _ _ _ h'; rw [hExit] at h'; cases h'; rfl

private theorem collapseSubst_ordField (P : Pred) {ℓ₀ p r : Nat} {fe : FormerEv P.E ℓ₀ (p + r)}
    {j : Fin (p + r)} (ev : CtorEv fe j) :
    ∀ (m : Nat) (hm : m ≤ ev.nf) (g : Fin ev.nf) (hg : g.val < m) (hord : ev.isRec g = false),
      collapseSubst P ev m hm ⟨fe.np + g.val, by omega⟩ =
        .var ⟨fe.np + (ev.ordBefore g.val).length,
          Nat.add_lt_add_left (Nat.lt_of_lt_of_le (m := (ev.ordBefore (g.val + 1)).length)
            (by
              have hs := ev.ordBefore_succ g
              change (ev.ordBefore (g.val + 1)).length =
                (ev.ordBefore g.val).length + if ev.isRec g then 0 else 1 at hs
              rw [hord] at hs; simp only [Bool.false_eq_true, ↓reduceIte] at hs; omega)
            (by
              have hmono : ∀ a b, a ≤ b → (ev.ordBefore a).length ≤ (ev.ordBefore b).length := by
                intro a b hab
                have : ev.ordBefore a = (ev.ordBefore b).filter (fun i => decide (i.val < a)) := by
                  simp only [CtorEv.ordBefore, List.filter_filter]
                  congr 1; funext x; by_cases h1 : x.val < a <;> by_cases h2 : x.val < b <;>
                    by_cases hr : ev.isRec x <;> simp_all
                  omega
                rw [this]; exact List.length_filter_le _ _
              exact hmono (g.val + 1) m hg)) fe.np⟩
  | 0, _, _, hg, _ => absurd hg (Nat.not_lt_zero _)
  | m + 1, hm, g, hg, hord => by
    cases hExit : ev.exit ⟨m, hm⟩ with
    | ordinary O hconv =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + 1 := by
        have hs := ev.ordBefore_succ ⟨m, hm⟩
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec ⟨m, hm⟩ then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, hExit]
      rw [collapseSubst_succ_ord_wf P ev m hm O hconv hExit (by rw [hlen]; omega) (by rw [hlen]; omega)]
      by_cases hlt : g.val < m
      · have hlt' : fe.np + g.val < fe.np + m := by omega
        simp only [hlt', ↓reduceDIte]
        rw [collapseSubst_ordField P ev m (Nat.le_of_succ_le hm) g hlt hord]
        rfl
      · have hgm : g.val = m := by omega
        simp only [hgm, Nat.lt_irrefl, ↓reduceDIte]
    | recursive arity Δ t' κ hΔ hconv =>
      have hlen : (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length := by
        have hs := ev.ordBefore_succ ⟨m, hm⟩
        change (ev.ordBefore (m + 1)).length = (ev.ordBefore m).length + if ev.isRec ⟨m, hm⟩ then 0 else 1 at hs
        rw [hs]; simp [CtorEv.isRec, hExit]
      rw [collapseSubst_succ_rec_wf P ev m hm arity Δ t' κ hΔ hconv hExit (by rw [hlen])]
      have hlt : g.val < m := by
        by_contra hge
        have hgm : g = ⟨m, hm⟩ := Fin.ext (show g.val = m by omega)
        subst hgm
        have : ev.isRec ⟨m, hm⟩ = true := by simp [CtorEv.isRec, hExit]
        rw [hord] at this; cases this
      have hlt' : fe.np + g.val < fe.np + m := by omega
      simp only [hlt', ↓reduceDIte]
      rw [collapseSubst_ordField P ev m (Nat.le_of_succ_le hm) g hlt hord]
      rfl

private theorem blockOf_recAllowed_subsingleton_ord (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hfield_sc : ∀ g : Fin (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).length,
      syn.Fixed (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)) g ∨
      (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u
        ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩ = .zero)
    (f : Fin (((blockSig P b syn bev).ctors s c).nfields)) :
    (((blockOf P b syn bev).ctors s c).ordinary f).level = .zero ∨
    ∃ i : Fin ((blockSig P b syn bev).nindices s),
      (((blockOf P b syn bev).ctors s c).targetIndices i).isVar = some (bev.fe.np + f.val) := by
  let I := blockOf P b syn bev
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  have hP_len : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOpened := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  have hRetLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  have hArity : syn.arity (Fin.castAdd syn.registry.length s).val = (b.types[s]).indices :=
    (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s).1
  have hNidxEq : bev.fe.nidx (Fin.castAdd syn.registry.length s) = (b.types[s]).indices := by
    have := bev.dims_idx (Fin.castAdd syn.registry.length s)
    omega
  let g := ev.ordFields[f]
  have hgLen : g.val < (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).length := by
    rw [← bev.dims_ctor]; exact g.isLt
  rcases hfield_sc ⟨g.val, hgLen⟩ with hfix | hu0
  · right
    unfold BlockSyn.Fixed at hfix
    obtain ⟨hd, idx, _, hspine, hidxLen, _⟩ := hRetLay
    have hdrop : (syn.ret (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).spine.2.drop b.params = idx := by
      rw [hspine]
      simp [OpenTermH.vars, hP_len]
    rw [hdrop] at hfix
    obtain ⟨iVal, hiLt, hiEq⟩ := List.mem_iff_getElem.mp hfix
    have hiNidx : iVal < bev.fe.nidx (Fin.castAdd syn.registry.length s) := by omega
    let iFin : Fin ((blockSig P b syn bev).nindices s) := ⟨iVal, hiNidx⟩
    obtain ⟨hiDrop, hRead, _⟩ := bev.reads.2.2.2.1 (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)) iFin
    have hElemEq : ((syn.ret (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).spine.2.drop b.params)[iVal]'hiDrop =
        .free ((syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)))[g.val]'hgLen).1 := by
      have : ∀ (l₁ l₂ : List OpenTerm) (hl : l₁ = l₂) (h1 : iVal < l₁.length) (h2 : iVal < l₂.length),
          l₁[iVal]'h1 = l₂[iVal]'h2 := by intro _ _ hl _ _; subst hl; rfl
      exact (this _ _ hdrop hiDrop hiLt).trans hiEq
    rw [hElemEq] at hRead
    simp only [OpenTerm.close] at hRead
    generalize hxe : ev.is iFin = xe at hRead
    cases hRead with
    | free hloc =>
      rename_i v
      have hNodup := hOpened.2.2.2.2.1
      have hxsLen : (syn.P.map Prod.fst ++ (syn.fields (Fin.castAdd syn.registry.length s)
          (c.cast (bev.dims_prim_ctors s))).map Prod.fst).length = bev.fe.np + ev.nf := by
        rw [List.length_append, List.length_map, List.length_map, hP_len, ← bev.dims_ctor, bev.np_eq]
      have hvIdx : localMapT (syn.P.map Prod.fst ++ (syn.fields (Fin.castAdd syn.registry.length s)
          (c.cast (bev.dims_prim_ctors s))).map Prod.fst) (bev.fe.np + ev.nf)
          ((syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)))[g.val]'hgLen).1 =
          some ⟨bev.fe.np + g.val, by omega⟩ := by
        unfold localMapT
        have hpos : (syn.P.map Prod.fst ++ (syn.fields (Fin.castAdd syn.registry.length s)
            (c.cast (bev.dims_prim_ctors s))).map Prod.fst)[bev.fe.np + g.val]'(by omega) =
            ((syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)))[g.val]'hgLen).1 := by
          rw [List.getElem_append_right (by rw [List.length_map, hP_len, bev.np_eq]; omega)]
          simp only [List.getElem_map, List.length_map, hP_len, bev.np_eq, Nat.add_sub_cancel_left]
        have hidx := list_idxOf?_getElem_wf hNodup (i := bev.fe.np + g.val) (by omega)
        rw [hpos] at hidx
        rw [hidx]
        simp [show bev.fe.np + g.val < bev.fe.np + ev.nf by omega]
      rw [hvIdx] at hloc
      cases hloc
      refine ⟨iFin, ?_⟩
      dsimp only [I, blockOf]
      rw [hxe]
      dsimp only [collapseExpr, axMap]
      rw [Expr.subst_var,
        collapseSubst_ordField P ev ev.nf (Nat.le_refl _) g g.isLt (ev.ordFields_get_isRec f),
        Expr.rename.var]
      dsimp only [Expr.isVar, Fin.val_cast]
      exact congrArg some (congrArg (bev.fe.np + ·) (ev.ordBefore_ordFields_get f))
  · left
    exact hu0

private theorem blockOf_recAllowed_subsingleton_rec (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin (blockSig P b syn bev).nsorts) (c : Fin ((blockSig P b syn bev).nctors s))
    (hfield_sc : ∀ g : Fin (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).length,
      syn.Fixed (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)) g ∨
      (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).u
        ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩ = .zero)
    (f : Fin (((blockSig P b syn bev).ctors s c).nrecFields)) :
    (blockOf P b syn bev).level = .zero := by
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  have hP_len : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRetLay := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let g := ev.recFields[f]
  have hgLen : g.val < (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).length := by
    rw [← bev.dims_ctor]; exact g.isLt
  have hnotFix : ¬ syn.Fixed (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)) ⟨g.val, hgLen⟩ := by
    intro hfix
    unfold BlockSyn.Fixed at hfix
    obtain ⟨hd, idx, _, hspine, _, hidxClean⟩ := hRetLay
    have hdrop : (syn.ret (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).spine.2.drop b.params = idx := by
      rw [hspine]; simp [OpenTermH.vars, hP_len]
    rw [hdrop] at hfix
    have hClean := (hidxClean _ hfix).2
    have hRecMem : ((syn.fields (Fin.castAdd syn.registry.length s)
        (c.cast (bev.dims_prim_ctors s)))[g.val]'hgLen).1 ∈
        recIdsBeforeT (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)))
          (syn.exits (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)))
          (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).length := by
      unfold recIdsBeforeT
      rw [List.mem_filterMap]
      refine ⟨⟨g.val, hgLen⟩, List.mem_finRange _, ?_⟩
      simp only [hgLen, ↓reduceIte]
      have hex := bev.reads.2.2.1 (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)) ⟨g.val, hgLen⟩
      dsimp only at hex
      have hgRec := ev.recFields_get_isRec f
      cases hEx : ev.exit g with
      | ordinary _ _ =>
        have : ev.isRec g = false := by simp [CtorEv.isRec, hEx]
        rw [hgRec] at this; cases this
      | recursive _ _ _ _ _ _ =>
        cases hSynEx : syn.exits (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)) ⟨g.val, hgLen⟩ with
        | ordinary =>
          rw [hSynEx, hEx] at hex; exact False.elim hex
        | recursive _ _ => rfl
    have hFreeFalse := hClean _ hRecMem
    simp [OpenTermH.freeIn] at hFreeFalse
  have hu0 : ev.u g = .zero := by
    rcases hfield_sc ⟨g.val, hgLen⟩ with hfix | hu0
    · exact absurd hfix hnotFix
    · exact hu0
  have ⟨hΔ, hconv⟩ := recExit_spec ev g (ev.recFields_get_isRec f)
  have hΓexp_wf : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le] ⊢ ok :=
    bev.fe.exp_to_tele_ctxWF (ev.ctxWF_prefix g.val g.isLt.le)
  have hΔtele := bev.fe.exp_to_tele_teleWF hΔ
  have hΓΔ_wf := hΔtele.appendCtxWF hΓexp_wf
  have hPi0 : bev.fe.teleEnv[bev.fe.paramsUp (b.types.length + syn.registry.length) ++
      teleTake ev.Φ g.val g.isLt.le] ⊢
      (ev.recTele f).pi ((famAxConst P.ζ syn.universes.length (b.types.length + syn.registry.length)
        (ev.recTargetFin f)).apps
        (Fin.append (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ev.recIndices f))) : .sort .zero := by
    rw [← hu0]; exact bev.fe.exp_to_tele hconv.right
  have ⟨uBody, hBody⟩ := pi_body_sort hPi0
  have ⟨_, hBodyLvl⟩ := famAx_apps_inv P.wf bev.fe hΓΔ_wf (ev.recTargetFin f)
    (paramVars bev.fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (ev.recIndices f) hBody
  have hLvlEq : uBody = bev.fe.level :=
    TypeEq.sort_inj (bev.fe.teleEnv_envWF P.wf) hΓΔ_wf hBodyLvl
  change bev.fe.level = .zero
  rw [← hLvlEq]
  exact level_eq_zero_of_pi_sort_zero (bev.fe.teleEnv_envWF P.wf) (ev.recTele f) hΓexp_wf hΔtele hBody hPi0

/-- **`blockOf_recAllowed`:** Every recursor level assignment permitted by `syn.onlyProp`
satisfies `(blockOf P b syn bev).RecAllowed ls l`. -/
theorem blockOf_recAllowed (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ : Nat} (ls : Fin syn.universes.length → Level ℓ) (l : Level ℓ)
    (hPropOnly : syn.onlyProp = true → l = .zero) :
    (blockOf P b syn bev).RecAllowed ls l := by
  let I := blockOf P b syn bev
  cases hop : syn.onlyProp with
  | true =>
    rw [hPropOnly hop]
    exact Or.inr (Level.le_imax_iff.mpr fun _ _ => by simp)
  | false =>
    have ⟨hgt1, heq1⟩ := bev.elimination hop
    have hOneLe : Level.one ≤ I.level → I.RecAllowed ls l := fun h1 =>
      Or.inr (Level.le_imax_iff.mpr fun ν h0 => by
        have h1ν := h1 (Level.eval ν ∘ ls)
        have h0' : I.level.eval (Level.eval ν ∘ ls) = 0 := by rwa [← Level.eval_inst]
        simp only [Level.eval_one] at h1ν
        omega)
    have hne : b.types ≠ [] := hlay.1
    have hpPos : 0 < b.types.length := List.length_pos_of_ne_nil hne
    by_cases h1 : 1 < memberCountT b syn.registry
    · exact hOneLe (hgt1 h1)
    · have hm1 : memberCountT b syn.registry = 1 := by
        unfold memberCountT at h1 ⊢; omega
      have hp1 : b.types.length = 1 := by unfold memberCountT at hm1; omega
      have hr0 : syn.registry.length = 0 := by unfold memberCountT at hm1; omega
      rcases heq1 hm1 with hpos | hzeroCtors | ⟨j0, c0, hnc1, hfields⟩
      · exact hOneLe hpos
      · refine Or.inl (.intro hr0 ?_ ?_)
        · intro s c
          have hnc : (blockSig P b syn bev).nctors s = 0 := by
            dsimp only [blockSig]; rw [bev.dims_prim_ctors s]
            have h0 := hzeroCtors (Fin.castAdd syn.registry.length s)
            simpa only [Fin.val_castAdd] using h0
          exact absurd c.isLt (by omega)
        · intro s c
          have hnc : (blockSig P b syn bev).nctors s = 0 := by
            dsimp only [blockSig]; rw [bev.dims_prim_ctors s]
            have h0 := hzeroCtors (Fin.castAdd syn.registry.length s)
            simpa only [Fin.val_castAdd] using h0
          exact absurd c.isLt (by omega)
      · -- Single-member, single-constructor subsingleton case!
        refine Or.inl (.intro hr0 ?_ ?_)
        · intro s c c'
          have hs0 : (Fin.castAdd syn.registry.length s) = j0 := Fin.ext (by
            have := s.isLt; have := j0.isLt; unfold memberCountT at *; dsimp [blockSig] at *; omega)
          have hnc : (blockSig P b syn bev).nctors s = 1 := by
            have hdp := bev.dims_prim_ctors s
            have hsVal : s.val = j0.val := congrArg Fin.val hs0
            rw [hsVal, hnc1] at hdp; exact hdp
          exact Fin.ext (by have := c.isLt; have := c'.isLt; omega)
        · intro s c
          have hs0 : (Fin.castAdd syn.registry.length s) = j0 := Fin.ext (by
            have := s.isLt; have := j0.isLt; unfold memberCountT at *; dsimp [blockSig] at *; omega)
          have hnc : (blockSig P b syn bev).nctors s = 1 := by
            have hdp := bev.dims_prim_ctors s
            have hsVal : s.val = j0.val := congrArg Fin.val hs0
            rw [hsVal, hnc1] at hdp; exact hdp
          have hc0 : c.cast (bev.dims_prim_ctors s) = c0.cast (by rw [← hs0]; rfl) := by
            apply Fin.eq_of_val_eq
            have hc_lt : c.val < 1 := hnc ▸ c.isLt
            have hc0_lt : c0.val < 1 := hnc1 ▸ c0.isLt
            simp only [Fin.val_cast]; omega
          let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
          have hfield_sc : ∀ g : Fin (syn.fields (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))).length,
              syn.Fixed (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s)) g ∨
              ev.u ⟨g.val, by rw [bev.dims_ctor]; exact g.isLt⟩ = .zero := by
            intro g
            have htrans : ∀ (j' : Fin (memberCountT b syn.registry)) (hj : j' = j0)
                (c' : Fin (ctorsOfT syn.outss j'.val)) (hc' : c' = c0.cast (by rw [hj]))
                (g' : Fin (syn.fields j' c').length),
                syn.Fixed j' c' g' ∨ (bev.ctor j' c').u ⟨g'.val, by rw [bev.dims_ctor]; exact g'.isLt⟩ = .zero := by
              intro j' hj c' hc' g'; subst hj; subst hc'; exact hfields g'
            exact htrans (Fin.castAdd syn.registry.length s) hs0 (c.cast (bev.dims_prim_ctors s)) hc0 g
          exact ⟨blockOf_recAllowed_subsingleton_ord P b syn bev hlay s c hfield_sc,
            blockOf_recAllowed_subsingleton_rec P b syn bev hlay s c hfield_sc⟩

end Model
