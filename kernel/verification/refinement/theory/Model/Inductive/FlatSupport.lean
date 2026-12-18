/-
Copyright (c) 2026 zkSecurity. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Model.Inductive.Collapse
public import Metalean.SetSemantics.Consistency.Extension
public import Metalean.Metatheory.Unique

/-!
# Flat Inductive Block Support

Implements:
- **F1** (`levelOK_of_bound`): `level = .zero ∨ u ≤ level → Level.imax u level ≤ level`
- **F2** (`levelOK_of_pi`): extracts `TeleWF E (Level.imax · level ≤ level) Γ Δ` from
  `E[Γ] ⊢ Δ.pi B : .sort u`, `E[Γ ++ Δ] ⊢ B : .sort level`, and `Level.imax u level ≤ level`
- **N1/F3 helper** (`ctorEv_recTele_levelOK`, `primary_ord_levelOK`, `primary_recursive_teleWF_levelOK`):
  valid for ALL blocks (flat AND nested!)
- **F3** (`setSmall_of_ev`, `flat_setSupported`): proves `(blockOf P b syn bev).SetSmall P.E`
  and `Entry.SetSupported P.E (.inductive (blockOf P b syn bev))` when `syn.registry = []`.
-/

@[expose] public section

namespace Model

open Metalean
open Leap.SessionTheory

/-! ### 1. F1 (`levelOK_of_bound`) and F2 (`levelOK_of_pi`) -/

/-- **F1 (`levelOK_of_bound`):** If `level = 0` or `u ≤ level`, then `imax u level ≤ level`. -/
theorem levelOK_of_bound {ℓ : Nat} {level u : Level ℓ}
    (h : level = .zero ∨ u ≤ level) : Level.imax u level ≤ level := by
  rcases h with rfl | hle
  · exact Level.imax_le_right_of_eq_zero rfl
  · intro ν
    simp only [Level.eval_imax]
    exact Nat.imax_le (hle ν) (Nat.le_refl _)

/-- Monotonicity of `TeleWF` in its level predicate. -/
theorem teleWF_mono {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} {P Q : Level ℓ → Prop}
    (hPQ : ∀ u, P u → Q u) {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b}
    (h : TeleWF E P Γ Δ) : TeleWF E Q Γ Δ := by
  induction h with
  | nil => exact .nil
  | snoc _ hu ih =>
    obtain ⟨u, hPu, ht⟩ := hu
    exact .snoc ih ⟨u, hPQ u hPu, ht⟩

/-- Helper for **F2**: every domain level in `Δ` and the body level `bLvl` are bounded by `u`
at every valuation where `bLvl` is nonzero. -/
theorem pi_tele_levels {ζ : Sigs} {E : Env ζ} {ℓ a : Nat}
    (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 a} (hΓ : E[Γ] ⊢ ok) :
    ∀ {b : Nat} (Δ : Ctx ζ ℓ a b) {B : Expr ζ ℓ b} {u bLvl : Level ℓ},
      (E[Γ] ⊢ Δ.pi B : .sort u) →
      (E[Γ ++ Δ] ⊢ B : .sort bLvl) →
      (∀ ν, bLvl.eval ν ≠ 0 → bLvl.eval ν ≤ u.eval ν) ∧
      TeleWF E (fun v => ∀ ν, bLvl.eval ν ≠ 0 → v.eval ν ≤ u.eval ν) Γ Δ
  | _, .nil, B, u, bLvl, hpi, hB => by
    have heq : u = bLvl := TypeEq.sort_inj hE hΓ (Defeq.uniqTy hE hΓ hpi hB)
    subst heq
    exact ⟨fun _ _ => Nat.le_refl _, .nil⟩
  | _, .snoc Δ₀ A, B, u, bLvl, hpi, hB => by
    have ⟨w, hF⟩ := pi_body_sort (Δ := Δ₀) (B := .forallE A B) hpi
    have ⟨hw_le, hΔ₀⟩ := pi_tele_levels hE hΓ Δ₀ hpi hF
    have hΓΔ₀ : E[Γ ++ Δ₀] ⊢ ok := hΔ₀.appendCtxWF hΓ
    have ⟨l₁, l₂, hA, hB', hw_eq⟩ := Defeq.forallE_ty_inv hF
    have hw_is : w = Level.imax l₁ l₂ := TypeEq.sort_inj hE hΓΔ₀ hw_eq
    have hl₂_is : bLvl = l₂ :=
      TypeEq.sort_inj hE (hΓΔ₀.snoc ⟨_, hA⟩) (Defeq.uniqTy hE (hΓΔ₀.snoc ⟨_, hA⟩) hB hB')
    cases hl₂_is
    subst hw_is
    have hwnz : ∀ ν, bLvl.eval ν ≠ 0 → (Level.imax l₁ bLvl).eval ν ≠ 0 := by
      intro ν hb
      rw [Level.eval_imax, Nat.imax_eq_max hb]
      exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hb) (Nat.le_max_right _ _))
    refine ⟨fun ν hb => ?_, .snoc (teleWF_mono (fun v hv ν hb => hv ν (hwnz ν hb)) hΔ₀) ⟨l₁, ?_, hA⟩⟩
    · have hle := hw_le ν (hwnz ν hb)
      rw [Level.eval_imax, Nat.imax_eq_max hb] at hle
      exact Nat.le_trans (Nat.le_max_right _ _) hle
    · intro ν hb
      have hle := hw_le ν (hwnz ν hb)
      rw [Level.eval_imax, Nat.imax_eq_max hb] at hle
      exact Nat.le_trans (Nat.le_max_left _ _) hle

/-- **F2 (`levelOK_of_pi`):** If `Δ.pi B : .sort u` and `B : .sort level` in a well-formed
environment/context, and `imax u level ≤ level`, then every binder of `Δ` has `imax v level ≤ level`. -/
theorem levelOK_of_pi {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    (hE : EnvWF E) {Γ : Ctx ζ ℓ 0 a} (hΓ : E[Γ] ⊢ ok)
    (Δ : Ctx ζ ℓ a b) {B : Expr ζ ℓ b} {u level : Level ℓ}
    (hpi : E[Γ] ⊢ Δ.pi B : .sort u)
    (hB : E[Γ ++ Δ] ⊢ B : .sort level)
    (hok : Level.imax u level ≤ level) :
    TeleWF E (fun v => Level.imax v level ≤ level) Γ Δ := by
  have ⟨_, hΔ⟩ := pi_tele_levels hE hΓ Δ hpi hB
  refine teleWF_mono (fun v hv ν => ?_) hΔ
  rw [Level.eval_imax]
  by_cases hl : level.eval ν = 0
  · simp [hl]
  · have hvu : v.eval ν ≤ u.eval ν := hv ν hl
    have hul : u.eval ν ≤ level.eval ν := Level.eval_le_of_imax_le hok hl
    exact Nat.imax_le (Nat.le_trans hvu hul) (Nat.le_refl _)

/-! ### 2. Smallness of Primary and Auxiliary Constructor Fields (shared by F3, N1, N4) -/

/-- Every ordinary field of every primary constructor of `blockOf` satisfies `I.LevelOK`. -/
theorem primary_ord_levelOK (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (f : Fin ((blockSig P b syn bev).ctors s c).nfields) :
    (blockOf P b syn bev).LevelOK (((blockOf P b syn bev).ctors s c).ordinary f).level := by
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  exact levelOK_of_bound (ev.bound ev.ordFields[f])

/-- For ANY expanded member `j` (primary OR auxiliary) and any recursive field `f`, the recursive
exit's argument telescope `ev.recTele f` satisfies `TeleWF fe.expEnv (Level.imax · fe.level ≤ fe.level)`. -/
theorem ctorEv_recTele_levelOK {ζ₀ : Sigs} {E₀ : Env ζ₀} (hE₀ : EnvWF E₀) {ℓ₀ p r : Nat}
    {fe : FormerEv E₀ ℓ₀ (p + r)} {j : Fin (p + r)} (ev : CtorEv fe j)
    (f : Fin ev.recFields.length) :
    let g := ev.recFields[f]
    TeleWF fe.expEnv (fun v => Level.imax v fe.level ≤ fe.level)
      (fe.paramsUp (p + r) ++ teleTake ev.Φ g.val g.isLt.le) (ev.recTele f) := by
  intro g
  have ⟨hΔ, hconv⟩ := recExit_spec ev g (ev.recFields_get_isRec f)
  let Γ_exp := fe.paramsUp (p + r) ++ teleTake ev.Φ g.val g.isLt.le
  have hE := fe.teleEnv_envWF hE₀
  have hΓexp_wf : fe.teleEnv[Γ_exp] ⊢ ok := fe.exp_to_tele_ctxWF (ev.ctxWF_prefix g.val g.isLt.le)
  have hΓexpΔ_wf : fe.teleEnv[Γ_exp ++ ev.recTele f] ⊢ ok :=
    (fe.exp_to_tele_teleWF hΔ).appendCtxWF hΓexp_wf
  have hpi : fe.teleEnv[Γ_exp] ⊢ (ev.recTele f).pi
      ((famAxConst ζ₀ ℓ₀ (p + r) (ev.recTargetFin f)).apps
        (Fin.append (paramVars fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
          (ev.recIndices f))) : .sort (ev.u g) :=
    fe.exp_to_tele hconv.right
  have ⟨uBody, hBody⟩ := pi_body_sort hpi
  have ⟨_, hR⟩ := famAx_apps_inv hE₀ fe hΓexpΔ_wf (ev.recTargetFin f)
    (paramVars fe.np (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (ev.recIndices f) hBody
  have huEq : uBody = fe.level := TypeEq.sort_inj hE hΓexpΔ_wf hR
  subst huEq
  have htele := levelOK_of_pi hE hΓexp_wf (ev.recTele f) hpi hBody (levelOK_of_bound (ev.bound g))
  exact fe.tele_to_exp_teleWF htele

/-- Every recursive field telescope of every primary constructor of `blockOf` satisfies
`TeleWF P.E I.LevelOK` over `I.params ++ ordinaryTele` (used by both F3 and N1). -/
theorem primary_recursive_teleWF_levelOK (P : Pred) (b : BlockDecl) (syn : BlockSyn b)
    (bev : BlockEv P b syn) (s : Fin b.types.length) (c : Fin (b.types[s]).ctors.length)
    (f : Fin ((blockSig P b syn bev).ctors s c).nrecFields) :
    let I := blockOf P b syn bev
    TeleWF P.E I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) (((I.ctors s c).recursive f).tele) :=
  primary_recursive_teleWF P b syn bev s c f
    (ctorEv_recTele_levelOK P.wf
      (bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))) f)

/-! ### 3. F3 (`setSmall_of_ev`, `flat_setSupported`) -/

/-- **F3 (`setSmall_of_ev`):** When `syn.registry = []`, `blockOf P b syn bev` is `SetSmall` in `P.E`. -/
theorem setSmall_of_ev (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (hreg : syn.registry = []) :
    (blockOf P b syn bev).SetSmall P.E := by
  let I := blockOf P b syn bev
  have h0 : (blockSig P b syn bev).nnested = 0 := by
    simp [hreg]
  refine ⟨h0, primary_ord_levelOK P b syn bev, ?_⟩
  intro s c f
  let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
  let target := ((blockSig P b syn bev).ctors s c).recursiveTarget f
  let t : Fin (b.types.length + syn.registry.length) := ev.recTargetFin f
  let s' : Fin b.types.length := (blockSig P b syn bev).primarySort h0 target
  have ht_eq : t = Fin.castAdd syn.registry.length s' := by
    have hlt : t.val < b.types.length := by
      have := t.isLt; simp [hreg] at this; exact this
    have htarget : target = .inl ⟨t.val, hlt⟩ := by
      dsimp only [target, blockSig, toSortIdx]
      exact dite_eq_left hlt
    have hs' : s' = ⟨t.val, hlt⟩ := by
      dsimp only [s']
      rw [htarget]
    apply Fin.ext
    simp [hs']
  have hnidx : bev.fe.nidx t = (blockSig P b syn bev).nindices s' := by
    rw [ht_eq]
  refine ⟨primary_recursive_teleWF_levelOK P b syn bev s c f, ?_⟩
  let m : Nat := (blockSig P b syn bev).nparams + ((blockSig P b syn bev).ctors s c).nfields +
    ((blockSig P b syn bev).ctors s c).recursiveArity f
  let idx₀ : Fin ((blockSig P b syn bev).nindices s') → Expr P.ζ syn.universes.length m :=
    fun i => primaryRecIdxPre P b syn bev s c f
      (i.cast ((blockSig P b syn bev).allNindices_eq_nindices h0 target).symm)
  refine ⟨idx₀, ?_, ?_⟩
  · intro i
    rw [primaryRecIdxPre_map_eq P b syn bev s c f i]
    rfl
  · have hpre := primary_recursive_indices_pre P b syn bev s c f
    intro i
    let i_t : Fin (bev.fe.nidx t) := i.cast hnidx.symm
    have hi := hpre (Fin.natAdd bev.fe.np i_t)
    have hget : ((bev.fe.params ++ bev.fe.indices t).get (Fin.natAdd bev.fe.np i_t)).subst
        (Fin.append (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp [blockSig]; omega⟩)
          (fun j : Fin (bev.fe.nidx t) =>
            primaryRecIdxPre P b syn bev s c f (j.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm))) =
      I.indexType Level.param s' (fun p => .var ⟨p.val, by omega⟩) idx₀ i := by
      rw [ctx_get_append_subst]
      unfold Inductive.indexType
      simp only [Expr.instL_param]
      have hproj : ∀ (t₁ t₂ : Fin (b.types.length + syn.registry.length)) (ht : t₁ = t₂)
          (j₁ : Fin (bev.fe.nidx t₁)) (j₂ : Fin (bev.fe.nidx t₂)) (hj : j₁.val = j₂.val)
          (f₁ : Fin (bev.fe.nidx t₁) → Expr P.ζ syn.universes.length m)
          (f₂ : Fin (bev.fe.nidx t₂) → Expr P.ζ syn.universes.length m)
          (hf : ∀ (k₁ : Fin (bev.fe.nidx t₁)) (k₂ : Fin (bev.fe.nidx t₂)), k₁.val = k₂.val → f₁ k₁ = f₂ k₂),
          ((bev.fe.indices t₁).proj j₁).subst
              (Fin.append (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp [m, blockSig]; omega⟩)
                (fun prev => f₁ (prev.castLE j₁.isLt.le))) =
            ((bev.fe.indices t₂).proj j₂).subst
              (Fin.append (fun p : Fin bev.fe.np => Expr.var ⟨p.val, by dsimp [m, blockSig]; omega⟩)
                (fun prev => f₂ (prev.castLE j₂.isLt.le))) := by
        intro t₁ t₂ ht j₁ j₂ hj f₁ f₂ hf
        subst ht
        have : j₁ = j₂ := Fin.ext hj
        subst this
        congr 1
        funext v
        cases v using Fin.addCases with
        | left p => simp [Fin.append_left]
        | right k =>
          simp only [Fin.append_right]
          exact hf _ _ rfl
      exact hproj t (Fin.castAdd syn.registry.length s') ht_eq i_t i rfl _ _
        (fun k₁ k₂ hk => congrArg (primaryRecIdxPre P b syn bev s c f) (Fin.ext hk))
    have hval : primaryRecIdxPre P b syn bev s c f
        (i_t.cast (blockSig_allNindices_toSortIdx P b syn bev t).symm) = idx₀ i :=
      congrArg (primaryRecIdxPre P b syn bev s c f) (Fin.ext rfl)
    rw [Fin.append_right] at hi
    rw [hval, hget] at hi
    exact hi

/-- Flat-block branch of `block_supported`: `Entry.SetSupported P.E (.inductive (blockOf ...))`. -/
theorem flat_setSupported (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (hreg : syn.registry = []) :
    Entry.SetSupported P.E (.inductive (blockOf P b syn bev)) :=
  Or.inl (setSmall_of_ev P b syn bev hreg)

end Model
