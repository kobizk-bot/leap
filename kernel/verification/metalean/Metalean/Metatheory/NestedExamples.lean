/-
Copyright (c) 2026 Jeremy Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Chen
-/
module

public import Metalean.Typing.Env.Defs
public import Metalean.Syntax.Structure
public import Metalean.Metatheory.SubjectReduction
import Metalean.Typing.Substitution

@[expose] public section

/-!
# Certified Nested Inductive Examples

Well-formed environments (`EnvWF`) exercising the certified nested inductive calculus `(M1)`–`(M10)`
and `IsStructure.projectable`:

1. `treeEnv`: `List` and `Tree` with `node : List Tree → Tree`.
2. `boxWrapEnv`: universe-polymorphic one-field structure `Box.{u} (A : Sort u) : Sort u`
   (certified via `IsStructure.projectable`) and nested `Wrap.{u}` with `wrap : Box.{u} Wrap → Wrap`.
3. `forestEnv`: `List`, parameterized nested `PTree (A : Type) : Type`, and `Forest` nested
   through the nested container `PTree` (with two mutually recursive auxiliary views
   `PTree Forest` and `List (PTree Forest)`).
4. Edge examples from `lab/ideas/kernel-soundness/nested-inductive-metatheory.md`:
   - `bigIxEnv`: `BigIx : Type 1 → Type` (unrestricted index universe `(M2)`);
   - `rgTreeEnv`: `RGBox.{u}` and `RGTree.{u}` with `node : (Prop → RGBox.{u} RGTree) → RGTree`
     (unrestricted recursive-field binder universe `(M4)`);
   - `propTEnv`: `PropBox (P : Prop) : Type` and `PropT : Prop` with `node : PropBox PropT → PropT`
     (unequal outer and container result levels permitted by `(M6)`);
   - `voidBEnv`: empty `Prop` container `VoidP (X : Type) : Prop` inside `VoidB : Type`
     (vacuous `(M6)` when `auxNctors = 0`).
5. `negEnv`: `False`, `Neg (X : Type) : Type | mk : (X → False) → Neg X`, and
   `NegB : Type | node : Neg NegB → NegB` with zero IH slots, showing the negative-container
   example satisfies `(M1)`–`(M10)`.
6. `funTreeEnv`: `FunBox (A X : Type) : Type | mk : (A → X) → FunBox A X` and
   `FunTree (A : Type) : Type | node : (A → FunBox A (FunTree A)) → FunTree A`,
   exercising an auxiliary IH slot with an inner binder (`ihArity = 1`).
7. `ixTreeEnv`: indexed container `IxList (X : Type) : Prop → Type` (`inil`, `icons`)
   nested in `IxTree : Type | node : (P : Prop) → IxList IxTree P → IxTree`,
   exercising a constructor-bearing auxiliary view over an indexed container
   (`auxNindices = 1`, `auxNctors = 2`, non-empty `ihIndices`).
8. `rollPEnv`: `True : Prop | intro : True` and `P : Prop → Prop | roll : P (P True) → P True`,
   exercising `(M4)` at `nnested = 0` with a recursive target index mentioning the current former.
9. `boxWrap_structAuxIota` / `boxWrap_structAuxIota_beta`: Corollary 2.10
   (`WHRed.structAuxIota_defeq`) instantiated as a concrete computation on `boxWrapEnv`.
-/

namespace Metalean.NestedExamples

open CategoryTheory

noncomputable section

/-! ### Helper constructors -/

abbrev fin1 {α : Sort _} (x : α) : Fin 1 → α := fun _ => x

abbrev fin2 {α : Sort _} (x y : α) : Fin 2 → α
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

theorem noSelf_ind_here {ζ : Sigs} {ι : IndSig} {ℓ n : Nat}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr (ζ.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι.nindices s) → Expr (ζ.snoc (.inductive ι)) ℓ n}
    (hps : ∀ p, (ps p).NoSelfCtorRecr) (his : ∀ i, (is i).NoSelfCtorRecr) :
    (Expr.ind Head.here s ls ps is).NoSelfCtorRecr :=
  ⟨hps, his⟩

theorem noSelf_ind_there {ζ : Sigs} {ι ι' : IndSig} {ℓ n : Nat}
    {η : Head ζ (.inductive ι')} {s : Fin ι'.nsorts} {ls : Fin ι'.nlevels → Level ℓ}
    {ps : Fin ι'.nparams → Expr (ζ.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι'.nindices s) → Expr (ζ.snoc (.inductive ι)) ℓ n}
    (hps : ∀ p, (ps p).NoSelfCtorRecr) (his : ∀ i, (is i).NoSelfCtorRecr) :
    (Expr.ind (.there η) s ls ps is).NoSelfCtorRecr :=
  ⟨hps, his⟩

theorem teleNil {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
    {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 n} :
    TeleWFR E K P Γ (Tele.nil : Ctx ζ ℓ n n) :=
  Tele.Forall.nil

theorem teleSnoc {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n m : Nat}
    {P : Level ℓ → Prop} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m} {t : Expr ζ ℓ m}
    (hΔ : TeleWFR E K P Γ Δ) (u : Level ℓ) (hP : P u)
    (ht : E[Γ ++ Δ] ⊢[K] t : .sort u) :
    TeleWFR E K P Γ (Tele.snoc Δ t) :=
  Tele.Forall.snoc hΔ ⟨u, hP, ht⟩

theorem idxZero {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {s : Fin ι.nsorts} (h0 : ι.nindices s = 0)
    {ls : Fin ι.nlevels → Level ℓ} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices s) → Expr ζ ℓ n} :
    I.IdxWF E Γ s ls ps is :=
  fun i => Fin.elim0 (i.cast h0)

theorem level_one_le_imax_one {ℓ m : Nat} {ls : Fin m → Level ℓ} :
    (Level.one : Level ℓ) ≤ Level.one.imax ((Level.one : Level m){ls}) :=
  Level.le_imax_iff.mpr fun ν h => by simp [Level.eval_inst] at h

theorem level_param0_le_imax_self :
    (Level.param (0 : Param 1)) ≤
      (Level.param (0 : Param 1)).imax ((Level.param (0 : Param 1)){fin1 (Level.param (0 : Param 1))}) :=
  Level.le_imax_iff.mpr fun ν h => by simpa [Level.eval_inst, fin1] using h

theorem env_get_here {ζ : Sigs} {sig : Sig} (E : Env ζ) (e : Entry ζ sig) :
    (E.snoc e).get .here = e.map (.step .refl) := rfl

theorem env_get_there {ζ : Sigs} {sig sig' : Sig} (E : Env ζ) (e : Entry ζ sig')
    (η : Head ζ sig) :
    (E.snoc e).get (.there η) = (E.get η).map (.step .refl) := rfl

theorem indHere {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {s : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : ∀ p, DefeqNoRec E₀ I Γ (ps p) (ps p)
      (((E₀.snoc (.inductive I)).get .here).block.paramType ls ps p))
    (his : ∀ i, DefeqNoRec E₀ I Γ (is i) (is i)
      (((E₀.snoc (.inductive I)).get .here).block.indexType ls s ps is i)) :
    DefeqNoRec E₀ I Γ (.ind .here s ls ps is) (.ind .here s ls ps is)
      (.sort I.level{ls}) :=
  DefeqR.indDF (η := .here) hps his rfl

theorem indThere {ζ₀ : Sigs} {ι ι' : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {η : Head ζ₀ (.inductive ι')} {s : Fin ι'.nsorts} {ls : Fin ι'.nlevels → Level ℓ}
    {ps : Fin ι'.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {is : Fin (ι'.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hps : ∀ p, DefeqNoRec E₀ I Γ (ps p) (ps p)
      (((E₀.snoc (.inductive I)).get (.there η)).block.paramType ls ps p))
    (his : ∀ i, DefeqNoRec E₀ I Γ (is i) (is i)
      (((E₀.snoc (.inductive I)).get (.there η)).block.indexType ls s ps is i)) :
    DefeqNoRec E₀ I Γ (.ind (.there η) s ls ps is) (.ind (.there η) s ls ps is)
      (.sort (E₀.get η).block.level{ls}) := by
  simpa [env_get_there, Entry.block_map, Inductive.map] using
    DefeqR.indDF (η := .there η) hps his trivial

theorem entry_block_inductive {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) :
    (Entry.inductive I).block = I := rfl

theorem entry_map_inductive {ζ₁ ζ₂ : Sigs} {ι : IndSig} (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ ι) :
    (Entry.inductive I).map pre = Entry.inductive (I.map pre) := rfl

theorem inductive_map_ctors {ζ₁ ζ₂ : Sigs} {ι : IndSig} (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ ι)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    (I.map pre).ctors s c = (I.ctors s c).map pre := rfl

theorem inductive_map_auxSorts {ζ₁ ζ₂ : Sigs} {ι : IndSig} (pre : ζ₁ ⟶ ζ₂) (I : Inductive ζ₁ ι)
    (a : Fin ι.nnested) :
    (I.map pre).auxSorts a = (I.auxSorts a).map pre := rfl

theorem head_map_refl {ζ : Sigs} {sig : Sig} (η : Head ζ sig) : η.map .refl = η := rfl

theorem head_map_step {ζ₁ ζ₂ : Sigs} {sig sig' : Sig} (pre : ζ₁ ⟶ ζ₂) (η : Head ζ₁ sig) :
    η.map (.step (sig := sig') pre) = .there (η.map pre) := rfl

theorem ctx_instL_nil {ζ : Sigs} {ℓ ℓ' a : Nat} (ls : Param ℓ → Level ℓ') :
    ((Tele.nil : Ctx ζ ℓ a a){ls}) = Tele.nil := rfl

theorem ctx_instL_snoc {ζ : Sigs} {ℓ ℓ' a b : Nat} (ls : Param ℓ → Level ℓ')
    (Δ : Ctx ζ ℓ a b) (t : Expr ζ ℓ b) :
    ((Tele.snoc Δ t){ls}) = Tele.snoc (Δ{ls}) (t{ls}) := rfl

theorem ctx_substN_succ {ζ : Sigs} {ℓ m n k : Nat} (σ : Subst ζ ℓ m n)
    (Δ : Ctx ζ ℓ m (m + k)) (t : Expr ζ ℓ (m + k)) :
    Ctx.substN σ (k + 1) (Tele.snoc Δ t) = Tele.snoc (Ctx.substN σ k Δ) (t.subst (σ.liftN k)) := rfl

theorem auxLevels_here {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (a : Fin ι.nnested) :
    ((E₀.snoc (.inductive I)).get .here).block.auxLevels a Level.param =
      (I.auxSorts a).levels := by
  funext k
  simp [Inductive.auxLevels, env_get_here, entry_map_inductive, entry_block_inductive,
    inductive_map_auxSorts, AuxSort.map]

theorem auxParams_here_ps {ζ₀ : Sigs} {ι : IndSig} {n : Nat} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (a : Fin ι.nnested) (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) :
    ((E₀.snoc (.inductive I)).get .here).block.auxParams .here a Level.param ps =
      fun q => ((I.auxSorts a).params q).subst ps := by
  funext q
  simp only [Inductive.auxParams, env_get_here, entry_map_inductive, entry_block_inductive,
    inductive_map_auxSorts, AuxSort.map, Expr.instL_param]
  have h := Expr.instSelf_prefix_liftSelf (pre₀ := .refl) ((I.auxSorts a).params q)
  simp only [Sigs.Prefix.trans, head_map_refl, Expr.map_eq_mapHead] at h
  rw [h]
  have hid : (Sigs.Prefix.refl (ζ := ζ₀.snoc (.inductive ι))).toHeadRen = HeadRen.id := by
    ext sig h; rfl
  rw [hid, Expr.mapHead_id]

theorem auxParams_here {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (a : Fin ι.nnested) :
    ((E₀.snoc (.inductive I)).get .here).block.auxParams .here a Level.param .var =
      (I.auxSorts a).params := by
  rw [auxParams_here_ps]
  funext q
  exact Expr.subst_id _

theorem allFieldTele_here_aux {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    (E₀.snoc (.inductive I)).allFieldTele .here Level.param .var (.inr a) c =
      ((((E₀.get (I.auxSorts a).head).block.map (.step .refl)).ctors (I.auxSorts a).sort
          (c.cast (I.auxSorts a).nctors_eq.symm)).fieldTele
        ((E₀.get (I.auxSorts a).head).block.map (.step .refl))
        (.there (I.auxSorts a).head) (I.auxSorts a).levels (I.auxSorts a).params).castEnd
        (by
          have h := (I.auxSorts a).ctorArity_eq c
          dsimp only at h
          dsimp only [IndSig.allCtorNfields, IndSig.allCtorNrecFields]
          rw [h.1, h.2]) := by
  dsimp only [Env.allFieldTele]
  rw [auxLevels_here, auxParams_here]
  simp only [env_get_here, entry_map_inductive, entry_block_inductive,
    inductive_map_auxSorts, AuxSort.map, env_get_there, Entry.block_map,
    head_map_step, head_map_refl]

theorem sortType_here_inl {ζ₀ : Sigs} {ι : IndSig} {n : Nat} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (s₀ : Fin ι.nsorts) (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n)
    (is : Fin (ι.nindices s₀) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) :
    ((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inl s₀) Level.param ps is =
      .ind .here s₀ Level.param ps is := rfl

theorem sortType_here_inr {ζ₀ : Sigs} {ι : IndSig} {n : Nat} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (a : Fin ι.nnested) (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n)
    (is : Fin (ι.auxNindices a) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels n) :
    ((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) Level.param ps is =
      .ind (.there (I.auxSorts a).head) (I.auxSorts a).sort (I.auxSorts a).levels
        (fun q => ((I.auxSorts a).params q).subst ps)
        (fun i => is (i.cast (I.auxSorts a).nindices_eq)) := by
  dsimp only [Inductive.sortType]
  rw [auxLevels_here, auxParams_here_ps]
  simp only [env_get_here, entry_map_inductive, entry_block_inductive,
    inductive_map_auxSorts, AuxSort.map, head_map_step, head_map_refl]

theorem typeEq_of_eq {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {t₁ t₂ : Expr ζ ℓ n} (u : Level ℓ)
    (heq : t₁ = t₂) (h : E[Γ] ⊢[K] t₂ : .sort u) :
    TypeEqR E K Γ t₁ t₂ :=
  heq.symm ▸ .single ⟨u, h⟩

theorem fin1_eq {α : Sort _} (f g : Fin 1 → α) (h0 : f 0 = g 0) : f = g := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => exact h0

theorem var0_1 {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ : Nat}
    (u : Level ℓ) :
    E[Tele.nil.snoc (.sort u)] ⊢[K] .var ⟨0, by decide⟩ : .sort u := by
  have h : E[Tele.nil.snoc (.sort u)] ⊢[K]
      .var ⟨0, by decide⟩ : Ctx.get ⟨0, by decide⟩ (Tele.nil.snoc (.sort u)) :=
    DefeqR.var (by simpa [Ctx.get, Expr.wk, Expr.wkFrom] using DefeqR.sortDF)
  simpa [Ctx.get, Expr.wk, Expr.wkFrom] using h

theorem var0_2 {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ : Nat}
    (u : Level ℓ) (A : Expr ζ ℓ 1) :
    E[(Tele.nil.snoc (.sort u)).snoc A] ⊢[K] .var ⟨0, by decide⟩ : .sort u := by
  have h : E[(Tele.nil.snoc (.sort u)).snoc A] ⊢[K]
      .var ⟨0, by decide⟩ : Ctx.get ⟨0, by decide⟩ ((Tele.nil.snoc (.sort u)).snoc A) :=
    DefeqR.var (by simpa [Ctx.get, Expr.wk, Expr.wkFrom] using DefeqR.sortDF)
  simpa [Ctx.get, Expr.wk, Expr.wkFrom] using h

theorem var1_2 {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ : Nat}
    (u : Level ℓ) (A : Expr ζ ℓ 0) :
    E[(Tele.nil.snoc A).snoc (.sort u)] ⊢[K] .var ⟨1, by decide⟩ : .sort u := by
  have h : E[(Tele.nil.snoc A).snoc (.sort u)] ⊢[K]
      .var ⟨1, by decide⟩ : Ctx.get ⟨1, by decide⟩ ((Tele.nil.snoc A).snoc (.sort u)) :=
    DefeqR.var (by simpa [Ctx.get, Expr.wk, Expr.wkFrom] using DefeqR.sortDF)
  simpa [Ctx.get, Expr.wk, Expr.wkFrom] using h

theorem var1_3 {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ : Nat}
    (u : Level ℓ) (A : Expr ζ ℓ 0) (B : Expr ζ ℓ 2) :
    E[((Tele.nil.snoc A).snoc (.sort u)).snoc B] ⊢[K] .var ⟨1, by decide⟩ : .sort u := by
  have h : E[((Tele.nil.snoc A).snoc (.sort u)).snoc B] ⊢[K]
      .var ⟨1, by decide⟩ : Ctx.get ⟨1, by decide⟩ (((Tele.nil.snoc A).snoc (.sort u)).snoc B) :=
    DefeqR.var (by simpa [Ctx.get, Expr.wk, Expr.wkFrom] using DefeqR.sortDF)
  simpa [Ctx.get, Expr.wk, Expr.wkFrom] using h

theorem var0_3 {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ : Nat}
    (u : Level ℓ) (A : Expr ζ ℓ 1) (B : Expr ζ ℓ 2) :
    E[((Tele.nil.snoc (.sort u)).snoc A).snoc B] ⊢[K] .var ⟨0, by decide⟩ : .sort u := by
  have h : E[((Tele.nil.snoc (.sort u)).snoc A).snoc B] ⊢[K]
      .var ⟨0, by decide⟩ : Ctx.get ⟨0, by decide⟩ (((Tele.nil.snoc (.sort u)).snoc A).snoc B) :=
    DefeqR.var (by simpa [Ctx.get, Expr.wk, Expr.wkFrom] using DefeqR.sortDF)
  simpa [Ctx.get, Expr.wk, Expr.wkFrom] using h

theorem defeq_var_of {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} (v : Fin n) {t : Expr ζ ℓ n} {u : Level ℓ}
    (heq : Ctx.get v Γ = t) (ht : E[Γ] ⊢[K] t : .sort u) :
    E[Γ] ⊢[K] .var v : t :=
  heq ▸ DefeqR.var (heq.symm ▸ ht)

local macro "simp_ih" : tactic =>
  `(tactic| (
    dsimp
    rw [allFieldTele_here_aux]
    try rw [sortType_here_inl]
    try rw [sortType_here_inr]
    simp [Ctor.fieldTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux,
      Ctor.recursiveFieldTeleAux, Ctor.ordinaryTele, Ctor.ordinaryTeleAux,
      RecField.instantiatedType, RecField.instantiatedTelescope, RecField.instantiatedIndices,
      Inductive.sortType, Inductive.auxLevels, Inductive.auxParams,
      env_get_here, env_get_there,
      entry_map_inductive, entry_block_inductive, Entry.block_map,
      inductive_map_ctors, inductive_map_auxSorts,
      head_map_refl, head_map_step, ctx_instL_nil, ctx_instL_snoc, ctx_substN_succ,
      AuxSort.map, Ctor.map, Field.map, RecField.map,
      Sigs.Prefix.toHeadRen, HeadRen.liftSelf, Ctx.get, Ctx.substN, Ctx.ofTypes,
      Expr.wk, Expr.wkFrom, Expr.rename.var, Expr.rename.sort, Expr.rename.ind,
      Expr.rename.forallE, Expr.rename.app, Expr.wkN_eq_rename, Subst.liftN]))

local macro "close_ind_eq" : tactic =>
  `(tactic| (
    simp_ih
    try simp [IndSig.allCtorNfields, IndSig.allCtorNrecFields, fin1, fin2]
    repeat (first
      | exact rfl
      | exact funext (fun x => Fin.elim0 x)
      | apply And.intro
      | (apply fin1_eq; simp [fin1]))))

/-! ### 1. `List (A : Type) : Type` and `Tree : Type | node : List Tree → Tree` -/

abbrev listSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 2
  ctors := fin1 (fin2
    ⟨0, 0, Fin.elim0, Fin.elim0⟩
    ⟨1, 1, fin1 0, fin1 (.inl 0)⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev listBlock {ζ : Sigs} : Inductive ζ listSig where
  level := .one
  params := Tele.snoc Tele.nil (.sort .one)
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩
    | ⟨0, _⟩, ⟨1, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [listSig]; omega⟩, .one⟩,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

theorem listBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveBlockWF E (listBlock (ζ := ζ)) where
  params := teleSnoc teleNil (.succ .one) trivial .sortDF
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, idxZero rfl⟩
    | ⟨0, _⟩, ⟨1, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
         fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
         idxZero rfl⟩
  auxSorts := fun a => Fin.elim0 a

abbrev listEnv : Env (Sigs.nil.snoc (.inductive listSig)) :=
  Env.nil.snoc (.inductive listBlock)

theorem listEnv_wf : EnvWF listEnv :=
  .snoc .nil (.inductive (listBlock_wf .nil))

abbrev treeSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 2
  auxCtors := fin1 (fin2
    ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
    ⟨1, 1, 2, fin2 ⟨0, by decide⟩ ⟨1, by decide⟩, fin2 0 0, fin2 (.inl 0) (.inr 0)⟩)

abbrev treeBlock : Inductive (Sigs.nil.snoc (.inductive listSig)) treeSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := listSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq
          | ⟨0, _⟩ => ⟨rfl, rfl⟩
          | ⟨1, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f,
              fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => ⟨fun | ⟨0, _⟩ => Tele.nil | ⟨1, _⟩ => Tele.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i,
              fun | ⟨0, _⟩ => Tele.Forall.nil | ⟨1, _⟩ => Tele.Forall.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i⟩
      }

theorem treeBlock_wf : InductiveBlockWF listEnv treeBlock where
  params := teleNil
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
         idxZero rfl⟩
  auxSorts
    | ⟨0, _⟩ => {
        relevance := fun _ => level_one_le_imax_one
        params
          | ⟨0, _⟩ => by
              dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
              exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => {
              ihTele
                | ⟨0, _⟩ => teleNil
                | ⟨1, _⟩ => teleNil
              ihIndices
                | ⟨0, _⟩ => fun i => Fin.elim0 i
                | ⟨1, _⟩ => fun i => Fin.elim0 i
              ihConv
                | ⟨0, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih; exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
                | ⟨1, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih
                    refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
            }
      }

abbrev treeEnv := listEnv.snoc (.inductive treeBlock)

theorem treeEnv_wf : EnvWF treeEnv :=
  .snoc listEnv_wf (.inductive treeBlock_wf)

/-! ### 2. Structure-with-eta container `Box.{u} (A : Sort u) : Sort u` and `Wrap.{u}` -/

abbrev boxSig : IndSig where
  nlevels := 1
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨1, 0, Fin.elim0, Fin.elim0⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev boxBlock {ζ : Sigs} : Inductive ζ boxSig where
  level := Level.param 0
  params := Tele.snoc Tele.nil (.sort (Level.param 0))
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [boxSig]; omega⟩, Level.param 0⟩,
         fun f => Fin.elim0 f,
         fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

theorem boxBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveBlockWF E (boxBlock (ζ := ζ)) where
  params := teleSnoc teleNil (.succ (Level.param 0)) trivial .sortDF
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
         fun f => Fin.elim0 f,
         idxZero rfl⟩
  auxSorts := fun a => Fin.elim0 a

/-- Universe-polymorphic `Box.{u} (A : Sort u) : Sort u` is a structure under `IsStructure.projectable`. -/
theorem boxBlock_isStructure {ζ : Sigs} : (boxBlock (ζ := ζ)).IsStructure 0 0 where
  ctor_unique := fun ⟨0, _⟩ => rfl
  no_nested := rfl
  no_indices := inferInstanceAs (IsEmpty (Fin 0))
  no_recursive := fun ⟨0, _⟩ ⟨0, _⟩ => inferInstanceAs (IsEmpty (Fin 0))
  projectable
    | ⟨0, _⟩ => Level.le_imax_iff.mpr fun _ h => h

abbrev boxEnv : Env (Sigs.nil.snoc (.inductive boxSig)) :=
  Env.nil.snoc (.inductive boxBlock)

theorem boxEnv_wf : EnvWF boxEnv :=
  .snoc .nil (.inductive (boxBlock_wf .nil))

abbrev wrapSig : IndSig where
  nlevels := 1
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 1
  auxCtors := fin1 (fin1 ⟨1, 0, 1, fin1 ⟨0, by decide⟩, fin1 0, fin1 (.inl 0)⟩)

abbrev wrapBlock : Inductive (Sigs.nil.snoc (.inductive boxSig)) wrapSig where
  level := Level.param 0
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := boxSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := fin1 (Level.param 0)
        params := fin1 (.ind .here 0 (fin1 (Level.param 0)) Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ =>
              ⟨fun _ => Tele.nil, fun _ => fun i => Fin.elim0 i,
               fun _ => Tele.Forall.nil, fun _ => fun i => Fin.elim0 i⟩
      }

theorem wrapBlock_wf : InductiveBlockWF boxEnv wrapBlock where
  params := teleNil
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
         idxZero rfl⟩
  auxSorts
    | ⟨0, _⟩ => {
        relevance := fun _ => level_param0_le_imax_self
        params
          | ⟨0, _⟩ => by
              dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
              simp
              exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
        ctors
          | ⟨0, _⟩ => {
              ihTele
                | ⟨0, _⟩ => teleNil
              ihIndices
                | ⟨0, _⟩ => fun i => Fin.elim0 i
              ihConv
                | ⟨0, _⟩ => by
                    refine typeEq_of_eq (Level.param 0) (by close_ind_eq) ?_
                    simp_ih
                    exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
            }
      }

abbrev boxWrapEnv := boxEnv.snoc (.inductive wrapBlock)

theorem boxWrapEnv_wf : EnvWF boxWrapEnv :=
  .snoc boxEnv_wf (.inductive wrapBlock_wf)

/-! ### 3. Nested container that is itself nested: `PTree (A : Type) : Type` and `Forest : Type` -/

abbrev ptreeSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨1, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 2
  auxCtors := fin1 (fin2
    ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
    ⟨1, 1, 2, fin2 ⟨0, by decide⟩ ⟨1, by decide⟩, fin2 0 0, fin2 (.inl 0) (.inr 0)⟩)

abbrev ptreeBlock : Inductive (Sigs.nil.snoc (.inductive listSig)) ptreeSig where
  level := .one
  params := Tele.snoc Tele.nil (.sort .one)
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [ptreeSig]; omega⟩, .one⟩,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := listSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq
          | ⟨0, _⟩ => ⟨rfl, rfl⟩
          | ⟨1, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 (fin1 (.var ⟨0, by decide⟩)) (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here
          (fun _ => by trivial) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f,
              fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => ⟨fun | ⟨0, _⟩ => Tele.nil | ⟨1, _⟩ => Tele.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i,
              fun | ⟨0, _⟩ => Tele.Forall.nil | ⟨1, _⟩ => Tele.Forall.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i⟩
      }

theorem ptreeBlock_wf : InductiveBlockWF listEnv ptreeBlock where
  params := teleSnoc teleNil (.succ .one) trivial .sortDF
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
         fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
         idxZero rfl⟩
  auxSorts
    | ⟨0, _⟩ => {
        relevance := fun _ => level_one_le_imax_one
        params
          | ⟨0, _⟩ => by
              dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
              refine indHere (ι := ptreeSig) (fun p => ?_) (fun i => Fin.elim0 i)
              match p with
              | ⟨0, _⟩ => exact .var (v := ⟨0, by decide⟩) .sortDF
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => {
              ihTele
                | ⟨0, _⟩ => teleNil
                | ⟨1, _⟩ => teleNil
              ihIndices
                | ⟨0, _⟩ => fun i => Fin.elim0 i
                | ⟨1, _⟩ => fun i => Fin.elim0 i
              ihConv
                | ⟨0, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih
                    refine indHere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    simpa [Inductive.paramType, env_get_here, entry_map_inductive,
                      entry_block_inductive, Inductive.map, Level.one] using var0_3 .one _ _
                | ⟨1, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih
                    refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    refine indHere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    simpa [Inductive.paramType, env_get_here, entry_map_inductive,
                      entry_block_inductive, Inductive.map, Level.one] using var0_3 .one _ _
            }
      }

abbrev ptreeEnv := listEnv.snoc (.inductive ptreeBlock)

theorem ptreeEnv_wf : EnvWF ptreeEnv :=
  .snoc listEnv_wf (.inductive ptreeBlock_wf)

/-- `Forest : Type | mk : PTree Forest → Forest` has two mutually recursive auxiliary views:
    view 0 is `PTree Forest` (container `PTree`, itself nested!) and view 1 is `List (PTree Forest)`. -/
abbrev forestSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 2
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr ⟨0, by decide⟩)⟩)
  auxNindices := fin2 0 0
  auxNctors := fin2 1 2
  auxCtors
    | ⟨0, _⟩ => fin1 ⟨1, 1, 2, fin2 ⟨0, by decide⟩ ⟨1, by decide⟩, fin2 0 0,
        fin2 (.inl 0) (.inr ⟨1, by decide⟩)⟩
    | ⟨1, _⟩ => fin2
        ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
        ⟨1, 1, 2, fin2 ⟨0, by decide⟩ ⟨1, by decide⟩, fin2 0 0,
          fin2 (.inr ⟨0, by decide⟩) (.inr ⟨1, by decide⟩)⟩

abbrev forestBlock :
    Inductive ((Sigs.nil.snoc (.inductive listSig)).snoc (.inductive ptreeSig)) forestSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := ptreeSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun | ⟨0, _⟩ => Tele.nil | ⟨1, _⟩ => Tele.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i,
              fun | ⟨0, _⟩ => Tele.Forall.nil | ⟨1, _⟩ => Tele.Forall.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i⟩
      }
    | ⟨1, _⟩ => {
        containerSig := listSig
        head := .there .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq
          | ⟨0, _⟩ => ⟨rfl, rfl⟩
          | ⟨1, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind (.there .here) 0 Fin.elim0
          (fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))) (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_there
          (fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i))
          (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f,
              fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => ⟨fun | ⟨0, _⟩ => Tele.nil | ⟨1, _⟩ => Tele.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i,
              fun | ⟨0, _⟩ => Tele.Forall.nil | ⟨1, _⟩ => Tele.Forall.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i | ⟨1, _⟩ => fun i => Fin.elim0 i⟩
      }

private theorem forestBlock_auxSort0_ih1 :
    TypeEqNoRec ptreeEnv forestBlock
      ((forestBlock.params.map (.step .refl) :
          Ctx (((Sigs.nil.snoc (.inductive listSig)).snoc (.inductive ptreeSig)).snoc (.inductive forestSig)) _ _ _) ++
        (ptreeEnv.snoc (.inductive forestBlock)).allFieldTele .here Level.param .var (.inr 0) 0)
      (Ctx.get ⟨forestSig.nparams + ((forestSig.auxCtors 0 0).ihFieldPos 1).val, by decide⟩
        ((forestBlock.params.map (.step .refl) :
            Ctx (((Sigs.nil.snoc (.inductive listSig)).snoc (.inductive ptreeSig)).snoc (.inductive forestSig)) _ _ _) ++
          (ptreeEnv.snoc (.inductive forestBlock)).allFieldTele .here Level.param .var (.inr 0) 0))
      (Ctx.pi
        (((ptreeEnv.snoc (.inductive forestBlock)).get .here).block.sortType .here
          ((forestSig.auxCtors 0 0).ihTarget 1) Level.param
          (fun p => .var ⟨p.val, by omega⟩) (((forestBlock.auxSorts 0).ctors 0).ihIndices 1))
        (((forestBlock.auxSorts 0).ctors 0).ihTele 1)) := by
  refine typeEq_of_eq .one (by
    simp_ih
    dsimp only [Inductive.auxLevels, Inductive.map, ptreeBlock, AuxSort.map]
    simp only [Expr.rename.ind, fin1]
    congr 1
    · funext i; exact Fin.elim0 i
    · apply fin1_eq
      simp [Inductive.auxParams, fin1, Expr.rename.ind]
      repeat (first
        | exact funext (fun x => Fin.elim0 x)
        | apply And.intro
        | (apply fin1_eq; simp [fin1]))
    · funext i; exact Fin.elim0 i) ?_
  simp_ih
  refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
  refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
  exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)

private theorem forestBlock_auxSort1_ih1 :
    TypeEqNoRec ptreeEnv forestBlock
      ((forestBlock.params.map (.step .refl) :
          Ctx (((Sigs.nil.snoc (.inductive listSig)).snoc (.inductive ptreeSig)).snoc (.inductive forestSig)) _ _ _) ++
        (ptreeEnv.snoc (.inductive forestBlock)).allFieldTele .here Level.param .var (.inr 1) 1)
      (Ctx.get ⟨forestSig.nparams + ((forestSig.auxCtors 1 1).ihFieldPos 1).val, by decide⟩
        ((forestBlock.params.map (.step .refl) :
            Ctx (((Sigs.nil.snoc (.inductive listSig)).snoc (.inductive ptreeSig)).snoc (.inductive forestSig)) _ _ _) ++
          (ptreeEnv.snoc (.inductive forestBlock)).allFieldTele .here Level.param .var (.inr 1) 1))
      (Ctx.pi
        (((ptreeEnv.snoc (.inductive forestBlock)).get .here).block.sortType .here
          ((forestSig.auxCtors 1 1).ihTarget 1) Level.param
          (fun p => .var ⟨p.val, by omega⟩) (((forestBlock.auxSorts 1).ctors 1).ihIndices 1))
        (((forestBlock.auxSorts 1).ctors 1).ihTele 1)) := by
  refine typeEq_of_eq .one (by close_ind_eq) ?_
  simp_ih
  refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
  refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
  exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)

theorem forestBlock_wf : InductiveBlockWF ptreeEnv forestBlock where
  params := teleNil
  indices := fun _ => teleNil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
         idxZero rfl⟩
  auxSorts
    | ⟨0, _⟩ => {
        relevance := fun _ => level_one_le_imax_one
        params
          | ⟨0, _⟩ => by
              dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
              exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
        ctors
          | ⟨0, _⟩ => {
              ihTele
                | ⟨0, _⟩ => teleNil
                | ⟨1, _⟩ => teleNil
              ihIndices
                | ⟨0, _⟩ => fun i => Fin.elim0 i
                | ⟨1, _⟩ => fun i => Fin.elim0 i
              ihConv
                | ⟨0, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih; exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
                | ⟨1, _⟩ => forestBlock_auxSort0_ih1
            }
      }
    | ⟨1, _⟩ => {
        relevance := fun _ => level_one_le_imax_one
        params
          | ⟨0, _⟩ => by
              dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
              refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
              exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => {
              ihTele
                | ⟨0, _⟩ => teleNil
                | ⟨1, _⟩ => teleNil
              ihIndices
                | ⟨0, _⟩ => fun i => Fin.elim0 i
                | ⟨1, _⟩ => fun i => Fin.elim0 i
              ihConv
                | ⟨0, _⟩ => by
                    refine typeEq_of_eq .one (by close_ind_eq) ?_
                    simp_ih
                    refine indThere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                    exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
                | ⟨1, _⟩ => forestBlock_auxSort1_ih1
            }
      }

abbrev forestEnv := ptreeEnv.snoc (.inductive forestBlock)

theorem forestEnv_wf : EnvWF forestEnv :=
  .snoc ptreeEnv_wf (.inductive forestBlock_wf)

/-! ### 4a. Edge Example: `BigIx : Type 1 → Type` (unrestricted index universe `(M2)`) -/

abbrev bigIxSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices := fin1 1
  nctors := fin1 0
  ctors := fun _ c => Fin.elim0 c
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev bigIxBlock : Inductive .nil bigIxSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.snoc Tele.nil (.sort (.succ .one))
  ctors := fun _ c => Fin.elim0 c
  auxSorts := fun a => Fin.elim0 a

abbrev bigIxEnv := Env.nil.snoc (.inductive bigIxBlock)

theorem bigIxEnv_wf : EnvWF bigIxEnv :=
  .snoc .nil (.inductive {
    params := teleNil
    indices | ⟨0, _⟩ => teleSnoc teleNil (.succ (.succ .one)) trivial .sortDF
    ctors := fun _ c => Fin.elim0 c
    auxSorts := fun a => Fin.elim0 a
  })

/-! ### 4b. Edge Example: `RGTree.{u} : Sort u | node : (Prop → RGBox.{u} RGTree) → RGTree` (`(M4)`) -/

abbrev rgTreeSig : IndSig where
  nlevels := 1
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 1, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 1
  auxCtors := fin1 (fin1 ⟨1, 0, 1, fin1 ⟨0, by decide⟩, fin1 0, fin1 (.inl 0)⟩)

abbrev rgTreeBlock : Inductive (Sigs.nil.snoc (.inductive boxSig)) rgTreeSig where
  level := Level.param 0
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.snoc Tele.nil (.sort .zero), fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := boxSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := fin1 (Level.param 0)
        params := fin1 (.ind .here 0 (fin1 (Level.param 0)) Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ =>
              ⟨fun _ => Tele.nil, fun _ => fun i => Fin.elim0 i,
               fun _ => Tele.Forall.nil, fun _ => fun i => Fin.elim0 i⟩
      }

abbrev rgTreeEnv := boxEnv.snoc (.inductive rgTreeBlock)

theorem rgTreeEnv_wf : EnvWF rgTreeEnv :=
  .snoc boxEnv_wf (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => ⟨teleSnoc teleNil .one trivial .sortDF, fun i => Fin.elim0 i⟩,
           idxZero rfl⟩
    auxSorts
      | ⟨0, _⟩ => {
          relevance := fun _ => level_param0_le_imax_self
          params
            | ⟨0, _⟩ => by
                dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
                simp
                exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
          ctors
            | ⟨0, _⟩ => {
                ihTele
                  | ⟨0, _⟩ => teleNil
                ihIndices
                  | ⟨0, _⟩ => fun i => Fin.elim0 i
                ihConv
                  | ⟨0, _⟩ => by
                      refine typeEq_of_eq (Level.param 0) (by close_ind_eq) ?_
                      simp_ih
                      exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
              }
        }
  })

/-! ### 4c. Edge Example: `PropBox (P : Prop) : Type` and `PropT : Prop | node : PropBox PropT → PropT` (`(M6)`) -/

abbrev propBoxSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨1, 0, Fin.elim0, Fin.elim0⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev propBoxBlock : Inductive .nil propBoxSig where
  level := .one
  params := Tele.snoc Tele.nil (.sort .zero)
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.var ⟨0, by dsimp [propBoxSig]; omega⟩, .zero⟩,
         fun f => Fin.elim0 f,
         fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

abbrev propBoxEnv := Env.nil.snoc (.inductive propBoxBlock)

theorem propBoxEnv_wf : EnvWF propBoxEnv :=
  .snoc .nil (.inductive {
    params := teleSnoc teleNil .one trivial .sortDF
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun | ⟨0, _⟩ => ⟨.var (v := ⟨0, Nat.zero_lt_succ _⟩) .sortDF⟩,
           fun f => Fin.elim0 f,
           idxZero rfl⟩
    auxSorts := fun a => Fin.elim0 a
  })

abbrev propTSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 1
  auxCtors := fin1 (fin1 ⟨1, 0, 1, fin1 ⟨0, by decide⟩, fin1 0, fin1 (.inl 0)⟩)

abbrev propTBlock : Inductive (Sigs.nil.snoc (.inductive propBoxSig)) propTSig where
  level := .zero
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := propBoxSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ =>
              ⟨fun _ => Tele.nil, fun _ => fun i => Fin.elim0 i,
               fun _ => Tele.Forall.nil, fun _ => fun i => Fin.elim0 i⟩
      }

abbrev propTEnv := propBoxEnv.snoc (.inductive propTBlock)

theorem propTEnv_wf : EnvWF propTEnv :=
  .snoc propBoxEnv_wf (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
           idxZero rfl⟩
    auxSorts
      | ⟨0, _⟩ => {
          relevance := fun _ _ => Nat.zero_le _
          params
            | ⟨0, _⟩ => by
                dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
                exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
          ctors
            | ⟨0, _⟩ => {
                ihTele
                  | ⟨0, _⟩ => teleNil
                ihIndices
                  | ⟨0, _⟩ => fun i => Fin.elim0 i
                ihConv
                  | ⟨0, _⟩ => by
                      refine typeEq_of_eq .zero (by close_ind_eq) ?_
                      simp_ih; exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
              }
        }
  })

/-! ### 4d. Edge Example: Empty `Prop` container `VoidP (X : Type) : Prop` inside `VoidB : Type` -/

abbrev voidPSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 0
  ctors := fun _ c => Fin.elim0 c
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev voidPBlock : Inductive .nil voidPSig where
  level := .zero
  params := Tele.snoc Tele.nil (.sort .one)
  indices := fun _ => Tele.nil
  ctors := fun _ c => Fin.elim0 c
  auxSorts := fun a => Fin.elim0 a

abbrev voidPEnv := Env.nil.snoc (.inductive voidPBlock)

theorem voidPEnv_wf : EnvWF voidPEnv :=
  .snoc .nil (.inductive {
    params := teleSnoc teleNil (.succ .one) trivial .sortDF
    indices := fun _ => teleNil
    ctors := fun _ c => Fin.elim0 c
    auxSorts := fun a => Fin.elim0 a
  })

abbrev voidBSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 0
  auxCtors := fun _ c => Fin.elim0 c

abbrev voidBBlock : Inductive (Sigs.nil.snoc (.inductive voidPSig)) voidBSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := voidPSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq := fun c => Fin.elim0 c
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors := fun c => Fin.elim0 c
      }

abbrev voidBEnv := voidPEnv.snoc (.inductive voidBBlock)

theorem voidBEnv_wf : EnvWF voidBEnv :=
  .snoc voidPEnv_wf (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
           idxZero rfl⟩
    auxSorts
      | ⟨0, _⟩ => {
          relevance := fun h => absurd h (Nat.lt_irrefl 0)
          params
            | ⟨0, _⟩ => by
                dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
                exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
          ctors := fun c => Fin.elim0 c
        }
  })

/-! ### 5. Negative-container example `Neg (X : Type) : Type` and `NegB : Type` -/

abbrev falseSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 0
  ctors := fun _ c => Fin.elim0 c
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev falseBlock : Inductive .nil falseSig where
  level := .zero
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors := fun _ c => Fin.elim0 c
  auxSorts := fun a => Fin.elim0 a

abbrev falseEnv := Env.nil.snoc (.inductive falseBlock)

theorem falseEnv_wf : EnvWF falseEnv :=
  .snoc .nil (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors := fun _ c => Fin.elim0 c
    auxSorts := fun a => Fin.elim0 a
  })

abbrev negSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨1, 0, Fin.elim0, Fin.elim0⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev negBlock : Inductive (Sigs.nil.snoc (.inductive falseSig)) negSig where
  level := .one
  params := Tele.snoc Tele.nil (.sort .one)
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.forallE (.var ⟨0, by dsimp [negSig]; omega⟩)
          (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)), .zero⟩,
         fun f => Fin.elim0 f,
         fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

abbrev negContainerEnv := falseEnv.snoc (.inductive negBlock)

theorem negContainerEnv_wf : EnvWF negContainerEnv :=
  .snoc falseEnv_wf (.inductive {
    params := teleSnoc teleNil (.succ .one) trivial .sortDF
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ => {
          ordinary
            | ⟨0, _⟩ => by
                have hX : falseEnv[Tele.snoc Tele.nil (.sort (.one : Level 0))] ⊢
                    .var ⟨0, by decide⟩ : .sort .one := by
                  simpa [Ctx.get, Expr.wk] using Defeq.var (E := falseEnv)
                    (Γ := Tele.snoc Tele.nil (.sort (.one : Level 0)))
                    (v := ⟨0, by decide⟩) .sortDF
                have hF : falseEnv[Tele.snoc (Tele.snoc Tele.nil (.sort (.one : Level 0))) (.var ⟨0, by decide⟩)] ⊢
                    .ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) : .sort .zero :=
                  Defeq.indDF (η := .here) (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
                exact ⟨by simpa [Ctor.ordinaryTeleAux, Level.imax_zero] using Defeq.forallEDF hX hF hF⟩
          recursive := fun f => Fin.elim0 f
          targetIndices := idxZero rfl
        }
    auxSorts := fun a => Fin.elim0 a
  })

abbrev negBSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 1
  auxCtors := fin1 (fin1 ⟨1, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩)

abbrev negBBlock :
    Inductive ((Sigs.nil.snoc (.inductive falseSig)).snoc (.inductive negSig)) negBSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := negSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f,
              fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
      }

abbrev negEnv := negContainerEnv.snoc (.inductive negBBlock)

/-- The negative-container block `Neg`/`NegB` satisfies `(M1)`–`(M10)` (`EnvWF`), so all
    Result A theorems (`Defeq.ind_inj`, `Defeq.uniqTy`, `WHRed.defeq`, etc.) apply to `negEnv`. -/
theorem negEnv_wf : EnvWF negEnv :=
  .snoc negContainerEnv_wf (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => ⟨teleNil, fun i => Fin.elim0 i⟩,
           idxZero rfl⟩
    auxSorts
      | ⟨0, _⟩ => {
          relevance := fun _ => level_one_le_imax_one
          params
            | ⟨0, _⟩ => by
                dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
                exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
          ctors
            | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
        }
  })

/-! ### 6. Auxiliary IH slot with inner binders: `FunBox` and `FunTree` -/

private theorem level_imax_self {ℓ : Nat} (l : Level ℓ) : l.imax l = l :=
  Level.ext fun ν => by
    simp only [Level.eval_imax]
    cases h : l.eval ν <;> simp

abbrev funBoxSig : IndSig where
  nlevels := 0
  nparams := 2
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨1, 0, Fin.elim0, Fin.elim0⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev funBoxBlock : Inductive .nil funBoxSig where
  level := .one
  params := Tele.snoc (Tele.snoc Tele.nil (.sort .one)) (.sort .one)
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.forallE (.var ⟨0, by dsimp [funBoxSig]; omega⟩)
            (.var ⟨1, by dsimp [funBoxSig]; omega⟩), .one⟩,
         fun f => Fin.elim0 f,
         fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

abbrev funBoxEnv := Env.nil.snoc (.inductive funBoxBlock)

theorem funBoxEnv_wf : EnvWF funBoxEnv :=
  .snoc .nil (.inductive {
    params := teleSnoc (teleSnoc teleNil (.succ .one) trivial .sortDF) (.succ .one) trivial .sortDF
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ => {
          ordinary
            | ⟨0, _⟩ => by
                have hA : Env.nil[Tele.snoc (Tele.snoc Tele.nil (.sort (.one : Level 0))) (.sort .one)] ⊢
                    .var ⟨0, by decide⟩ : .sort .one := by
                  simpa [Ctx.get, Expr.wk, Expr.wkFrom] using Defeq.var (E := Env.nil)
                    (Γ := Tele.snoc (Tele.snoc Tele.nil (.sort (.one : Level 0))) (.sort .one))
                    (v := ⟨0, by decide⟩) .sortDF
                have hX : Env.nil[Tele.snoc (Tele.snoc (Tele.snoc Tele.nil (.sort (.one : Level 0))) (.sort .one))
                    (.var ⟨0, by decide⟩)] ⊢ .var ⟨1, by decide⟩ : .sort .one := by
                  simpa [Ctx.get, Expr.wk, Expr.wkFrom] using Defeq.var (E := Env.nil)
                    (Γ := Tele.snoc (Tele.snoc (Tele.snoc Tele.nil (.sort (.one : Level 0))) (.sort .one))
                      (.var ⟨0, by decide⟩))
                    (v := ⟨1, by decide⟩) .sortDF
                exact ⟨by simpa [Ctor.ordinaryTeleAux, level_imax_self] using Defeq.forallEDF hA hX hX⟩
          recursive := fun f => Fin.elim0 f
          targetIndices := idxZero rfl
        }
    auxSorts := fun a => Fin.elim0 a
  })

abbrev funTreeSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 1, fin1 (.inr 0)⟩)
  auxNindices := fin1 0
  auxNctors := fin1 1
  auxCtors := fin1 (fin1 ⟨1, 0, 1, fin1 ⟨0, by decide⟩, fin1 1, fin1 (.inl 0)⟩)

abbrev funTreeBlock : Inductive (Sigs.nil.snoc (.inductive funBoxSig)) funTreeSig where
  level := .one
  params := Tele.snoc Tele.nil (.sort .one)
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ => ⟨Tele.snoc Tele.nil (.var ⟨0, by dsimp [funTreeSig]; omega⟩),
           fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := funBoxSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq | ⟨0, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin2 (.var ⟨0, by dsimp [funTreeSig]; omega⟩)
          (.ind .here 0 Fin.elim0 (fin1 (.var ⟨0, by dsimp [funTreeSig]; omega⟩)) (fun i => Fin.elim0 i))
        params_noSelf
          | ⟨0, _⟩ => by dsimp [fin2, Expr.NoSelfCtorRecr]
          | ⟨1, _⟩ => noSelf_ind_here (fun _ => by dsimp [fin1, Expr.NoSelfCtorRecr]) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ =>
              ⟨fun _ => Tele.snoc Tele.nil (.var ⟨0, by dsimp [funTreeSig]; omega⟩),
               fun _ => fun i => Fin.elim0 i,
               fun _ => Tele.Forall.snoc Tele.Forall.nil (by dsimp [Expr.NoSelfCtorRecr]),
               fun _ => fun i => Fin.elim0 i⟩
      }

abbrev funTreeEnv := funBoxEnv.snoc (.inductive funTreeBlock)

/-- `FunTree (A : Type) : Type | node : (A → FunBox A (FunTree A)) → FunTree A` exercises
    both a primary recursive field with an inner binder and an auxiliary IH slot with `ihArity = 1`. -/
theorem funTreeEnv_wf : EnvWF funTreeEnv :=
  .snoc funBoxEnv_wf (.inductive {
    params := teleSnoc teleNil (.succ .one) trivial .sortDF
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => ⟨teleSnoc (P := fun _ => True) teleNil .one trivial
             (by
               change Defeq funBoxEnv (Tele.nil.snoc (.sort .one))
                 (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩) (.sort .one)
               exact var0_1 .one),
             fun i => Fin.elim0 i⟩,
           idxZero rfl⟩
    auxSorts
      | ⟨0, _⟩ => {
          relevance := fun _ => level_one_le_imax_one
          params := fun q => by
            match q with
            | ⟨0, _⟩ =>
                change DefeqNoRec funBoxEnv funTreeBlock (Tele.nil.snoc (.sort .one))
                  (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩) (.sort .one)
                exact var0_1 .one
            | ⟨1, _⟩ =>
                change DefeqNoRec funBoxEnv funTreeBlock (Tele.snoc Tele.nil (.sort .one))
                  (.ind .here 0 Fin.elim0 (fin1 (.var ⟨0, by decide⟩)) (fun i => Fin.elim0 i))
                  (.ind .here 0 Fin.elim0 (fin1 (.var ⟨0, by decide⟩)) (fun i => Fin.elim0 i))
                  (.sort .one)
                refine indHere (ι := funTreeSig) (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                change DefeqNoRec funBoxEnv funTreeBlock (Tele.nil.snoc (.sort .one))
                  (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩) (.sort .one)
                exact var0_1 .one
          ctors
            | ⟨0, _⟩ => {
                ihTele
                  | ⟨0, _⟩ => by
                      refine teleSnoc (P := fun _ => True) teleNil .one trivial ?_
                      simp_ih
                      exact var0_2 .one _
                ihIndices
                  | ⟨0, _⟩ => fun i => Fin.elim0 i
                ihConv
                  | ⟨0, _⟩ => by
                      refine typeEq_of_eq .one (by
                        simp_ih
                        simp [Subst.lift, fin1, fin2, Expr.wk]
                        exact ⟨funext fun x => Fin.elim0 x, funext fun x => Fin.elim0 x⟩) ?_
                      simp_ih
                      simp [Subst.lift, fin1, fin2, Expr.wk]
                      have hctx : (fun i : Fin 0 => Expr.wkFrom 1 (Fin.elim0 i :
                          Expr ((Sigs.nil.snoc (.inductive funBoxSig)).snoc (.inductive funTreeSig)) 0 1)) =
                          fun i => Fin.elim0 i := funext fun x => Fin.elim0 x
                      rw [hctx]
                      have hA : DefeqNoRec (ℓ := 0) funBoxEnv funTreeBlock
                          ((Tele.snoc Tele.nil (.sort .one)).snoc
                            (.forallE (.var ⟨0, by decide⟩)
                              (.ind .here 0 Fin.elim0 (fun _ => .var ⟨0, by decide⟩) (fun i => Fin.elim0 i))))
                          (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩) (.sort .one) :=
                        var0_2 .one _
                      have hT : DefeqNoRec (ℓ := 0) funBoxEnv funTreeBlock
                          (((Tele.snoc Tele.nil (.sort .one)).snoc
                            (.forallE (.var ⟨0, by decide⟩)
                              (.ind .here 0 Fin.elim0 (fun _ => .var ⟨0, by decide⟩) (fun i => Fin.elim0 i)))).snoc
                            (.var ⟨0, by decide⟩))
                          (.ind .here 0 Level.param (fun _ => .var ⟨0, by decide⟩) (fun i => Fin.elim0 i))
                          (.ind .here 0 Level.param (fun _ => .var ⟨0, by decide⟩) (fun i => Fin.elim0 i))
                          (.sort .one) := by
                        refine indHere (fun | ⟨0, _⟩ => ?_) (fun i => Fin.elim0 i)
                        simpa [Inductive.paramType, env_get_here, entry_map_inductive,
                          entry_block_inductive, Inductive.map, Level.one] using var0_3 .one _ _
                      have hF := DefeqR.forallEDF hA hT hT
                      simpa [level_imax_self] using hF
              }
        }
  })

/-! ### 7. Constructor-bearing view over an indexed container: `IxList` and `IxTree` -/

abbrev ixListSig : IndSig where
  nlevels := 0
  nparams := 1
  nsorts := 1
  nnested := 0
  nindices := fin1 1
  nctors := fin1 2
  ctors := fin1 (fin2
    ⟨1, 0, Fin.elim0, Fin.elim0⟩
    ⟨2, 1, fin1 0, fin1 (.inl 0)⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev ixListBlock : Inductive .nil ixListSig where
  level := .one
  params := Tele.snoc Tele.nil (.sort .one)
  indices := fin1 (Tele.snoc Tele.nil (.sort .zero))
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.sort .zero, .one⟩,
         fun f => Fin.elim0 f,
         fin1 (.var ⟨1, by dsimp [ixListSig]; omega⟩)⟩
    | ⟨0, _⟩, ⟨1, _⟩ =>
        ⟨fun
          | ⟨0, _⟩ => ⟨.sort .zero, .one⟩
          | ⟨1, _⟩ => ⟨.var ⟨0, by dsimp [ixListSig]; omega⟩, .one⟩,
         fun _ => ⟨Tele.nil, fin1 (.var ⟨1, by dsimp [ixListSig]; omega⟩),
           fun _ => by dsimp [fin1, Expr.NoSelfCtorRecr]⟩,
         fin1 (.var ⟨1, by dsimp [ixListSig]; omega⟩)⟩
  auxSorts := fun a => Fin.elim0 a

abbrev ixListEnv := Env.nil.snoc (.inductive ixListBlock)

theorem ixListEnv_wf : EnvWF ixListEnv :=
  .snoc .nil (.inductive {
    params := teleSnoc teleNil (.succ .one) trivial .sortDF
    indices | ⟨0, _⟩ => teleSnoc teleNil .one trivial .sortDF
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun | ⟨0, _⟩ => ⟨.sortDF⟩,
           fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => (by
             change Defeq Env.nil ((Tele.nil.snoc (.sort .one)).snoc (.sort .zero))
               (.var ⟨1, by decide⟩) (.var ⟨1, by decide⟩) (.sort .zero)
             exact var1_2 .zero _)⟩
      | ⟨0, _⟩, ⟨1, _⟩ =>
          ⟨fun
            | ⟨0, _⟩ => ⟨.sortDF⟩
            | ⟨1, _⟩ => ⟨by
                change Defeq Env.nil ((Tele.nil.snoc (.sort .one)).snoc (.sort .zero))
                  (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩) (.sort .one)
                exact var0_2 .one _⟩,
           fun | ⟨0, _⟩ => ⟨teleNil, fun | ⟨0, _⟩ => (by
             change DefeqNoRec Env.nil ixListBlock
               (((Tele.nil.snoc (.sort .one)).snoc (.sort .zero)).snoc (.var ⟨0, by decide⟩))
               (.var ⟨1, by decide⟩) (.var ⟨1, by decide⟩) (.sort .zero)
             exact var1_3 .zero _ _)⟩,
           fun | ⟨0, _⟩ => (by
             change Defeq Env.nil
               (((Tele.nil.snoc (.sort .one)).snoc (.sort .zero)).snoc (.var ⟨0, by decide⟩))
               (.var ⟨1, by decide⟩) (.var ⟨1, by decide⟩) (.sort .zero)
             exact var1_3 .zero _ _)⟩
    auxSorts := fun a => Fin.elim0 a
  })

abbrev ixTreeSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 1
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨1, 1, fin1 0, fin1 (.inr 0)⟩)
  auxNindices := fin1 1
  auxNctors := fin1 2
  auxCtors := fin1 (fin2
    ⟨1, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0⟩
    ⟨2, 1, 2, fin2 ⟨1, by decide⟩ ⟨2, by decide⟩, fin2 0 0, fin2 (.inl 0) (.inr 0)⟩)

abbrev ixTreeBlock : Inductive (Sigs.nil.snoc (.inductive ixListSig)) ixTreeSig where
  level := .one
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun _ => ⟨.sort .zero, .one⟩,
         fun _ => ⟨Tele.nil, fin1 (.var ⟨0, by dsimp [ixTreeSig]; omega⟩),
           fun _ => by dsimp [fin1, Expr.NoSelfCtorRecr]⟩,
         fun i => Fin.elim0 i⟩
  auxSorts
    | ⟨0, _⟩ => {
        containerSig := ixListSig
        head := .here
        sort := 0
        nindices_eq := rfl
        nctors_eq := rfl
        ctorArity_eq
          | ⟨0, _⟩ => ⟨rfl, rfl⟩
          | ⟨1, _⟩ => ⟨rfl, rfl⟩
        levels := Fin.elim0
        params := fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))
        params_noSelf := fun _ => noSelf_ind_here (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
        ctors
          | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f,
              fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
          | ⟨1, _⟩ => ⟨fun | ⟨0, _⟩ => Tele.nil | ⟨1, _⟩ => Tele.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i
                  | ⟨1, _⟩ => fin1 (.var ⟨0, by dsimp [ixTreeSig]; omega⟩),
              fun | ⟨0, _⟩ => Tele.Forall.nil | ⟨1, _⟩ => Tele.Forall.nil,
              fun | ⟨0, _⟩ => fun i => Fin.elim0 i
                  | ⟨1, _⟩ => fun _ => by dsimp [fin1, Expr.NoSelfCtorRecr]⟩
      }

abbrev ixTreeEnv := ixListEnv.snoc (.inductive ixTreeBlock)

/-- `IxTree : Type | node : (P : Prop) → IxList IxTree P → IxTree` exercises a
    constructor-bearing auxiliary view over an indexed container (`auxNindices = 1`,
    `auxNctors = 2`, non-empty `RecField.indices` and `AuxCtor.ihIndices`). -/
theorem ixTreeEnv_wf : EnvWF ixTreeEnv :=
  .snoc ixListEnv_wf (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun | ⟨0, _⟩ => ⟨.sortDF⟩,
           fun | ⟨0, _⟩ => ⟨teleNil, fun | ⟨0, _⟩ => (by
             change DefeqNoRec ixListEnv ixTreeBlock (Tele.nil.snoc (.sort .zero))
               (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩) (.sort .zero)
             exact var0_1 .zero)⟩,
           idxZero rfl⟩
    auxSorts
      | ⟨0, _⟩ => {
          relevance := fun _ => level_one_le_imax_one
          params
            | ⟨0, _⟩ => by
                dsimp only [Inductive.paramType, Env.get, Entry.map, Entry.block, Inductive.map]
                exact .indDF (fun p => Fin.elim0 p) (fun i => Fin.elim0 i) rfl
          ctors
            | ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun f => Fin.elim0 f⟩
            | ⟨1, _⟩ => {
                ihTele
                  | ⟨0, _⟩ => teleNil
                  | ⟨1, _⟩ => teleNil
                ihIndices
                  | ⟨0, _⟩ => fun i => Fin.elim0 i
                  | ⟨1, _⟩ => fun | ⟨0, _⟩ => (by
                      simp_ih
                      change DefeqNoRec ixListEnv ixTreeBlock _
                        (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩) (.sort .zero)
                      exact var0_3 .zero _ _)
                ihConv
                  | ⟨0, _⟩ => by
                      refine typeEq_of_eq .one (by
                        simp_ih
                        simp [Subst.lift, fin1, Expr.wk]
                        exact ⟨funext fun x => Fin.elim0 x, funext fun x => Fin.elim0 x,
                          funext fun x => Fin.elim0 x⟩) ?_
                      simp_ih; exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
                  | ⟨1, _⟩ => by
                      refine typeEq_of_eq .one (by close_ind_eq) ?_
                      simp_ih
                      refine indThere (fun | ⟨0, _⟩ => ?_) (fun | ⟨0, _⟩ => ?_)
                      · exact indHere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)
                      · change DefeqNoRec ixListEnv ixTreeBlock _
                          (.var ⟨0, by decide⟩) (.var ⟨0, by decide⟩) (.sort .zero)
                        exact var0_3 .zero _ _
              }
        }
  })

/-! ### 8. Self-indexed `Prop` at `N = 0`: `P : Prop → Prop | roll : P (P True) → P True` -/

abbrev trueSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices := fin1 0
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 0, Fin.elim0, Fin.elim0⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev trueBlock : Inductive .nil trueSig where
  level := .zero
  params := Tele.nil
  indices := fun _ => Tele.nil
  ctors | ⟨0, _⟩, ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩
  auxSorts := fun a => Fin.elim0 a

abbrev trueEnv := Env.nil.snoc (.inductive trueBlock)

theorem trueEnv_wf : EnvWF trueEnv :=
  .snoc .nil (.inductive {
    params := teleNil
    indices := fun _ => teleNil
    ctors | ⟨0, _⟩, ⟨0, _⟩ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, idxZero rfl⟩
    auxSorts := fun a => Fin.elim0 a
  })

abbrev rollPSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices := fin1 1
  nctors := fin1 1
  ctors := fin1 (fin1 ⟨0, 1, fin1 0, fin1 (.inl 0)⟩)
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

abbrev rollPBlock : Inductive (Sigs.nil.snoc (.inductive trueSig)) rollPSig where
  level := .zero
  params := Tele.nil
  indices := fin1 (Tele.snoc Tele.nil (.sort .zero))
  ctors
    | ⟨0, _⟩, ⟨0, _⟩ =>
        ⟨fun f => Fin.elim0 f,
         fun _ =>
           ⟨Tele.nil,
            fin1 (.ind .here 0 Fin.elim0 Fin.elim0
              (fin1 (.ind (.there .here) 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)))),
            fun _ => noSelf_ind_here (fun p => Fin.elim0 p)
              (fun _ => noSelf_ind_there (fun p => Fin.elim0 p) (fun i => Fin.elim0 i))⟩,
         fin1 (.ind .here 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i))⟩
  auxSorts := fun a => Fin.elim0 a

abbrev rollPEnv := trueEnv.snoc (.inductive rollPBlock)

/-- `P : Prop → Prop | roll : P (P True) → P True` exercises `(M4)` at `nnested = 0` where
    the recursive field's target index mentions the current former `P`. -/
theorem rollPEnv_wf : EnvWF rollPEnv :=
  .snoc trueEnv_wf (.inductive {
    params := teleNil
    indices | ⟨0, _⟩ => teleSnoc teleNil .one trivial .sortDF
    ctors
      | ⟨0, _⟩, ⟨0, _⟩ =>
          ⟨fun f => Fin.elim0 f,
           fun | ⟨0, _⟩ => ⟨teleNil, fun | ⟨0, _⟩ => (by
             change DefeqNoRec trueEnv rollPBlock Tele.nil _ _ (.sort .zero)
             refine indHere (fun p => Fin.elim0 p) (fun | ⟨0, _⟩ => ?_)
             exact indThere (fun p => Fin.elim0 p) (fun i => Fin.elim0 i))⟩,
           fun | ⟨0, _⟩ => (by
             change Defeq trueEnv Tele.nil _ _ (.sort .zero)
             exact Defeq.indDF (η := .here) (fun p => Fin.elim0 p) (fun i => Fin.elim0 i))⟩
    auxSorts := fun a => Fin.elim0 a
  })

/-! ### 9. Concrete Corollary 2.10 computation on `boxWrapEnv` (`Wrap.{u}` / `Box.{u}`) -/

section BoxWrapComputation

abbrev boxWrapSigs := (Sigs.nil.snoc (.inductive boxSig)).snoc (.inductive wrapSig)

abbrev wrapHead : Head boxWrapSigs (.inductive wrapSig) := .here
abbrev boxHead : Head boxWrapSigs (.inductive boxSig) := .there .here

abbrev wrapTy {n : Nat} : Expr boxWrapSigs 1 n :=
  .ind wrapHead 0 (fin1 (Level.param 0)) Fin.elim0 Fin.elim0

abbrev boxWrapTy {n : Nat} : Expr boxWrapSigs 1 n :=
  .ind boxHead 0 (fin1 (Level.param 0)) (fin1 wrapTy) Fin.elim0

abbrev boxWrapCtx : Ctx boxWrapSigs 1 0 1 :=
  Tele.snoc Tele.nil boxWrapTy

abbrev boxWrapMotives : wrapSig.SortIdx → Expr boxWrapSigs 1 1
  | .inl _ => .lam wrapTy wrapTy
  | .inr _ => .lam boxWrapTy wrapTy

abbrev boxWrapMinors : (t : wrapSig.SortIdx) → Fin (wrapSig.allNctors t) → Expr boxWrapSigs 1 1
  | .inl _, _ => .lam boxWrapTy (.lam wrapTy (.var ⟨2, by decide⟩))
  | .inr _, _ => .lam wrapTy (.lam wrapTy (.var ⟨1, by decide⟩))

abbrev boxWrapBox_isStructure : (boxWrapEnv.get boxHead).block.IsStructure 0 0 :=
  (boxBlock_isStructure.map (.step .refl)).map (.step .refl)

abbrev boxWrapProj : Expr boxWrapSigs 1 1 :=
  boxWrapBox_isStructure.projTerm boxHead (fin1 (Level.param 0)) (fin1 wrapTy) 0 (.var ⟨0, by decide⟩)

abbrev boxWrapRecTerm : Expr boxWrapSigs 1 1 :=
  .recr wrapHead (.inr 0) (fin1 (Level.param 0)) (Level.param 0)
    Fin.elim0 boxWrapMotives boxWrapMinors Fin.elim0 (.var ⟨0, by decide⟩)

private theorem wrapTy_subst {n m : Nat} (σ : Subst boxWrapSigs 1 n m) :
    (wrapTy (n := n)).subst σ = wrapTy := by
  simp only [wrapTy, Expr.subst_ind]
  exact congrArg₂ (Expr.ind wrapHead 0 (fin1 (Level.param 0)))
    (funext fun p => Fin.elim0 p) (funext fun i => Fin.elim0 i)

private theorem wrapTy_rename {n m : Nat} (ρ : Ren n m) :
    (wrapTy (n := n)).rename ρ = wrapTy := by
  simp only [wrapTy, Expr.rename.ind]
  exact congrArg₂ (Expr.ind wrapHead 0 (fin1 (Level.param 0)))
    (funext fun p => Fin.elim0 p) (funext fun i => Fin.elim0 i)

private theorem boxWrapTy_rename {n m : Nat} (ρ : Ren n m) :
    (boxWrapTy (n := n)).rename ρ = boxWrapTy := by
  simp only [boxWrapTy, Expr.rename.ind]
  refine congrArg₂ (Expr.ind boxHead 0 (fin1 (Level.param 0))) ?_ (funext fun i => Fin.elim0 i)
  apply fin1_eq; exact wrapTy_rename ρ

private theorem lamW_rename {n m : Nat} (ρ : Ren n m) :
    (Expr.lam (n := n) wrapTy wrapTy).rename ρ = .lam wrapTy wrapTy := by
  change Expr.lam (wrapTy.rename ρ) (wrapTy.rename ρ.lift) = .lam wrapTy wrapTy
  rw [wrapTy_rename, wrapTy_rename]

private theorem lamB_rename {n m : Nat} (ρ : Ren n m) :
    (Expr.lam (n := n) boxWrapTy wrapTy).rename ρ = .lam boxWrapTy wrapTy := by
  change Expr.lam (boxWrapTy.rename ρ) (wrapTy.rename ρ.lift) = .lam boxWrapTy wrapTy
  rw [boxWrapTy_rename, wrapTy_rename]

private theorem wrapTy_wk {n : Nat} : (wrapTy (n := n)).wk = wrapTy :=
  wrapTy_rename _

private theorem boxWrapTy_wk {n : Nat} : (boxWrapTy (n := n)).wk = boxWrapTy :=
  boxWrapTy_rename _

private theorem wrapTy_wkN {n k : Nat} : (wrapTy (n := n)).wkN k = wrapTy := by
  rw [Expr.wkN_eq_rename]; exact wrapTy_rename _

private theorem boxWrapTy_wkN {n k : Nat} : (boxWrapTy (n := n)).wkN k = boxWrapTy := by
  rw [Expr.wkN_eq_rename]; exact boxWrapTy_rename _

private theorem lamW_wkN {n k : Nat} :
    ((Expr.lam (n := n) wrapTy wrapTy).wkN k) = .lam wrapTy wrapTy := by
  rw [Expr.wkN_eq_rename]; exact lamW_rename _

private theorem lamB_wkN {n k : Nat} :
    ((Expr.lam (n := n) boxWrapTy wrapTy).wkN k) = .lam boxWrapTy wrapTy := by
  rw [Expr.wkN_eq_rename]; exact lamB_rename _

private theorem ren_wkN_zero {n : Nat} : (Ren.wkN (n := n) 0) = Ren.id := by
  funext i; ext; rfl

private theorem boxWrap_auxLevels :
    (boxWrapEnv.get wrapHead).block.auxLevels 0 (fin1 (Level.param 0)) =
      (fin1 (Level.param 0) : Fin 1 → Level 1) := by
  apply fin1_eq
  dsimp [Inductive.auxLevels, env_get_here, entry_map_inductive, entry_block_inductive,
    inductive_map_auxSorts, AuxSort.map, fin1]

private theorem boxWrap_auxParams {n : Nat} :
    (boxWrapEnv.get wrapHead).block.auxParams wrapHead 0 (fin1 (Level.param 0))
      (Fin.elim0 : Fin 0 → Expr boxWrapSigs 1 n) = fin1 wrapTy := by
  apply fin1_eq
  dsimp [Inductive.auxParams, env_get_here, entry_map_inductive, entry_block_inductive,
    inductive_map_auxSorts, AuxSort.map, Sigs.Prefix.toHeadRen, HeadRen.liftSelf,
    HeadRen.install, Expr.mapHead, Expr.instSelf, Expr.subst, Expr.instL, fin1, wrapTy]
  exact congrArg₂ (Expr.ind wrapHead 0 (fin1 (Level.param 0)))
    (funext fun p => Fin.elim0 p) (funext fun i => Fin.elim0 i)

private theorem boxWrap_sortType_inr {n : Nat} :
    (boxWrapEnv.get wrapHead).block.sortType wrapHead (.inr 0) (fin1 (Level.param 0))
      (Fin.elim0 : Fin 0 → Expr boxWrapSigs 1 n) Fin.elim0 = boxWrapTy := by
  dsimp only [Inductive.sortType]
  rw [boxWrap_auxLevels, boxWrap_auxParams]
  exact congrArg (Expr.ind boxHead 0 (fin1 (Level.param 0)) (fin1 wrapTy))
    (funext fun i => Fin.elim0 i)

private theorem wrapTy_typed {n : Nat} {Γ : Ctx boxWrapSigs 1 0 n} :
    boxWrapEnv[Γ] ⊢ (wrapTy : Expr boxWrapSigs 1 n) : .sort (Level.param 0) :=
  Defeq.indDF (η := wrapHead) (fun p => Fin.elim0 p) (fun i => Fin.elim0 i)

private theorem boxWrapTy_typed {n : Nat} {Γ : Ctx boxWrapSigs 1 0 n} :
    boxWrapEnv[Γ] ⊢ (boxWrapTy : Expr boxWrapSigs 1 n) : .sort (Level.param 0) :=
  Defeq.indDF (η := boxHead) (fun | ⟨0, _⟩ => wrapTy_typed) (fun i => Fin.elim0 i)

private theorem boxWrapCtx_ok : boxWrapEnv[boxWrapCtx] ⊢ ok :=
  Tele.Forall.snoc Tele.Forall.nil ⟨Level.param 0, boxWrapTy_typed⟩

private theorem boxWrap_betaW {n : Nat} {Γ : Ctx boxWrapSigs 1 0 n} (e : Expr boxWrapSigs 1 n)
    (he : boxWrapEnv[Γ] ⊢ e : wrapTy) :
    boxWrapEnv[Γ] ⊢ (Expr.lam wrapTy wrapTy).app e ≡ wrapTy : .sort (Level.param 0) := by
  have h := Defeq.beta wrapTy_typed .sortDF wrapTy_typed he .sortDF
    (by rw [Expr.inst, wrapTy_subst]; exact wrapTy_typed (Γ := Γ))
  rwa [Expr.inst, wrapTy_subst] at h

private theorem boxWrap_betaB {n : Nat} {Γ : Ctx boxWrapSigs 1 0 n} (e : Expr boxWrapSigs 1 n)
    (he : boxWrapEnv[Γ] ⊢ e : boxWrapTy) :
    boxWrapEnv[Γ] ⊢ (Expr.lam boxWrapTy wrapTy).app e ≡ wrapTy : .sort (Level.param 0) := by
  have h := Defeq.beta boxWrapTy_typed .sortDF wrapTy_typed he .sortDF
    (by rw [Expr.inst, wrapTy_subst]; exact wrapTy_typed (Γ := Γ))
  rwa [Expr.inst, wrapTy_subst] at h

private theorem boxWrapRecTerm_typed :
    boxWrapEnv[boxWrapCtx] ⊢ boxWrapRecTerm :
      Inductive.motiveResult (boxWrapMotives (.inr 0)) Fin.elim0 (.var ⟨0, by decide⟩) := by
  have hallowed : (boxWrapEnv.get wrapHead).block.RecAllowed (fin1 (Level.param 0)) (Level.param 0) :=
    .inr level_param0_le_imax_self
  have hms : ∀ t : wrapSig.SortIdx,
      boxWrapEnv[boxWrapCtx] ⊢ boxWrapMotives t :
        boxWrapEnv.allMotiveType wrapHead (fin1 (Level.param 0)) Fin.elim0 (Level.param 0) t := by
    intro t
    cases t with
    | inl s =>
      obtain rfl : s = 0 := Subsingleton.elim s 0
      have h : boxWrapEnv.allMotiveType wrapHead (fin1 (Level.param 0)) Fin.elim0 (Level.param 0) (.inl 0) =
          (.forallE (n := 1) wrapTy (.sort (Level.param (0 : Param 1)))) := by
        dsimp only [Env.allMotiveType, Env.allMotiveTele, Env.allIndexTele, Inductive.indexTele,
          Inductive.sortType, env_get_here, entry_map_inductive, entry_block_inductive,
          Inductive.map, Ctx.pi, Tele.foldr, Ctx.substN]
        congr 1
        exact congrArg₂ (Expr.ind wrapHead 0 (fin1 (Level.param (0 : Param 1))))
          (funext fun p => Fin.elim0 p) (funext fun i => Fin.elim0 i)
      rw [h]
      exact Defeq.lamDF wrapTy_typed .sortDF .sortDF wrapTy_typed wrapTy_typed
    | inr a =>
      obtain rfl : a = 0 := Subsingleton.elim a 0
      have h : boxWrapEnv.allMotiveType wrapHead (fin1 (Level.param 0)) Fin.elim0 (Level.param 0) (.inr 0) =
          (.forallE (n := 1) boxWrapTy (.sort (Level.param (0 : Param 1)))) := by
        dsimp only [Env.allMotiveType, Env.allMotiveTele, Env.allIndexTele, Inductive.indexTele,
          Tele.castEnd, env_get_here, env_get_there, entry_map_inductive, entry_block_inductive,
          Entry.block_map, inductive_map_auxSorts, AuxSort.map, Inductive.map,
          Ctx.pi, Tele.foldr, Ctx.substN]
        congr 1
        rw [← boxWrap_sortType_inr (n := 1)]
        exact congrArg₂
          ((boxWrapEnv.get wrapHead).block.sortType wrapHead (.inr 0) (fin1 (Level.param 0)))
          (funext fun p => Fin.elim0 p) (funext fun i => Fin.elim0 i)
      rw [h]
      exact Defeq.lamDF boxWrapTy_typed .sortDF .sortDF wrapTy_typed wrapTy_typed
  have hmins : ∀ (t : wrapSig.SortIdx) (c : Fin (wrapSig.allNctors t)),
      boxWrapEnv[boxWrapCtx] ⊢ boxWrapMinors t c :
        boxWrapEnv.allCaseFnType wrapHead (fin1 (Level.param 0)) Fin.elim0 boxWrapMotives t c := by
    intro t c
    cases t with
    | inl s =>
      obtain rfl : s = 0 := Subsingleton.elim s 0
      obtain rfl : c = 0 := Subsingleton.elim c 0
      have htyEq : boxWrapEnv.allCaseFnType wrapHead (fin1 (Level.param 0)) Fin.elim0 boxWrapMotives (.inl 0) 0 =
          (.forallE (n := 1) boxWrapTy
            (.forallE ((Expr.lam boxWrapTy wrapTy).app (.var ⟨1, by decide⟩))
              ((Expr.lam wrapTy wrapTy).app
                (.ctor wrapHead 0 0 (fin1 (Level.param 0)) Fin.elim0 Fin.elim0 (fin1 (.var ⟨1, by decide⟩)))))) := by
        dsimp only [Env.allCaseFnType, Env.allCaseTele, Env.allFieldTele, Env.allIhTele,
          Env.allCaseType, Inductive.caseType,
          Ctor.fieldTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux,
          Ctor.ihTele, Ctor.ihType, Ctor.ihTypeWith, RecField.ihType,
          RecField.instantiatedType, RecField.instantiatedTelescope, RecField.instantiatedIndices,
          Inductive.motiveResult, Ctx.pi, Tele.foldr, Ctx.ofTypes, Ctx.substN,
          Expr.apps, Expr.applyBound, boxWrapMotives]
        refine congrArg₂ Expr.forallE ?_ (congrArg₂ Expr.forallE ?_ ?_)
        · rw [Expr.wkN_eq_rename, ren_wkN_zero, Expr.rename_id, ← boxWrap_sortType_inr (n := 1)]
          exact congrArg₂
            ((boxWrapEnv.get wrapHead).block.sortType wrapHead (.inr 0) (fin1 (Level.param 0)))
            (funext fun x => Fin.elim0 x) (funext fun x => Fin.elim0 x)
        · simp only [Expr.wkN_eq_rename, ren_wkN_zero, Expr.rename_id, lamB_rename]; rfl
        · simp only [Expr.wkN_eq_rename, lamW_rename]
          congr 1; congr 1
          · exact funext fun x => Fin.elim0 x
          · exact funext fun x => Fin.elim0 x
          · apply fin1_eq; rfl
      rw [htyEq]
      have hvar1 : boxWrapEnv[boxWrapCtx.snoc boxWrapTy] ⊢ .var ⟨1, by decide⟩ : boxWrapTy :=
        defeq_var_of ⟨1, by decide⟩
          (by dsimp [Ctx.get]; exact boxWrapTy_wk)
          boxWrapTy_typed
      have hdom2 := boxWrap_betaB (.var ⟨1, by decide⟩) hvar1
      have hvar1' : boxWrapEnv[(boxWrapCtx.snoc boxWrapTy).snoc ((Expr.lam boxWrapTy wrapTy).app (.var ⟨1, by decide⟩))] ⊢
          .var ⟨1, by decide⟩ : boxWrapTy :=
        defeq_var_of ⟨1, by decide⟩
          (by dsimp [Ctx.get]; rw [boxWrapTy_wk, boxWrapTy_wk])
          boxWrapTy_typed
      have hrecTy : ((boxWrapEnv.get wrapHead).block.ctors 0 0).recursiveFieldExpr
          (boxWrapEnv.get wrapHead).block wrapHead
          (fin1 (Level.param 0)) (Fin.elim0 : Fin 0 → Expr boxWrapSigs 1 3) Fin.elim0 0 = boxWrapTy := by
        dsimp only [Ctor.recursiveFieldExpr, RecField.instantiatedType, RecField.instantiatedTelescope,
          RecField.instantiatedIndices, Ctx.pi, Tele.foldr, Ctx.substN]
        rw [← boxWrap_sortType_inr (n := 3)]
        exact congrArg₂
          ((boxWrapEnv.get wrapHead).block.sortType wrapHead (.inr 0) (fin1 (Level.param 0)))
          (funext fun x => Fin.elim0 x) (funext fun x => Fin.elim0 x)
      have hctor : boxWrapEnv[(boxWrapCtx.snoc boxWrapTy).snoc ((Expr.lam boxWrapTy wrapTy).app (.var ⟨1, by decide⟩))] ⊢
          .ctor wrapHead 0 0 (fin1 (Level.param 0)) Fin.elim0 Fin.elim0 (fin1 (.var ⟨1, by decide⟩)) : wrapTy := by
        have hc := Defeq.ctorDF (E := boxWrapEnv)
          (Γ := (boxWrapCtx.snoc boxWrapTy).snoc ((Expr.lam boxWrapTy wrapTy).app (.var ⟨1, by decide⟩)))
          (η := wrapHead) (s := 0) (c := 0) (ls := fin1 (Level.param 0))
          (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (fds₁ := Fin.elim0) (fds₂ := Fin.elim0)
          (recFds₁ := fin1 (.var ⟨1, by decide⟩)) (recFds₂ := fin1 (.var ⟨1, by decide⟩))
          (fieldLevels := Fin.elim0)
          (fun p => Fin.elim0 p) (fun f => Fin.elim0 f)
          (fun | ⟨0, _⟩ => (by
            change Defeq boxWrapEnv _ (.var ⟨1, by decide⟩) (.var ⟨1, by decide⟩)
              (((boxWrapEnv.get wrapHead).block.ctors 0 0).recursiveFieldExpr
                (boxWrapEnv.get wrapHead).block wrapHead (fin1 (Level.param 0)) Fin.elim0 Fin.elim0 0)
            rw [hrecTy]; exact hvar1'))
          (fun f => Fin.elim0 f)
          (fun | ⟨0, _⟩ => (by
            change Defeq boxWrapEnv _
              (((boxWrapEnv.get wrapHead).block.ctors 0 0).recursiveFieldExpr
                (boxWrapEnv.get wrapHead).block wrapHead (fin1 (Level.param 0)) Fin.elim0 Fin.elim0 0)
              (((boxWrapEnv.get wrapHead).block.ctors 0 0).recursiveFieldExpr
                (boxWrapEnv.get wrapHead).block wrapHead (fin1 (Level.param 0)) Fin.elim0 Fin.elim0 0)
              (.sort (Level.param 0))
            rw [hrecTy]; exact boxWrapTy_typed))
          (by
            have h := wrapTy_typed (Γ := (boxWrapCtx.snoc boxWrapTy).snoc ((Expr.lam boxWrapTy wrapTy).app (.var ⟨1, by decide⟩)))
            have hti : (((boxWrapEnv.get wrapHead).block.ctors 0 0).targetIndex
                (fin1 (Level.param 0)) (Fin.elim0 : Fin 0 → Expr boxWrapSigs 1 3) Fin.elim0) = Fin.elim0 :=
              funext fun i => Fin.elim0 i
            have hlv : (boxWrapEnv.get wrapHead).block.level{fin1 (Level.param (0 : Param 1))} = Level.param 0 := by
              change (Level.param (0 : Param 1)){fin1 (Level.param 0)} = Level.param 0; simp [fin1]
            rw [hti, hlv]; exact h)
        convert hc using 1
        exact congrArg (Expr.ind wrapHead 0 (fin1 (Level.param 0)) Fin.elim0) (funext fun i => Fin.elim0 i)
      have hcod := boxWrap_betaW _ hctor
      have hdom2_wk : boxWrapEnv[(boxWrapCtx.snoc boxWrapTy).snoc ((Expr.lam boxWrapTy wrapTy).app (.var ⟨1, by decide⟩))] ⊢
          ((Expr.lam boxWrapTy wrapTy).app (.var ⟨1, by decide⟩)) ≡ wrapTy : .sort (Level.param 0) := by
        have hw := hdom2.wk ((Expr.lam boxWrapTy wrapTy).app (.var ⟨1, by decide⟩))
        change Defeq boxWrapEnv _
          (((Expr.lam boxWrapTy wrapTy).rename (Ren.wkFrom 2)).app (.var ⟨1, by decide⟩))
          (wrapTy.rename (Ren.wkFrom 2)) (.sort (Level.param 0)) at hw
        rwa [lamB_rename, wrapTy_rename] at hw
      have hvar2 : boxWrapEnv[(boxWrapCtx.snoc boxWrapTy).snoc ((Expr.lam boxWrapTy wrapTy).app (.var ⟨1, by decide⟩))] ⊢
          .var ⟨2, by decide⟩ : wrapTy := by
        have h := defeq_var_of ⟨2, by decide⟩
          (by
            dsimp [Ctx.get]
            change ((Expr.lam boxWrapTy wrapTy).rename (Ren.wkFrom 2)).app (.var ⟨1, by decide⟩) = _
            rw [lamB_rename]; rfl)
          hdom2_wk.left
        exact Defeq.defeqDF hdom2_wk h
      have hinner0 := Defeq.lamDF wrapTy_typed (hdom2.snocConv hcod.left) (hdom2.snocConv hcod.left)
        (hdom2.snocConv (Defeq.defeqDF hcod.symm hvar2))
        (hdom2.snocConv (Defeq.defeqDF hcod.symm hvar2))
      have hinner := Defeq.defeqDF (Defeq.forallEDF hdom2.symm (hdom2.snocConv hcod.left) hcod.left) hinner0
      have hinnerTy : boxWrapEnv[boxWrapCtx.snoc boxWrapTy] ⊢
          .forallE ((Expr.lam boxWrapTy wrapTy).app (.var ⟨1, by decide⟩))
            ((Expr.lam wrapTy wrapTy).app (.ctor wrapHead 0 0 (fin1 (Level.param 0)) Fin.elim0 Fin.elim0 (fin1 (.var ⟨1, by decide⟩)))) :
          .sort (Level.param 0) := by
        simpa [level_imax_self] using Defeq.forallEDF hdom2.left hcod.left hcod.left
      exact Defeq.lamDF boxWrapTy_typed hinnerTy hinnerTy hinner hinner
    | inr a =>
      obtain rfl : a = 0 := Subsingleton.elim a 0
      obtain rfl : c = 0 := Subsingleton.elim c 0
      have htyEq : boxWrapEnv.allCaseFnType wrapHead (fin1 (Level.param 0)) Fin.elim0 boxWrapMotives (.inr 0) 0 =
          (.forallE (n := 1) wrapTy
            (.forallE ((Expr.lam wrapTy wrapTy).app (.var ⟨1, by decide⟩))
              ((Expr.lam boxWrapTy wrapTy).app
                (.ctor boxHead 0 0 (fin1 (Level.param 0)) (fin1 wrapTy) (fin1 (.var ⟨1, by decide⟩)) Fin.elim0)))) := by
        dsimp only [Env.allCaseFnType, Env.allCaseTele, Env.allFieldTele, Env.allIhTele, Env.allCaseType,
          Ctor.fieldTele, Ctor.ordinaryFieldTele, Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux,
          AuxCtor.ihTele, AuxCtor.ihType, AuxCtor.ihTypeWith, AuxCtor.instantiatedIhTele,
          AuxCtor.instantiatedIhIndices, Inductive.auxCtorTerm, Inductive.motiveResult,
          Ctx.pi, Tele.foldr, Ctx.ofTypes, Ctx.substN, Expr.apps, Expr.applyBound, boxWrapMotives]
        rw [boxWrap_auxLevels, boxWrap_auxParams]
        refine congrArg₂ Expr.forallE ?_ (congrArg₂ Expr.forallE ?_ ?_)
        · dsimp [env_get_here, env_get_there, entry_map_inductive, entry_block_inductive,
            Entry.block_map, inductive_map_ctors, inductive_map_auxSorts, Ctor.map, Field.map,
            AuxSort.map, Ctor.ordinaryFieldExpr, fin1, Expr.subst, Expr.instL]
          rfl
        · dsimp only [AuxCtor.ihType, AuxCtor.ihTypeWith, AuxCtor.instantiatedIhTele,
            AuxCtor.instantiatedIhIndices, Inductive.motiveResult, Ctx.pi, Tele.foldr,
            Expr.apps, Expr.applyBound, boxWrapMotives, env_get_here, entry_map_inductive,
            entry_block_inductive, inductive_map_auxSorts, AuxSort.map, AuxCtor.map,
            Ctx.instSelf, Ctx.mapHead, Ctx.substN, fin1, Fin.append, Fin.addCases]
          simp only [Expr.wkN_eq_rename, ren_wkN_zero, Expr.rename_id, lamW_rename,
            Nat.zero_lt_one, dite_true]
          rfl
        · simp only [Expr.wkN_eq_rename, lamB_rename]
          congr 1
          have hcp : ((wrapSig.auxCtors 0 0).caseParams Fin.elim0 : Fin 0 → Expr boxWrapSigs 1 3) = Fin.elim0 :=
            funext fun x => Fin.elim0 x
          rw [hcp, boxWrap_auxParams (n := 3)]
          dsimp only [env_get_here, entry_map_inductive, entry_block_inductive,
            inductive_map_auxSorts, AuxSort.map, head_map_step, head_map_refl]
          congr 1
          · apply fin1_eq; rfl
          · exact funext fun x => Fin.elim0 x
      rw [htyEq]
      have hvar1 : boxWrapEnv[boxWrapCtx.snoc wrapTy] ⊢ .var ⟨1, by decide⟩ : wrapTy :=
        defeq_var_of ⟨1, by decide⟩
          (by dsimp [Ctx.get]; exact wrapTy_wk)
          wrapTy_typed
      have hdom2 := boxWrap_betaW (.var ⟨1, by decide⟩) hvar1
      have hvar1' : boxWrapEnv[(boxWrapCtx.snoc wrapTy).snoc ((Expr.lam wrapTy wrapTy).app (.var ⟨1, by decide⟩))] ⊢
          .var ⟨1, by decide⟩ : wrapTy :=
        defeq_var_of ⟨1, by decide⟩
          (by dsimp [Ctx.get]; rw [wrapTy_wk, wrapTy_wk])
          wrapTy_typed
      have hctor : boxWrapEnv[(boxWrapCtx.snoc wrapTy).snoc ((Expr.lam wrapTy wrapTy).app (.var ⟨1, by decide⟩))] ⊢
          .ctor boxHead 0 0 (fin1 (Level.param 0)) (fin1 wrapTy) (fin1 (.var ⟨1, by decide⟩)) Fin.elim0 : boxWrapTy := by
        have hc := Defeq.ctorDF (E := boxWrapEnv)
          (Γ := (boxWrapCtx.snoc wrapTy).snoc ((Expr.lam wrapTy wrapTy).app (.var ⟨1, by decide⟩)))
          (η := boxHead) (s := 0) (c := 0) (ls := fin1 (Level.param 0))
          (ps₁ := fin1 wrapTy) (ps₂ := fin1 wrapTy)
          (fds₁ := fin1 (.var ⟨1, by decide⟩)) (fds₂ := fin1 (.var ⟨1, by decide⟩))
          (recFds₁ := Fin.elim0) (recFds₂ := Fin.elim0)
          (recFieldLevels := Fin.elim0)
          (fun | ⟨0, _⟩ => wrapTy_typed)
          (fun | ⟨0, _⟩ => (by
            have h := hvar1'
            simpa [Ctor.ordinaryFieldExpr, env_get_here, env_get_there, entry_map_inductive,
              entry_block_inductive, Entry.block_map, inductive_map_ctors, Ctor.map, Field.map,
              fin1, Expr.subst_var] using h))
          (fun f => Fin.elim0 f)
          (fun | ⟨0, _⟩ => (by
            have h := wrapTy_typed (Γ := (boxWrapCtx.snoc wrapTy).snoc ((Expr.lam wrapTy wrapTy).app (.var ⟨1, by decide⟩)))
            simpa [Ctor.ordinaryFieldExpr, env_get_here, env_get_there, entry_map_inductive,
              entry_block_inductive, Entry.block_map, inductive_map_ctors, Ctor.map, Field.map,
              fin1, Expr.subst_var] using h))
          (fun f => Fin.elim0 f)
          (by
            have h := boxWrapTy_typed (Γ := (boxWrapCtx.snoc wrapTy).snoc ((Expr.lam wrapTy wrapTy).app (.var ⟨1, by decide⟩)))
            have hti : (((boxWrapEnv.get boxHead).block.ctors 0 0).targetIndex
                (fin1 (Level.param 0)) (fin1 wrapTy) (fin1 (.var ⟨1, by decide⟩ : Expr boxWrapSigs 1 3))) = Fin.elim0 :=
              funext fun i => Fin.elim0 i
            have hlv : (boxWrapEnv.get boxHead).block.level{fin1 (Level.param (0 : Param 1))} = Level.param 0 := by
              change (Level.param (0 : Param 1)){fin1 (Level.param 0)} = Level.param 0; simp [fin1]
            rw [hti, hlv]; exact h)
        convert hc using 1
        exact congrArg (Expr.ind boxHead 0 (fin1 (Level.param 0)) (fin1 wrapTy)) (funext fun i => Fin.elim0 i)
      have hcod := boxWrap_betaB _ hctor
      have hinner0 := Defeq.lamDF wrapTy_typed (hdom2.snocConv hcod.left) (hdom2.snocConv hcod.left)
        (hdom2.snocConv (Defeq.defeqDF hcod.symm hvar1'))
        (hdom2.snocConv (Defeq.defeqDF hcod.symm hvar1'))
      have hinner := Defeq.defeqDF (Defeq.forallEDF hdom2.symm (hdom2.snocConv hcod.left) hcod.left) hinner0
      have hinnerTy : boxWrapEnv[boxWrapCtx.snoc wrapTy] ⊢
          .forallE ((Expr.lam wrapTy wrapTy).app (.var ⟨1, by decide⟩))
            ((Expr.lam boxWrapTy wrapTy).app (.ctor boxHead 0 0 (fin1 (Level.param 0)) (fin1 wrapTy) (fin1 (.var ⟨1, by decide⟩)) Fin.elim0)) :
          .sort (Level.param 0) := by
        simpa [level_imax_self] using Defeq.forallEDF hdom2.left hcod.left hcod.left
      exact Defeq.lamDF wrapTy_typed hinnerTy hinnerTy hinner hinner
  have hmajPlain : boxWrapEnv[boxWrapCtx] ⊢ .var ⟨0, by decide⟩ : boxWrapTy :=
    defeq_var_of ⟨0, by decide⟩
      (by simp only [Ctx.get, Expr.wk, Expr.wkFrom, boxWrapTy_rename]; rfl)
      boxWrapTy_typed
  have hmaj : boxWrapEnv[boxWrapCtx] ⊢ .var ⟨0, by decide⟩ :
      (boxWrapEnv.get wrapHead).block.sortType wrapHead (.inr 0) (fin1 (Level.param 0)) Fin.elim0 Fin.elim0 := by
    rw [boxWrap_sortType_inr]; exact hmajPlain
  have hres : boxWrapEnv[boxWrapCtx] ⊢
      Inductive.motiveResult (boxWrapMotives (.inr 0)) Fin.elim0 (.var ⟨0, by decide⟩) :
      .sort (Level.param 0) :=
    (boxWrap_betaB (.var ⟨0, by decide⟩) hmajPlain).left
  exact Defeq.recrDF hallowed (fun p => Fin.elim0 p) hms hmins (fun i => Fin.elim0 i) hmaj hres

/-- Concrete Corollary 2.10 (`WHRed.structAuxIota_defeq`) on `boxWrapEnv`: eliminating a neutral
    `x : Box.{u} Wrap.{u}` through the auxiliary view reduces to `auxIotaRhs` on `Box.proj x`. -/
theorem boxWrap_structAuxIota :
    boxWrapEnv[boxWrapCtx] ⊢ boxWrapRecTerm ≡
      (boxWrapEnv.get wrapHead).block.auxIotaRhs wrapHead (fin1 (Level.param 0)) (Level.param 0)
        Fin.elim0 boxWrapMotives boxWrapMinors 0 0
        (fun f => boxWrapBox_isStructure.projTerm
          ((boxWrapEnv.get wrapHead).block.auxSorts 0).head
          ((boxWrapEnv.get wrapHead).block.auxLevels 0 (fin1 (Level.param 0)))
          ((boxWrapEnv.get wrapHead).block.auxParams wrapHead 0 (fin1 (Level.param 0)) Fin.elim0)
          (f.cast (((boxWrapEnv.get wrapHead).block.auxSorts 0).ctorArity_eq 0).1.symm)
          (.var ⟨0, by decide⟩))
        (fun f => (boxWrapBox_isStructure.no_recursive _ _).elim
          (f.cast (((boxWrapEnv.get wrapHead).block.auxSorts 0).ctorArity_eq 0).2.symm)) :
      Inductive.motiveResult (boxWrapMotives (.inr 0)) Fin.elim0 (.var ⟨0, by decide⟩) :=
  WHRed.structAuxIota_defeq boxWrapBox_isStructure boxWrapEnv_wf boxWrapCtx_ok boxWrapRecTerm_typed

/-- Chaining `boxWrap_structAuxIota` with two β steps evaluates `boxWrapRecTerm` concretely to
    `Box.proj x : Wrap.{u}`. -/
theorem boxWrap_structAuxIota_beta :
    boxWrapEnv[boxWrapCtx] ⊢ boxWrapRecTerm ≡ boxWrapProj : wrapTy := by
  have h1 := boxWrap_structAuxIota
  have hmaj : boxWrapEnv[boxWrapCtx] ⊢ .var ⟨0, by decide⟩ : boxWrapTy :=
    defeq_var_of ⟨0, by decide⟩
      (by simp only [Ctx.get, Expr.wk, Expr.wkFrom, boxWrapTy_rename]; rfl)
      boxWrapTy_typed
  have htyEq : boxWrapEnv[boxWrapCtx] ⊢
      Inductive.motiveResult (boxWrapMotives (.inr 0)) Fin.elim0 (.var ⟨0, by decide⟩) ≡
      wrapTy : .sort (Level.param 0) :=
    boxWrap_betaB (.var ⟨0, by decide⟩) hmaj
  have hrhsEq :
      (boxWrapEnv.get wrapHead).block.auxIotaRhs wrapHead (fin1 (Level.param 0)) (Level.param 0)
        Fin.elim0 boxWrapMotives boxWrapMinors 0 0
        (fun f => boxWrapBox_isStructure.projTerm
          ((boxWrapEnv.get wrapHead).block.auxSorts 0).head
          ((boxWrapEnv.get wrapHead).block.auxLevels 0 (fin1 (Level.param 0)))
          ((boxWrapEnv.get wrapHead).block.auxParams wrapHead 0 (fin1 (Level.param 0)) Fin.elim0)
          (f.cast (((boxWrapEnv.get wrapHead).block.auxSorts 0).ctorArity_eq 0).1.symm)
          (.var ⟨0, by decide⟩))
        (fun f => (boxWrapBox_isStructure.no_recursive _ _).elim
          (f.cast (((boxWrapEnv.get wrapHead).block.auxSorts 0).ctorArity_eq 0).2.symm)) =
      ((boxWrapMinors (.inr 0) 0).app boxWrapProj).app
        (.recr wrapHead (.inl 0) (fin1 (Level.param 0)) (Level.param 0)
          Fin.elim0 boxWrapMotives boxWrapMinors Fin.elim0 boxWrapProj) := by
    dsimp only [Inductive.auxIotaRhs, Inductive.auxIotaIHs, AuxCtor.iotaIH, AuxCtor.instantiatedIhTele,
      AuxCtor.instantiatedIhIndices, Ctx.lam, Tele.foldr, Expr.apps, Expr.applyBound,
      Fin.append, Fin.addCases]
    simp only [Fin.foldl_zero, Fin.foldl_succ]
    rw [boxWrap_auxLevels, boxWrap_auxParams]
    dsimp only [env_get_here, entry_map_inductive, entry_block_inductive,
      inductive_map_auxSorts, AuxSort.map, AuxCtor.map, head_map_step, head_map_refl,
      Ctx.instSelf, Ctx.mapHead, Ctx.substN, fin1, boxWrapProj, wrapHead, boxHead]
    simp only [Expr.wkN_eq_rename, ren_wkN_zero, Expr.rename_id, Nat.zero_lt_one, dite_true]
    congr 1
    exact congrArg₂
      (fun ps is => Expr.recr wrapHead (.inl 0) (fin1 (Level.param 0)) (Level.param 0)
        ps boxWrapMotives boxWrapMinors is boxWrapProj)
      (funext fun p => Fin.elim0 p) (funext fun i => Fin.elim0 i)
  rw [hrhsEq] at h1
  have h1' := Defeq.defeqDF htyEq h1
  have hβ1 := WHRed.defeq boxWrapEnv_wf (WHRed.frame (K := .app _) .beta) boxWrapCtx_ok h1'.right
  have hβ2 := WHRed.defeq boxWrapEnv_wf .beta boxWrapCtx_ok hβ1.right
  have hfinal := h1'.trans (hβ1.trans hβ2)
  simp only [Expr.inst, Expr.subst_var, Subst.extend, Subst.lift] at hfinal
  change boxWrapEnv[boxWrapCtx] ⊢ boxWrapRecTerm ≡ boxWrapProj.wk.inst _ : wrapTy at hfinal
  rwa [Expr.inst_wk] at hfinal

end BoxWrapComputation

end

end Metalean.NestedExamples
