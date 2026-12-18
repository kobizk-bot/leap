module

public import SessionTheory.Inductive.FamAx
public import SessionTheory.Inductive.FamAxBridge
public import Metalean.Typing.Map
public import Metalean.Checker.Value.Projection

/-!
# Family-Axiom Instantiation Metatheorem

Generalizes `Layered.Check.famAxTarget_to_noRec` to an arbitrary environment prefix
`pre : E₀.as ⟶ E₁.as`, arbitrary rule set `K₁` satisfying `HeadRuleSet.MapsTo pre.sigs .all K₁`,
and arbitrary closed axiom types `A : Fin k → Expr ζ₀ ℓ₀ 0`.

Contains:
- `axMap`, `axMapCtx`, and `NoSelfCtorRecr` preservation;
- commutation lemmas (`axMap_{rename,wk,apps,subst,inst,instL,of_prefix,id}` and `axMapCtx_*`);
- `AxInst` and `axInst_sound` (+ `axInst_typeEq`, `axInst_teleWF`);
- General rule-set helpers (`ctx_lam_typed_R`, `typeEqR_{retype,symm,trans,forallE,pi_congr}`);
- Instance 1: congruence of axiom types (`axEnv_congr`, `axEnv_typeEq_congr`, `axEnv_teleWF_congr`);
- Instance 2: collapse into `E₀` (`axInstCollapse`, `axEnv_collapse_sound`) and R1 (`axEnv_conservative`).
-/

@[expose] public section

namespace Model

open CategoryTheory Metalean Metalean.Checker.Value
open Leap.SessionTheory (famAxSigs famAxPrefix famAxHeadOf FamAxHead classifyFamAxHead unstepFamAxHead
  axEnvAux axEnv axEnvPrefix axEnvPrefix_sigs axEnvAux_get_base axEnvAux_get_fam)

set_option autoImplicit false

/-! ### 1. Pure head-substitution (`axMap`, `axMapCtx`) and `NoSelfCtorRecr` -/

/-- Structural translation of an expression from `famAxSigs ζ₀ ℓ₀ k` into `ζ₁`, mapping each
predecessor head along `pre : ζ₀ ⟶ ζ₁` and each family axiom `j` at universe arguments `ls` to
`(target j ls).wkClosed`. -/
def axMap {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ : Nat} : {n : Nat} → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n → Expr ζ₁ ℓ n
  | _, .var v => .var v
  | _, .sort l => .sort l
  | _, .const (kind := _) (nlevels := _) η ls =>
    match classifyFamAxHead ζ₀ ℓ₀ k η with
    | .base η₀ => .const (η₀.map pre) ls
    | .fam j => (target j ls).wkClosed
  | _, .ind η s ls ps is =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .ind (η₀.map pre) s ls (fun p => axMap pre target (ps p)) (fun i => axMap pre target (is i))
  | _, .ctor η s c ls ps fds recFds =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .ctor (η₀.map pre) s c ls (fun p => axMap pre target (ps p))
      (fun f => axMap pre target (fds f)) (fun r => axMap pre target (recFds r))
  | _, .recr η s ls l ps ms mins is maj =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .recr (η₀.map pre) s ls l (fun p => axMap pre target (ps p))
      (fun t => axMap pre target (ms t)) (fun t c => axMap pre target (mins t c))
      (fun i => axMap pre target (is i)) (axMap pre target maj)
  | _, .quot η l α r =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quot (η₀.map pre) l (axMap pre target α) (axMap pre target r)
  | _, .quotMk η l α r a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotMk (η₀.map pre) l (axMap pre target α) (axMap pre target r) (axMap pre target a)
  | _, .quotLift η l₁ l₂ α r β f h a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotLift (η₀.map pre) l₁ l₂ (axMap pre target α) (axMap pre target r)
      (axMap pre target β) (axMap pre target f) (axMap pre target h) (axMap pre target a)
  | _, .quotInd η l α r β f a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotInd (η₀.map pre) l (axMap pre target α) (axMap pre target r)
      (axMap pre target β) (axMap pre target f) (axMap pre target a)
  | _, .app f a => .app (axMap pre target f) (axMap pre target a)
  | _, .lam t b => .lam (axMap pre target t) (axMap pre target b)
  | _, .forallE t b => .forallE (axMap pre target t) (axMap pre target b)
  | _, .letE t v b => .letE (axMap pre target t) (axMap pre target v) (axMap pre target b)

private theorem axMap_var {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat} (v : Var n) :
    axMap pre target (.var v : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) = .var v := rfl
private theorem axMap_sort {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat} (u : Level ℓ) :
    axMap pre target (.sort u : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) = .sort u := rfl
theorem axMap_const {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat}
    {ck : ConstKind} {nl : Nat} (η : Head (famAxSigs ζ₀ ℓ₀ k) (.const ck nl)) (ls : Fin nl → Level ℓ) :
    axMap pre target (.const η ls : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) =
      match classifyFamAxHead ζ₀ ℓ₀ k η with
      | .base η₀ => .const (η₀.map pre) ls
      | .fam j => (target j ls).wkClosed := rfl
private theorem axMap_ind {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat} {ι : IndSig}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι)) (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) (is : Fin (ι.nindices s) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre target (.ind η s ls ps is) =
      .ind ((unstepFamAxHead (by intro h; cases h) η).1.map pre) s ls
        (fun p => axMap pre target (ps p)) (fun i => axMap pre target (is i)) := rfl
private theorem axMap_ctor {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat} {ι : IndSig}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (fds : Fin (ι.ctors s c).nfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (recFds : Fin (ι.ctors s c).nrecFields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre target (.ctor η s c ls ps fds recFds) =
      .ctor ((unstepFamAxHead (by intro h; cases h) η).1.map pre) s c ls
        (fun p => axMap pre target (ps p)) (fun f => axMap pre target (fds f))
        (fun r => axMap pre target (recFds r)) := rfl
private theorem axMap_recr {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat} {ι : IndSig}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι)) (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ)
    (l : Level ℓ) (ps : Fin ι.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (ms : ι.SortIdx → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (is : Fin (ι.allNindices s) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) (maj : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre target (.recr η s ls l ps ms mins is maj) =
      .recr ((unstepFamAxHead (by intro h; cases h) η).1.map pre) s ls l
        (fun p => axMap pre target (ps p)) (fun t => axMap pre target (ms t))
        (fun t c => axMap pre target (mins t c)) (fun i => axMap pre target (is i))
        (axMap pre target maj) := rfl
private theorem axMap_quot {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) .quot) (l : Level ℓ) (α r : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre target (.quot η l α r) =
      .quot ((unstepFamAxHead (by intro h; cases h) η).1.map pre) l
        (axMap pre target α) (axMap pre target r) := rfl
private theorem axMap_quotMk {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) .quot) (l : Level ℓ) (α r a : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre target (.quotMk η l α r a) =
      .quotMk ((unstepFamAxHead (by intro h; cases h) η).1.map pre) l
        (axMap pre target α) (axMap pre target r) (axMap pre target a) := rfl
private theorem axMap_quotLift {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) .quot) (l₁ l₂ : Level ℓ) (α r β f h a : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre target (.quotLift η l₁ l₂ α r β f h a) =
      .quotLift ((unstepFamAxHead (by intro h; cases h) η).1.map pre) l₁ l₂
        (axMap pre target α) (axMap pre target r) (axMap pre target β)
        (axMap pre target f) (axMap pre target h) (axMap pre target a) := rfl
private theorem axMap_quotInd {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) .quot) (l : Level ℓ) (α r β f a : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre target (.quotInd η l α r β f a) =
      .quotInd ((unstepFamAxHead (by intro h; cases h) η).1.map pre) l
        (axMap pre target α) (axMap pre target r) (axMap pre target β)
        (axMap pre target f) (axMap pre target a) := rfl
private theorem axMap_app {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat}
    (f a : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre target (.app f a) = .app (axMap pre target f) (axMap pre target a) := rfl
private theorem axMap_lamE {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat}
    (t : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) (b : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ (n + 1)) :
    axMap pre target (.lam t b) = .lam (axMap pre target t) (axMap pre target b) := rfl
private theorem axMap_forallE {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat}
    (t : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) (b : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ (n + 1)) :
    axMap pre target (.forallE t b) = .forallE (axMap pre target t) (axMap pre target b) := rfl
private theorem axMap_letE {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ n : Nat}
    (t v : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) (b : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ (n + 1)) :
    axMap pre target (.letE t v b) = .letE (axMap pre target t) (axMap pre target v) (axMap pre target b) := rfl

def axMapCtx {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ a b : Nat} (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b) : Ctx ζ₁ ℓ a b :=
  Tele.map (fun _ e => axMap pre target e) Δ

theorem Expr.NoSelfCtorRecr.map_step {ζ : Sigs} {ι : IndSig} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    (e.map (.step (sig := .inductive ι) .refl)).NoSelfCtorRecr := by
  induction e with
  | var _ => trivial
  | sort _ => trivial
  | const _ _ => trivial
  | ind _ _ _ _ _ ihp ihi => exact ⟨ihp, ihi⟩
  | ctor _ _ _ _ _ _ _ ihp ihf ihr => exact ⟨ihp, ihf, ihr⟩
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihj => exact ⟨ihp, ihm, ihmin, ihi, ihj⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα, ihr⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα, ihr, iha⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha => exact ⟨ihα, ihr, ihβ, ihf, ihh, iha⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha => exact ⟨ihα, ihr, ihβ, ihf, iha⟩
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ iht ihb => exact ⟨iht, ihb⟩
  | forallE _ _ iht ihb => exact ⟨iht, ihb⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩

theorem Ctx.noSelfCtorRecr_renameN {ζ : Sigs} {ι : IndSig} {ℓ m n : Nat} (ρ : Ren m n)
    {k : Nat} {Δ : Ctx (ζ.snoc (.inductive ι)) ℓ m (m + k)}
    (h : Δ.Forall fun _ t => t.NoSelfCtorRecr) :
    (Ctx.renameN ρ Δ).Forall fun _ t => t.NoSelfCtorRecr := by
  induction Δ using Tele.addInduction with
  | nil => exact .nil
  | snoc _ Δ t ih =>
    cases h with
    | snoc hΔ ht => exact .snoc (ih hΔ) (ht.rename _)

theorem axMap_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig} {ℓ₀ k : Nat}
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr (ζ₀.snoc (.inductive ι)) ℓ 0)
    (ht : ∀ j {ℓ : Nat} (ls : Fin ℓ₀ → Level ℓ), (target j ls).NoSelfCtorRecr)
    {ℓ n : Nat} (e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    (axMap (.step .refl) target e).NoSelfCtorRecr := by
  induction e with
  | var _ => trivial
  | sort _ => trivial
  | const η ls =>
    rw [axMap_const]
    cases classifyFamAxHead ζ₀ ℓ₀ k η with
    | base _ => trivial
    | fam j =>
      change (target j ls).wkClosed.NoSelfCtorRecr
      rw [Expr.wkClosed_eq_rename]
      exact (ht j ls).rename _
  | ind _ _ _ _ _ ihp ihi => exact ⟨ihp, ihi⟩
  | ctor _ _ _ _ _ _ _ ihp ihf ihr => exact ⟨ihp, ihf, ihr⟩
  | recr _ _ _ _ _ _ _ _ _ ihp ihm ihmin ihi ihj => exact ⟨ihp, ihm, ihmin, ihi, ihj⟩
  | quot _ _ _ _ ihα ihr => exact ⟨ihα, ihr⟩
  | quotMk _ _ _ _ _ ihα ihr iha => exact ⟨ihα, ihr, iha⟩
  | quotLift _ _ _ _ _ _ _ _ _ ihα ihr ihβ ihf ihh iha => exact ⟨ihα, ihr, ihβ, ihf, ihh, iha⟩
  | quotInd _ _ _ _ _ _ _ ihα ihr ihβ ihf iha => exact ⟨ihα, ihr, ihβ, ihf, iha⟩
  | app _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ iht ihb => exact ⟨iht, ihb⟩
  | forallE _ _ iht ihb => exact ⟨iht, ihb⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht, ihv, ihb⟩

theorem axMapCtx_noSelfCtorRecr {ζ₀ : Sigs} {ι : IndSig} {ℓ₀ k : Nat}
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr (ζ₀.snoc (.inductive ι)) ℓ 0)
    (ht : ∀ j {ℓ : Nat} (ls : Fin ℓ₀ → Level ℓ), (target j ls).NoSelfCtorRecr)
    {ℓ a b : Nat} (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b) :
    (axMapCtx (.step .refl) target Δ).Forall fun _ t => t.NoSelfCtorRecr := by
  induction Δ with
  | nil => exact .nil
  | snoc _ t ih => exact .snoc ih (axMap_noSelfCtorRecr target ht t)

/-! ### 2. Head classification lemmas for `Leap.SessionTheory.famAxSigs` -/

theorem head_map_famAxPrefix_inj {ζ₀ : Sigs} {ℓ₀ : Nat} :
    ∀ (k : Nat) {sig : Sig} {η₁ η₂ : Head ζ₀ sig},
      η₁.map (famAxPrefix ζ₀ ℓ₀ k) = η₂.map (famAxPrefix ζ₀ ℓ₀ k) → η₁ = η₂
  | 0, _, _, _, h => h
  | k + 1, _, _, _, h => head_map_famAxPrefix_inj k (Head.there.inj h)

theorem head_map_famAxPrefix_ne_fam {ζ₀ : Sigs} {ℓ₀ : Nat} :
    ∀ (k : Nat) (η₀ : Head ζ₀ (.const .axiom ℓ₀)) (s : Fin k),
      η₀.map (famAxPrefix ζ₀ ℓ₀ k) ≠ famAxHeadOf ζ₀ ℓ₀ k s
  | 0, _, s => s.elim0
  | k + 1, η₀, s => by
    by_cases h : s.val = k
    · simp only [famAxHeadOf, h, ↓reduceDIte]
      intro hc; cases hc
    · simp only [famAxHeadOf, h, ↓reduceDIte]
      intro heq
      exact head_map_famAxPrefix_ne_fam k η₀ ⟨s.val, by omega⟩ (Head.there.inj heq)

theorem classifyFamAxHead_base {ζ₀ : Sigs} {ℓ₀ : Nat} :
    ∀ (k : Nat) {sig : Sig} (η₀ : Head ζ₀ sig),
      classifyFamAxHead ζ₀ ℓ₀ k (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) = .base η₀
  | 0, _, _ => rfl
  | k + 1, _, η₀ => by
    simp only [famAxPrefix, Head.map, classifyFamAxHead, classifyFamAxHead_base k η₀]
    rfl

theorem unstepFamAxHead_base {ζ₀ : Sigs} {ℓ₀ k : Nat} {sig : Sig}
    (hne : sig ≠ .const .axiom ℓ₀) (η₀ : Head ζ₀ sig) :
    (unstepFamAxHead hne (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).1 = η₀ := by
  have h := (unstepFamAxHead hne (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).2
  exact (head_map_famAxPrefix_inj k h).symm

/-! ### 3. Commutation lemmas for `axMap` and `axMapCtx` -/

theorem axMap_rename {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ m n : Nat} (r : Ren m n) :
    ∀ (e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ m),
      (axMap pre target e).rename r = axMap pre target (e.rename r)
  | .var _ => rfl
  | .sort _ => rfl
  | .const η ls => by
    change (axMap pre target (.const η ls)).rename r = axMap pre target (.const η ls)
    rw [axMap_const, axMap_const]
    cases classifyFamAxHead ζ₀ ℓ₀ k η with
    | base _ => rfl
    | fam j => exact Expr.wkClosed_rename r (target j ls)
  | .ind η s ls ps is => by
    change Expr.ind _ _ _ _ _ = Expr.ind _ _ _ _ _
    congr 1
    · funext p; exact axMap_rename pre target r (ps p)
    · funext i; exact axMap_rename pre target r (is i)
  | .ctor η s c ls ps fds recFds => by
    change Expr.ctor _ _ _ _ _ _ _ = Expr.ctor _ _ _ _ _ _ _
    congr 1
    · funext p; exact axMap_rename pre target r (ps p)
    · funext f; exact axMap_rename pre target r (fds f)
    · funext j; exact axMap_rename pre target r (recFds j)
  | .recr η s ls l ps ms mins is maj => by
    change Expr.recr _ _ _ _ _ _ _ _ _ = Expr.recr _ _ _ _ _ _ _ _ _
    congr 1
    · funext p; exact axMap_rename pre target r (ps p)
    · funext t; exact axMap_rename pre target r (ms t)
    · funext t c; exact axMap_rename pre target r (mins t c)
    · funext i; exact axMap_rename pre target r (is i)
    · exact axMap_rename pre target r maj
  | .quot _ _ α ρ => by
    change Expr.quot _ _ _ _ = Expr.quot _ _ _ _
    rw [axMap_rename pre target r α, axMap_rename pre target r ρ]
  | .quotMk _ _ α ρ a => by
    change Expr.quotMk _ _ _ _ _ = Expr.quotMk _ _ _ _ _
    rw [axMap_rename pre target r α, axMap_rename pre target r ρ, axMap_rename pre target r a]
  | .quotLift _ _ _ α ρ β f h a => by
    change Expr.quotLift _ _ _ _ _ _ _ _ _ = Expr.quotLift _ _ _ _ _ _ _ _ _
    rw [axMap_rename pre target r α, axMap_rename pre target r ρ, axMap_rename pre target r β,
      axMap_rename pre target r f, axMap_rename pre target r h, axMap_rename pre target r a]
  | .quotInd _ _ α ρ β f a => by
    change Expr.quotInd _ _ _ _ _ _ _ = Expr.quotInd _ _ _ _ _ _ _
    rw [axMap_rename pre target r α, axMap_rename pre target r ρ, axMap_rename pre target r β,
      axMap_rename pre target r f, axMap_rename pre target r a]
  | .app f a => by
    change Expr.app _ _ = Expr.app _ _
    rw [axMap_rename pre target r f, axMap_rename pre target r a]
  | .lam t b => by
    change Expr.lam _ _ = Expr.lam _ _
    rw [axMap_rename pre target r t, axMap_rename pre target r.lift b]
  | .forallE t b => by
    change Expr.forallE _ _ = Expr.forallE _ _
    rw [axMap_rename pre target r t, axMap_rename pre target r.lift b]
  | .letE t v b => by
    change Expr.letE _ _ _ = Expr.letE _ _ _
    rw [axMap_rename pre target r t, axMap_rename pre target r v, axMap_rename pre target r.lift b]

@[simp] theorem axMap_wkFrom {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ n : Nat} (cut : Nat) (e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre target (e.wkFrom cut) = (axMap pre target e).wkFrom cut :=
  (axMap_rename pre target (Ren.wkFrom cut) e).symm

@[simp] theorem axMap_wk {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ n : Nat} (e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre target e.wk = (axMap pre target e).wk :=
  axMap_wkFrom pre target n e

@[simp] theorem axMap_wkN {ζ₀ ζ₁ : Sigs} {ℓ₀ kf : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin kf → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ n : Nat} (e : Expr (famAxSigs ζ₀ ℓ₀ kf) ℓ n) (k : Nat) :
    axMap pre target (e.wkN k) = (axMap pre target e).wkN k := by
  simp only [Expr.wkN_eq_rename, ← axMap_rename]

theorem axMap_apps {ζ₀ ζ₁ : Sigs} {ℓ₀ kf : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin kf → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ n k : Nat} (f : Expr (famAxSigs ζ₀ ℓ₀ kf) ℓ n)
    (xs : Fin k → Expr (famAxSigs ζ₀ ℓ₀ kf) ℓ n) :
    axMap pre target (f.apps xs) = (axMap pre target f).apps (fun j => axMap pre target (xs j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Expr.apps, Fin.foldl_succ_last, axMap_app]
    exact congrArg (fun g => Expr.app g (axMap pre target (xs (Fin.last k))))
      (ih (fun i => xs i.castSucc))

private theorem axMap_subst_lift {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ m n : Nat} (σ : Subst (famAxSigs ζ₀ ℓ₀ k) ℓ m n) :
    Subst.lift (fun v => axMap pre target (σ v)) = fun v => axMap pre target (σ.lift v) := by
  funext v
  cases v using Fin.lastCases with
  | last => rw [Subst.lift_last, Subst.lift_last]; rfl
  | cast w => rw [Subst.lift_castSucc, Subst.lift_castSucc, axMap_wk]

theorem axMap_subst {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ m n : Nat} (σ : Subst (famAxSigs ζ₀ ℓ₀ k) ℓ m n) :
    ∀ (e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ m),
      (axMap pre target e).subst (fun v => axMap pre target (σ v)) = axMap pre target (e.subst σ)
  | .var _ => rfl
  | .sort _ => rfl
  | .const η ls => by
    change (axMap pre target (.const η ls)).subst _ = axMap pre target (.const η ls)
    rw [axMap_const, axMap_const]
    cases classifyFamAxHead ζ₀ ℓ₀ k η with
    | base _ => rfl
    | fam j => exact Expr.wkClosed_subst (target j ls) _
  | .ind η s ls ps is => by
    change Expr.ind _ _ _ _ _ = Expr.ind _ _ _ _ _
    congr 1
    · funext p; exact axMap_subst pre target σ (ps p)
    · funext i; exact axMap_subst pre target σ (is i)
  | .ctor η s c ls ps fds recFds => by
    change Expr.ctor _ _ _ _ _ _ _ = Expr.ctor _ _ _ _ _ _ _
    congr 1
    · funext p; exact axMap_subst pre target σ (ps p)
    · funext f; exact axMap_subst pre target σ (fds f)
    · funext j; exact axMap_subst pre target σ (recFds j)
  | .recr η s ls l ps ms mins is maj => by
    change Expr.recr _ _ _ _ _ _ _ _ _ = Expr.recr _ _ _ _ _ _ _ _ _
    congr 1
    · funext p; exact axMap_subst pre target σ (ps p)
    · funext t; exact axMap_subst pre target σ (ms t)
    · funext t c; exact axMap_subst pre target σ (mins t c)
    · funext i; exact axMap_subst pre target σ (is i)
    · exact axMap_subst pre target σ maj
  | .quot _ _ α ρ => by
    change Expr.quot _ _ _ _ = Expr.quot _ _ _ _
    rw [axMap_subst pre target σ α, axMap_subst pre target σ ρ]
  | .quotMk _ _ α ρ a => by
    change Expr.quotMk _ _ _ _ _ = Expr.quotMk _ _ _ _ _
    rw [axMap_subst pre target σ α, axMap_subst pre target σ ρ, axMap_subst pre target σ a]
  | .quotLift _ _ _ α ρ β f h a => by
    change Expr.quotLift _ _ _ _ _ _ _ _ _ = Expr.quotLift _ _ _ _ _ _ _ _ _
    rw [axMap_subst pre target σ α, axMap_subst pre target σ ρ, axMap_subst pre target σ β,
      axMap_subst pre target σ f, axMap_subst pre target σ h, axMap_subst pre target σ a]
  | .quotInd _ _ α ρ β f a => by
    change Expr.quotInd _ _ _ _ _ _ _ = Expr.quotInd _ _ _ _ _ _ _
    rw [axMap_subst pre target σ α, axMap_subst pre target σ ρ, axMap_subst pre target σ β,
      axMap_subst pre target σ f, axMap_subst pre target σ a]
  | .app f a => by
    change Expr.app _ _ = Expr.app _ _
    rw [axMap_subst pre target σ f, axMap_subst pre target σ a]
  | .lam t b => by
    change Expr.lam _ _ = Expr.lam _ _
    rw [axMap_subst pre target σ t, axMap_subst_lift pre target σ, axMap_subst pre target σ.lift b]
  | .forallE t b => by
    change Expr.forallE _ _ = Expr.forallE _ _
    rw [axMap_subst pre target σ t, axMap_subst_lift pre target σ, axMap_subst pre target σ.lift b]
  | .letE t v b => by
    change Expr.letE _ _ _ = Expr.letE _ _ _
    rw [axMap_subst pre target σ t, axMap_subst pre target σ v, axMap_subst_lift pre target σ,
      axMap_subst pre target σ.lift b]

theorem axMap_inst {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ n : Nat} (b : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ (n + 1)) (a : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    (axMap pre target b).inst (axMap pre target a) = axMap pre target (b.inst a) := by
  unfold Expr.inst
  rw [← axMap_subst]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last => rw [Subst.extend_last, Subst.extend_last]
  | cast w => rw [Subst.extend_castSucc, Subst.extend_castSucc]; rfl

theorem axMap_instL {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    (ht_instL : ∀ j {ℓ₁ ℓ₂} (ls : Fin ℓ₀ → Level ℓ₁) (ls' : Param ℓ₁ → Level ℓ₂),
      (target j ls){ls'} = target j (fun i => (ls i){ls'}))
    {ℓ₁ ℓ₂ n : Nat} (ls' : Param ℓ₁ → Level ℓ₂) :
    ∀ (e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ₁ n),
      (axMap pre target e){ls'} = axMap pre target e{ls'}
  | .var _ => rfl
  | .sort _ => rfl
  | .const η ls => by
    rw [Expr.inst_const, axMap_const, axMap_const]
    cases classifyFamAxHead ζ₀ ℓ₀ k η with
    | base _ => rfl
    | fam j =>
      change (target j ls).wkClosed{ls'} = (target j (fun i => (ls i){ls'})).wkClosed
      rw [Expr.instL_wkClosed, ht_instL]
  | .ind η s ls ps is => by
    change Expr.ind _ _ _ _ _ = Expr.ind _ _ _ _ _
    congr 1
    · funext p; exact axMap_instL pre target ht_instL ls' (ps p)
    · funext i; exact axMap_instL pre target ht_instL ls' (is i)
  | .ctor η s c ls ps fds recFds => by
    change Expr.ctor _ _ _ _ _ _ _ = Expr.ctor _ _ _ _ _ _ _
    congr 1
    · funext p; exact axMap_instL pre target ht_instL ls' (ps p)
    · funext f; exact axMap_instL pre target ht_instL ls' (fds f)
    · funext j; exact axMap_instL pre target ht_instL ls' (recFds j)
  | .recr η s ls l ps ms mins is maj => by
    change Expr.recr _ _ _ _ _ _ _ _ _ = Expr.recr _ _ _ _ _ _ _ _ _
    congr 1
    · funext p; exact axMap_instL pre target ht_instL ls' (ps p)
    · funext t; exact axMap_instL pre target ht_instL ls' (ms t)
    · funext t c; exact axMap_instL pre target ht_instL ls' (mins t c)
    · funext i; exact axMap_instL pre target ht_instL ls' (is i)
    · exact axMap_instL pre target ht_instL ls' maj
  | .quot _ _ α ρ => by
    rw [Expr.inst_quot, axMap_quot, axMap_quot, Expr.inst_quot,
      axMap_instL pre target ht_instL ls' α, axMap_instL pre target ht_instL ls' ρ]
  | .quotMk _ _ α ρ a => by
    rw [Expr.inst_quotMk, axMap_quotMk, axMap_quotMk, Expr.inst_quotMk,
      axMap_instL pre target ht_instL ls' α, axMap_instL pre target ht_instL ls' ρ,
      axMap_instL pre target ht_instL ls' a]
  | .quotLift _ _ _ α ρ β f h a => by
    rw [Expr.inst_quotLift, axMap_quotLift, axMap_quotLift, Expr.inst_quotLift,
      axMap_instL pre target ht_instL ls' α, axMap_instL pre target ht_instL ls' ρ,
      axMap_instL pre target ht_instL ls' β, axMap_instL pre target ht_instL ls' f,
      axMap_instL pre target ht_instL ls' h, axMap_instL pre target ht_instL ls' a]
  | .quotInd _ _ α ρ β f a => by
    rw [Expr.inst_quotInd, axMap_quotInd, axMap_quotInd, Expr.inst_quotInd,
      axMap_instL pre target ht_instL ls' α, axMap_instL pre target ht_instL ls' ρ,
      axMap_instL pre target ht_instL ls' β, axMap_instL pre target ht_instL ls' f,
      axMap_instL pre target ht_instL ls' a]
  | .app f a => by
    rw [axMap_app]
    exact congrArg₂ Expr.app (axMap_instL pre target ht_instL ls' f)
      (axMap_instL pre target ht_instL ls' a)
  | .lam t b => by
    rw [Expr.inst_lam, axMap_lamE, axMap_lamE, Expr.inst_lam,
      axMap_instL pre target ht_instL ls' t, axMap_instL pre target ht_instL ls' b]
  | .forallE t b => by
    rw [Expr.inst_forallE, axMap_forallE, axMap_forallE, Expr.inst_forallE,
      axMap_instL pre target ht_instL ls' t, axMap_instL pre target ht_instL ls' b]
  | .letE t v b => by
    rw [Expr.inst_letE, axMap_letE, axMap_letE, Expr.inst_letE,
      axMap_instL pre target ht_instL ls' t, axMap_instL pre target ht_instL ls' v,
      axMap_instL pre target ht_instL ls' b]

private theorem axMap_of_prefix_head {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ n : Nat} :
    ∀ (e : Expr ζ₀ ℓ n),
      axMap pre target (e.mapHead (famAxPrefix ζ₀ ℓ₀ k).toHeadRen) =
        e.mapHead pre.toHeadRen
  | .var _ => rfl
  | .sort _ => rfl
  | .const η₀ ls => by
    change axMap pre target (.const (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls) = .const (η₀.map pre) ls
    rw [axMap_const, classifyFamAxHead_base]
  | .ind η₀ s ls ps is => by
    change Expr.ind ((unstepFamAxHead _ (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).1.map pre) s ls _ _ =
      Expr.ind (η₀.map pre) s ls _ _
    rw [unstepFamAxHead_base]
    exact congrArg₂ (Expr.ind (η₀.map pre) s ls)
      (funext fun p => axMap_of_prefix_head pre target (ps p))
      (funext fun i => axMap_of_prefix_head pre target (is i))
  | .ctor η₀ s c ls ps fds recFds => by
    change Expr.ctor ((unstepFamAxHead _ (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).1.map pre) s c ls _ _ _ =
      Expr.ctor (η₀.map pre) s c ls _ _ _
    rw [unstepFamAxHead_base]
    congr 1
    · funext p; exact axMap_of_prefix_head pre target (ps p)
    · funext f; exact axMap_of_prefix_head pre target (fds f)
    · funext j; exact axMap_of_prefix_head pre target (recFds j)
  | .recr η₀ s ls l ps ms mins is maj => by
    change Expr.recr ((unstepFamAxHead _ (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).1.map pre) s ls l _ _ _ _ _ =
      Expr.recr (η₀.map pre) s ls l _ _ _ _ _
    rw [unstepFamAxHead_base]
    congr 1
    · funext p; exact axMap_of_prefix_head pre target (ps p)
    · funext t; exact axMap_of_prefix_head pre target (ms t)
    · funext t c; exact axMap_of_prefix_head pre target (mins t c)
    · funext i; exact axMap_of_prefix_head pre target (is i)
    · exact axMap_of_prefix_head pre target maj
  | .quot η₀ l α ρ => by
    change Expr.quot ((unstepFamAxHead _ (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).1.map pre) l _ _ =
      Expr.quot (η₀.map pre) l _ _
    rw [unstepFamAxHead_base, axMap_of_prefix_head pre target α, axMap_of_prefix_head pre target ρ]
  | .quotMk η₀ l α ρ a => by
    change Expr.quotMk ((unstepFamAxHead _ (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).1.map pre) l _ _ _ =
      Expr.quotMk (η₀.map pre) l _ _ _
    rw [unstepFamAxHead_base, axMap_of_prefix_head pre target α, axMap_of_prefix_head pre target ρ,
      axMap_of_prefix_head pre target a]
  | .quotLift η₀ l₁ l₂ α ρ β f h a => by
    change Expr.quotLift ((unstepFamAxHead _ (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).1.map pre) l₁ l₂ _ _ _ _ _ _ =
      Expr.quotLift (η₀.map pre) l₁ l₂ _ _ _ _ _ _
    rw [unstepFamAxHead_base, axMap_of_prefix_head pre target α, axMap_of_prefix_head pre target ρ,
      axMap_of_prefix_head pre target β, axMap_of_prefix_head pre target f,
      axMap_of_prefix_head pre target h, axMap_of_prefix_head pre target a]
  | .quotInd η₀ l α ρ β f a => by
    change Expr.quotInd ((unstepFamAxHead _ (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).1.map pre) l _ _ _ _ _ =
      Expr.quotInd (η₀.map pre) l _ _ _ _ _
    rw [unstepFamAxHead_base, axMap_of_prefix_head pre target α, axMap_of_prefix_head pre target ρ,
      axMap_of_prefix_head pre target β, axMap_of_prefix_head pre target f,
      axMap_of_prefix_head pre target a]
  | .app f a => by
    change Expr.app _ _ = Expr.app _ _
    rw [axMap_of_prefix_head pre target f, axMap_of_prefix_head pre target a]
  | .lam t b => by
    change Expr.lam _ _ = Expr.lam _ _
    rw [axMap_of_prefix_head pre target t, axMap_of_prefix_head pre target b]
  | .forallE t b => by
    change Expr.forallE _ _ = Expr.forallE _ _
    rw [axMap_of_prefix_head pre target t, axMap_of_prefix_head pre target b]
  | .letE t v b => by
    change Expr.letE _ _ _ = Expr.letE _ _ _
    rw [axMap_of_prefix_head pre target t, axMap_of_prefix_head pre target v,
      axMap_of_prefix_head pre target b]

theorem axMap_of_prefix {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ n : Nat} (e : Expr ζ₀ ℓ n) :
    axMap pre target (e.map (famAxPrefix ζ₀ ℓ₀ k)) = e.map pre := by
  simpa only [Expr.map_eq_mapHead] using axMap_of_prefix_head pre target e

theorem axMap_id {ζ₀ : Sigs} {ℓ₀ k : Nat} {ℓ : Nat} :
    ∀ {n : Nat} (e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n),
      axMap (famAxPrefix ζ₀ ℓ₀ k) (fun j {_} ls => .const (famAxHeadOf ζ₀ ℓ₀ k j) ls) e = e
  | _, .var _ => rfl
  | _, .sort _ => rfl
  | _, .const η ls => by
    rw [axMap_const]
    cases classifyFamAxHead ζ₀ ℓ₀ k η with
    | base _ => rfl
    | fam j =>
      change (Expr.const (famAxHeadOf ζ₀ ℓ₀ k j) ls).wkClosed = .const (famAxHeadOf ζ₀ ℓ₀ k j) ls
      rw [Expr.wkClosed_eq_rename]; rfl
  | _, .ind η s ls ps is => by
    rw [axMap_ind]
    have hη := (unstepFamAxHead (by intro h; cases h) η).2.symm
    conv_rhs => rw [← hη]
    congr 1
    · funext p; exact axMap_id (ps p)
    · funext i; exact axMap_id (is i)
  | _, .ctor η s c ls ps fds recFds => by
    rw [axMap_ctor]
    have hη := (unstepFamAxHead (by intro h; cases h) η).2.symm
    conv_rhs => rw [← hη]
    congr 1
    · funext p; exact axMap_id (ps p)
    · funext f; exact axMap_id (fds f)
    · funext r; exact axMap_id (recFds r)
  | _, .recr η s ls l ps ms mins is maj => by
    rw [axMap_recr]
    have hη := (unstepFamAxHead (by intro h; cases h) η).2.symm
    conv_rhs => rw [← hη]
    congr 1
    · funext p; exact axMap_id (ps p)
    · funext t; exact axMap_id (ms t)
    · funext t c; exact axMap_id (mins t c)
    · funext i; exact axMap_id (is i)
    · exact axMap_id maj
  | _, .quot η l α ρ => by
    rw [axMap_quot]
    have hη := (unstepFamAxHead (by intro h; cases h) η).2.symm
    rw [hη, axMap_id α, axMap_id ρ]
  | _, .quotMk η l α ρ a => by
    rw [axMap_quotMk]
    have hη := (unstepFamAxHead (by intro h; cases h) η).2.symm
    rw [hη, axMap_id α, axMap_id ρ, axMap_id a]
  | _, .quotLift η l₁ l₂ α ρ β f h a => by
    rw [axMap_quotLift]
    have hη := (unstepFamAxHead (by intro h; cases h) η).2.symm
    rw [hη, axMap_id α, axMap_id ρ, axMap_id β, axMap_id f, axMap_id h, axMap_id a]
  | _, .quotInd η l α ρ β f a => by
    rw [axMap_quotInd]
    have hη := (unstepFamAxHead (by intro h; cases h) η).2.symm
    rw [hη, axMap_id α, axMap_id ρ, axMap_id β, axMap_id f, axMap_id a]
  | _, .app f a => by rw [axMap_app, axMap_id f, axMap_id a]
  | _, .lam t b => by rw [axMap_lamE, axMap_id t, axMap_id b]
  | _, .forallE t b => by rw [axMap_forallE, axMap_id t, axMap_id b]
  | _, .letE t v b => by rw [axMap_letE, axMap_id t, axMap_id v, axMap_id b]

@[simp] theorem axMapCtx_nil {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ a : Nat} :
    axMapCtx pre target (Tele.nil : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a a) = .nil := rfl

@[simp] theorem axMapCtx_snoc {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0) {ℓ a b : Nat}
    (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b) (t : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ b) :
    axMapCtx pre target (Δ.snoc t) = (axMapCtx pre target Δ).snoc (axMap pre target t) := rfl

theorem axMapCtx_of_prefix {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ a b : Nat} (Δ : Ctx ζ₀ ℓ a b) :
    axMapCtx pre target (Ctx.map (famAxPrefix ζ₀ ℓ₀ k) Δ) = Ctx.map pre Δ := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih =>
    change (axMapCtx pre target (Ctx.map (famAxPrefix ζ₀ ℓ₀ k) Δ)).snoc
      (axMap pre target (t.map (famAxPrefix ζ₀ ℓ₀ k))) = (Ctx.map pre Δ).snoc (t.map pre)
    rw [ih, axMap_of_prefix]

theorem axMapCtx_append {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ a b c : Nat} (Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b)
    (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ b c) :
    axMapCtx pre target (Γ ++ Δ) = axMapCtx pre target Γ ++ axMapCtx pre target Δ := by
  induction Δ with
  | nil => simp [Tele.append_nil, axMapCtx]
  | snoc Δ t ih => simp only [Tele.append_snoc, axMapCtx_snoc, ih]

theorem axMapCtx_get {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ n : Nat} (Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n) (v : Var n) :
    (axMapCtx pre target Γ).get v = axMap pre target (Γ.get v) := by
  induction Γ with
  | nil => exact v.elim0
  | snoc Γ t ih =>
    cases v using Fin.lastCases with
    | last =>
      simp only [axMapCtx_snoc, Ctx.get_last, Expr.wk, Expr.wkFrom]
      exact axMap_rename pre target (Ren.wkFrom _) t
    | cast w =>
      have hne : w.val ≠ _ := Nat.ne_of_lt w.isLt
      simp only [axMapCtx_snoc, Ctx.get, Fin.val_castSucc, hne, ↓reduceDIte, Expr.wk, Expr.wkFrom]
      have hcast : w.castSucc.castLT (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.castSucc.isLt) hne) = w :=
        Fin.ext rfl
      rw [hcast, ih w, axMap_rename]

theorem axMapCtx_id {ζ₀ : Sigs} {ℓ₀ k : Nat} {ℓ a b : Nat}
    (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b) :
    axMapCtx (famAxPrefix ζ₀ ℓ₀ k) (fun j {_} ls => .const (famAxHeadOf ζ₀ ℓ₀ k j) ls) Δ = Δ := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih => simp only [axMapCtx_snoc, ih, axMap_id]

theorem axMap_pi {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ a b : Nat} (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b) (body : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ b) :
    axMap pre target (Δ.pi body) = (axMapCtx pre target Δ).pi (axMap pre target body) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih => exact ih (.forallE t body)

theorem axMap_lam {ζ₀ ζ₁ : Sigs} {ℓ₀ k : Nat} (pre : ζ₀ ⟶ ζ₁)
    (target : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ a b : Nat} (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b) (body : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ b) :
    axMap pre target (Δ.lam body) = (axMapCtx pre target Δ).lam (axMap pre target body) := by
  induction Δ with
  | nil => rfl
  | snoc Δ t ih => exact ih (.lam t body)

theorem axMap_comp_famAxPrefix {ζ₀ ζ₁ : Sigs} {ℓ₀ p k : Nat}
    (pre : ζ₀ ⟶ ζ₁)
    (target₁ : Fin k → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr (famAxSigs ζ₀ ℓ₀ p) ℓ 0)
    (target₂ : Fin p → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0)
    {ℓ : Nat} :
    ∀ {n : Nat} (e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n),
      axMap pre target₂ (axMap (famAxPrefix ζ₀ ℓ₀ p) target₁ e) =
        axMap pre (fun j {_} ls => axMap pre target₂ (target₁ j ls)) e
  | _, .var _ => rfl
  | _, .sort _ => rfl
  | _, .const η ls => by
    rw [axMap_const, axMap_const]
    cases classifyFamAxHead ζ₀ ℓ₀ k η with
    | base η₀ =>
      change axMap pre target₂ (.const (η₀.map (famAxPrefix ζ₀ ℓ₀ p)) ls) = .const (η₀.map pre) ls
      rw [axMap_const, classifyFamAxHead_base]
    | fam j =>
      change axMap pre target₂ (target₁ j ls).wkClosed = (axMap pre target₂ (target₁ j ls)).wkClosed
      rw [Expr.wkClosed_eq_rename, ← axMap_rename, Expr.wkClosed_eq_rename]
  | _, .ind η s ls ps is => by
    rw [axMap_ind, axMap_ind, axMap_ind, unstepFamAxHead_base]
    congr 1
    · funext q; exact axMap_comp_famAxPrefix pre target₁ target₂ (ps q)
    · funext i; exact axMap_comp_famAxPrefix pre target₁ target₂ (is i)
  | _, .ctor η s c ls ps fds recFds => by
    rw [axMap_ctor, axMap_ctor, axMap_ctor, unstepFamAxHead_base]
    congr 1
    · funext q; exact axMap_comp_famAxPrefix pre target₁ target₂ (ps q)
    · funext f; exact axMap_comp_famAxPrefix pre target₁ target₂ (fds f)
    · funext r; exact axMap_comp_famAxPrefix pre target₁ target₂ (recFds r)
  | _, .recr η s ls l ps ms mins is maj => by
    rw [axMap_recr, axMap_recr, axMap_recr, unstepFamAxHead_base]
    congr 1
    · funext q; exact axMap_comp_famAxPrefix pre target₁ target₂ (ps q)
    · funext t; exact axMap_comp_famAxPrefix pre target₁ target₂ (ms t)
    · funext t c; exact axMap_comp_famAxPrefix pre target₁ target₂ (mins t c)
    · funext i; exact axMap_comp_famAxPrefix pre target₁ target₂ (is i)
    · exact axMap_comp_famAxPrefix pre target₁ target₂ maj
  | _, .quot η l α ρ => by
    rw [axMap_quot, axMap_quot, axMap_quot, unstepFamAxHead_base,
      axMap_comp_famAxPrefix pre target₁ target₂ α,
      axMap_comp_famAxPrefix pre target₁ target₂ ρ]
  | _, .quotMk η l α ρ a => by
    rw [axMap_quotMk, axMap_quotMk, axMap_quotMk, unstepFamAxHead_base,
      axMap_comp_famAxPrefix pre target₁ target₂ α,
      axMap_comp_famAxPrefix pre target₁ target₂ ρ,
      axMap_comp_famAxPrefix pre target₁ target₂ a]
  | _, .quotLift η l₁ l₂ α ρ β f h a => by
    rw [axMap_quotLift, axMap_quotLift, axMap_quotLift, unstepFamAxHead_base,
      axMap_comp_famAxPrefix pre target₁ target₂ α,
      axMap_comp_famAxPrefix pre target₁ target₂ ρ,
      axMap_comp_famAxPrefix pre target₁ target₂ β,
      axMap_comp_famAxPrefix pre target₁ target₂ f,
      axMap_comp_famAxPrefix pre target₁ target₂ h,
      axMap_comp_famAxPrefix pre target₁ target₂ a]
  | _, .quotInd η l α ρ β f a => by
    rw [axMap_quotInd, axMap_quotInd, axMap_quotInd, unstepFamAxHead_base,
      axMap_comp_famAxPrefix pre target₁ target₂ α,
      axMap_comp_famAxPrefix pre target₁ target₂ ρ,
      axMap_comp_famAxPrefix pre target₁ target₂ β,
      axMap_comp_famAxPrefix pre target₁ target₂ f,
      axMap_comp_famAxPrefix pre target₁ target₂ a]
  | _, .app f a => by
    rw [axMap_app, axMap_app, axMap_app, axMap_comp_famAxPrefix pre target₁ target₂ f,
      axMap_comp_famAxPrefix pre target₁ target₂ a]
  | _, .lam t b => by
    rw [axMap_lamE, axMap_lamE, axMap_lamE, axMap_comp_famAxPrefix pre target₁ target₂ t,
      axMap_comp_famAxPrefix pre target₁ target₂ b]
  | _, .forallE t b => by
    rw [axMap_forallE, axMap_forallE, axMap_forallE, axMap_comp_famAxPrefix pre target₁ target₂ t,
      axMap_comp_famAxPrefix pre target₁ target₂ b]
  | _, .letE t v b => by
    rw [axMap_letE, axMap_letE, axMap_letE, axMap_comp_famAxPrefix pre target₁ target₂ t,
      axMap_comp_famAxPrefix pre target₁ target₂ v,
      axMap_comp_famAxPrefix pre target₁ target₂ b]

/-! ### 4. `AxInst` and `axInst_sound` -/

/-- Instantiation of the `k` family axioms of `axEnv E₀ A` by closed typed terms in `(E₁, K₁)`
over an environment prefix `pre : E₀.as ⟶ E₁.as`. -/
structure AxInst {ζ₀ : Sigs} (E₀ : Env ζ₀) {ℓ₀ k : Nat} (A : Fin k → Expr ζ₀ ℓ₀ 0)
    {ζ₁ : Sigs} (E₁ : Env ζ₁) (pre : E₀.as ⟶ E₁.as) (K₁ : HeadRuleSet ζ₁) where
  term : (j : Fin k) → {ℓ : Nat} → (Fin ℓ₀ → Level ℓ) → Expr ζ₁ ℓ 0
  term_instL : ∀ j {ℓ₁ ℓ₂} (ls : Fin ℓ₀ → Level ℓ₁) (ls' : Param ℓ₁ → Level ℓ₂),
    (term j ls){ls'} = term j (fun i => (ls i){ls'})
  term_typed : ∀ j {ℓ} (ls : Fin ℓ₀ → Level ℓ),
    E₁[.nil] ⊢[K₁] term j ls : ((A j).map pre.sigs){ls}
  base : HeadRuleSet.MapsTo pre.sigs .all K₁

section Sound

variable {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat} {A : Fin k → Expr ζ₀ ℓ₀ 0}
  {E₁ : Env ζ₁} {pre : E₀.as ⟶ E₁.as} {K₁ : HeadRuleSet ζ₁}

private theorem axInst_paramType (T : AxInst E₀ A E₁ pre K₁) {ι' : IndSig}
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) (p : Fin ι'.nparams) :
    axMap pre.sigs T.term (((axEnv E₀ A).get
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.paramType ls ps p) =
      (E₁.get (η₀.map pre.sigs)).block.paramType ls
        (fun q => axMap pre.sigs T.term (ps q)) p := by
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hblk : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : (E₁.get (η₀.map pre.sigs)).block = (E₀.get η₀).block.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  rw [hblk, hblk1]
  unfold Inductive.paramType
  simp only [Inductive.map, ctx_entry_map, ← axMap_subst, ← axMap_instL pre.sigs T.term T.term_instL,
    axMap_of_prefix]

private theorem axInst_allMotiveType (T : AxInst E₀ A E₁ pre K₁) {ι' : IndSig}
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (l : Level ℓ) (t : ι'.SortIdx) :
    axMap pre.sigs T.term ((axEnv E₀ A).allMotiveType
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps l t) =
      E₁.allMotiveType (η₀.map pre.sigs) ls
        (fun q => axMap pre.sigs T.term (ps q)) l t := by
  let hpreF := axEnvPrefix E₀ A k (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ℓ₀ k := axEnvPrefix_sigs E₀ A k (Nat.le_refl _)
  have h1 : (E₀.allMotiveType η₀ ls (fun p => .var p) l t).map (famAxPrefix ζ₀ ℓ₀ k) =
      (axEnv E₀ A).allMotiveType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls (fun p => .var p) l t := by
    have hm := Env.allMotiveType_map hpreF η₀ ls (fun p => .var p) l t
    rwa [hpreFsigs] at hm
  have h2 : (E₀.allMotiveType η₀ ls (fun p => .var p) l t).map pre.sigs =
      E₁.allMotiveType (η₀.map pre.sigs) ls (fun p => .var p) l t :=
    Env.allMotiveType_map pre η₀ ls (fun p => .var p) l t
  have hsubL : (axEnv E₀ A).allMotiveType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps l t =
      ((axEnv E₀ A).allMotiveType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls (fun p => .var p) l t).subst ps := by
    rw [Env.allMotiveType_subst]; rfl
  have hsubR : E₁.allMotiveType (η₀.map pre.sigs) ls
        (fun q => axMap pre.sigs T.term (ps q)) l t =
      (E₁.allMotiveType (η₀.map pre.sigs) ls (fun p => .var p) l t).subst
        (fun q => axMap pre.sigs T.term (ps q)) := by
    rw [Env.allMotiveType_subst]; rfl
  rw [hsubL, ← h1, ← axMap_subst, axMap_of_prefix, h2, hsubR]

private theorem axInst_allCaseFnType (T : AxInst E₀ A E₁ pre K₁) {ι' : IndSig}
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (ms : ι'.SortIdx → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (t : ι'.SortIdx) (c : Fin (ι'.allNctors t)) :
    axMap pre.sigs T.term ((axEnv E₀ A).allCaseFnType
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps ms t c) =
      E₁.allCaseFnType (η₀.map pre.sigs) ls
        (fun q => axMap pre.sigs T.term (ps q)) (fun u => axMap pre.sigs T.term (ms u)) t c := by
  let hpreF := axEnvPrefix E₀ A k (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ℓ₀ k := axEnvPrefix_sigs E₀ A k (Nat.le_refl _)
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ ι'.motivesEnd :=
    fun p => .var ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩
  let msV {ζ : Sigs} : ι'.SortIdx → Expr ζ ℓ ι'.motivesEnd := fun u =>
    match u with
    | .inl s' => .var ⟨ι'.nparams + s'.val, by dsimp [IndSig.motivesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.nparams + ι'.nsorts + a'.val, by dsimp [IndSig.motivesEnd]; omega⟩
  let sub1 : Subst (famAxSigs ζ₀ ℓ₀ k) ℓ ι'.motivesEnd n := fun v =>
    if h1 : v.val < ι'.nparams then ps ⟨v.val, h1⟩
    else if h2 : v.val < ι'.nparams + ι'.nsorts then ms (.inl ⟨v.val - ι'.nparams, by omega⟩)
    else ms (.inr ⟨v.val - ι'.nparams - ι'.nsorts, by have hv := v.isLt; dsimp [IndSig.motivesEnd] at hv; omega⟩)
  have hpsSub : (fun p => (psV p).subst sub1) = ps := by
    funext p; simp [psV, sub1, p.isLt]
  have hmsSub : (fun u => (msV u).subst sub1) = ms := by
    funext u; cases u with
    | inl s' => simp [msV, sub1, show ¬ (ι'.nparams + s'.val < ι'.nparams) by omega,
        show ι'.nparams + s'.val < ι'.nparams + ι'.nsorts by omega]
    | inr a' => simp [msV, sub1, show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams) by omega,
        show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams + ι'.nsorts) by omega,
        show ι'.nparams + ι'.nsorts + a'.val - ι'.nparams - ι'.nsorts = a'.val by omega]
  have h1 : (E₀.allCaseFnType η₀ ls psV msV t c).map (famAxPrefix ζ₀ ℓ₀ k) =
      (axEnv E₀ A).allCaseFnType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls psV msV t c := by
    have hm := Env.allCaseFnType_map hpreF η₀ ls psV msV t c
    rw [hpreFsigs] at hm
    have hps : (fun p => (psV p).map (famAxPrefix ζ₀ ℓ₀ k)) = psV := funext fun _ => rfl
    have hms : (fun u => (msV u).map (famAxPrefix ζ₀ ℓ₀ k)) = msV := by funext u; cases u <;> rfl
    simpa only [hps, hms] using hm
  have h2 : (E₀.allCaseFnType η₀ ls psV msV t c).map pre.sigs =
      E₁.allCaseFnType (η₀.map pre.sigs) ls psV msV t c := by
    have hm := Env.allCaseFnType_map pre η₀ ls psV msV t c
    have hps : (fun p => (psV (ζ := ζ₀) p).map pre.sigs) = psV := funext fun _ => rfl
    have hms : (fun u => (msV (ζ := ζ₀) u).map pre.sigs) = msV := by funext u; cases u <;> rfl
    rw [hps, hms] at hm; exact hm
  have hsubL : (axEnv E₀ A).allCaseFnType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps ms t c =
      ((axEnv E₀ A).allCaseFnType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls psV msV t c).subst sub1 := by
    rw [Env.allCaseFnType_subst, hpsSub, hmsSub]
  have hsubR : E₁.allCaseFnType (η₀.map pre.sigs) ls
        (fun q => axMap pre.sigs T.term (ps q)) (fun u => axMap pre.sigs T.term (ms u)) t c =
      (E₁.allCaseFnType (η₀.map pre.sigs) ls psV msV t c).subst
        (fun v => axMap pre.sigs T.term (sub1 v)) := by
    rw [Env.allCaseFnType_subst]
    congr 1
    · funext p; simp [psV, sub1, p.isLt]
    · funext u; cases u with
      | inl s' => simp [msV, sub1, show ¬ (ι'.nparams + s'.val < ι'.nparams) by omega,
          show ι'.nparams + s'.val < ι'.nparams + ι'.nsorts by omega]
      | inr a' => simp [msV, sub1, show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams) by omega,
          show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams + ι'.nsorts) by omega,
          show ι'.nparams + ι'.nsorts + a'.val - ι'.nparams - ι'.nsorts = a'.val by omega]
  rw [hsubL, ← h1, ← axMap_subst, axMap_of_prefix, h2, hsubR]

private theorem axInst_allIndexType (T : AxInst E₀ A E₁ pre K₁) {ι' : IndSig}
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (s : ι'.SortIdx)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (is : Fin (ι'.allNindices s) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (i : Fin (ι'.allNindices s)) :
    axMap pre.sigs T.term ((axEnv E₀ A).allIndexType
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls s ps is i) =
      E₁.allIndexType (η₀.map pre.sigs) ls s
        (fun q => axMap pre.sigs T.term (ps q)) (fun j => axMap pre.sigs T.term (is j)) i := by
  let hpreF := axEnvPrefix E₀ A k (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ℓ₀ k := axEnvPrefix_sigs E₀ A k (Nat.le_refl _)
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ (ι'.nparams + ι'.allNindices s) :=
    fun p => .var ⟨p.val, by omega⟩
  let isV {ζ : Sigs} : Fin (ι'.allNindices s) → Expr ζ ℓ (ι'.nparams + ι'.allNindices s) :=
    fun j => .var ⟨ι'.nparams + j.val, by omega⟩
  have h1 : (E₀.allIndexType η₀ ls s psV isV i).map (famAxPrefix ζ₀ ℓ₀ k) =
      (axEnv E₀ A).allIndexType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls s psV isV i := by
    have hm := Env.allIndexType_map hpreF η₀ ls s psV isV i
    rwa [hpreFsigs] at hm
  have h2 : (E₀.allIndexType η₀ ls s psV isV i).map pre.sigs =
      E₁.allIndexType (η₀.map pre.sigs) ls s psV isV i :=
    Env.allIndexType_map pre η₀ ls s psV isV i
  have hsubL : (axEnv E₀ A).allIndexType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls s ps is i =
      ((axEnv E₀ A).allIndexType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls s psV isV i).subst (Fin.append ps is) := by
    rw [Env.allIndexType_subst]
    congr 1
    · funext p; exact (Fin.append_left ps is p).symm
    · funext j; exact (Fin.append_right ps is j).symm
  have hsubR : E₁.allIndexType (η₀.map pre.sigs) ls s
        (fun q => axMap pre.sigs T.term (ps q)) (fun j => axMap pre.sigs T.term (is j)) i =
      (E₁.allIndexType (η₀.map pre.sigs) ls s psV isV i).subst
        (fun v => axMap pre.sigs T.term (Fin.append ps is v)) := by
    rw [Env.allIndexType_subst]
    congr 1
    · funext p; exact (congrArg (axMap pre.sigs T.term) (Fin.append_left ps is p)).symm
    · funext j; exact (congrArg (axMap pre.sigs T.term) (Fin.append_right ps is j)).symm
  rw [hsubL, ← h1, ← axMap_subst, axMap_of_prefix, h2, hsubR]

private theorem axInst_recField_instantiatedType (T : AxInst E₀ A E₁ pre K₁) {ι' : IndSig}
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s))
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (f : Fin (ι'.ctors s c).nrecFields) :
    axMap pre.sigs T.term
      (((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).recursive f).instantiatedType
        ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps (Fin.append ps fds)) =
      ((((E₁.get (η₀.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
        (E₁.get (η₀.map pre.sigs)).block (η₀.map pre.sigs) ls
        (fun q => axMap pre.sigs T.term (ps q))
        (Fin.append (fun q => axMap pre.sigs T.term (ps q)) (fun g => axMap pre.sigs T.term (fds g)))) := by
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hblk : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : (E₁.get (η₀.map pre.sigs)).block = (E₀.get η₀).block.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  have h1 : ((((E₀.get η₀).block.ctors s c).recursive f).instantiatedType
      (E₀.get η₀).block η₀ ls (fun p => .var ⟨p.val, by omega⟩)
      (fun v => .var v)).map (famAxPrefix ζ₀ ℓ₀ k) =
    (((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).recursive f).instantiatedType
      ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block
      (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)) := by
    rw [hblk]
    exact RecField.instantiatedType_map (((E₀.get η₀).block.ctors s c).recursive f) (E₀.get η₀).block
      (famAxPrefix ζ₀ ℓ₀ k) η₀ ls (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
  have h2 : ((((E₀.get η₀).block.ctors s c).recursive f).instantiatedType
      (E₀.get η₀).block η₀ ls (fun p => .var ⟨p.val, by omega⟩)
      (fun v => .var v)).map pre.sigs =
    ((((E₁.get (η₀.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
      (E₁.get (η₀.map pre.sigs)).block (η₀.map pre.sigs) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)) := by
    rw [hblk1]
    exact RecField.instantiatedType_map (((E₀.get η₀).block.ctors s c).recursive f) (E₀.get η₀).block
      pre.sigs η₀ ls (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
  have hsub1 : ((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).recursive f).instantiatedType
      ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block
      (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps (Fin.append ps fds) =
    (((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).recursive f).instantiatedType
      ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block
      (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append ps fds) := by
    rw [RecField.instantiatedType_subst]
    congr 1; funext p; exact (Fin.append_left ps fds p).symm
  have hsub2 : ((((E₁.get (η₀.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
      (E₁.get (η₀.map pre.sigs)).block (η₀.map pre.sigs) ls
      (fun q => axMap pre.sigs T.term (ps q))
      (Fin.append (fun q => axMap pre.sigs T.term (ps q)) (fun g => axMap pre.sigs T.term (fds g)))) =
    ((((E₁.get (η₀.map pre.sigs)).block.ctors s c).recursive f).instantiatedType
      (E₁.get (η₀.map pre.sigs)).block (η₀.map pre.sigs) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst
      (Fin.append (fun q => axMap pre.sigs T.term (ps q)) (fun g => axMap pre.sigs T.term (fds g))) := by
    rw [RecField.instantiatedType_subst]
    congr 1; funext p
    exact (Fin.append_left (fun q => axMap pre.sigs T.term (ps q)) (fun g => axMap pre.sigs T.term (fds g)) p).symm
  rw [hsub1, ← h1, ← axMap_subst, axMap_of_prefix, h2, hsub2]
  congr 1; funext v; cases v using Fin.addCases <;> simp

private theorem axInst_quotRelType (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} (α : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre.sigs T.term (Quot.relType α) = Quot.relType (axMap pre.sigs T.term α) := by
  unfold Quot.relType
  rw [axMap_forallE, axMap_forallE, axMap_sort, axMap_wk]

private theorem axInst_quotCompatType (T : AxInst E₀ A E₁ pre K₁)
    (η₀ : Head ζ₀ .quot) {ℓ n : Nat} (l₂ : Level ℓ)
    (α r β f : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) :
    axMap pre.sigs T.term (Quot.compatType ((axEnv E₀ A).get
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).eqHead l₂ α r β f) =
      Quot.compatType (E₁.get (η₀.map pre.sigs)).eqHead l₂
        (axMap pre.sigs T.term α) (axMap pre.sigs T.term r)
        (axMap pre.sigs T.term β) (axMap pre.sigs T.term f) := by
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have heqH : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).eqHead =
      (E₀.get η₀).eqHead.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have heqH1 : (E₁.get (η₀.map pre.sigs)).eqHead = (E₀.get η₀).eqHead.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  rw [heqH, heqH1]
  unfold Quot.compatType Quot.eqApp
  simp only [Expr.appList, List.foldl, axMap_forallE, axMap_app, axMap_ind, axMap_var,
    unstepFamAxHead_base, axMap_wk]
  congr 1; congr 1; congr 1; congr 1
  · funext p
    cases p using Fin.cases with
    | zero => simp only [Matrix.cons_val_zero, axMap_wk]
    | succ q =>
      cases q using Fin.cases with
      | zero => simp only [Matrix.cons_val_succ, Matrix.cons_val_zero, axMap_app, axMap_var, axMap_wk]
      | succ u => exact u.elim0
  · funext i
    cases i using Fin.cases with
    | zero => simp only [Matrix.cons_val_zero, axMap_app, axMap_var, axMap_wk]
    | succ u => exact u.elim0

private theorem axInst_sound_constDF (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n nl : Nat} {ck : ConstKind} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.const ck nl)) (ls : Fin nl → Level ℓ) (l : Level ℓ)
    (iht : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (((axEnv E₀ A).get η).constType{ls}.wkClosed (n := n)) : .sort l) :
    E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (.const η ls) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).constType{ls}.wkClosed (n := n)) := by
  rw [axMap_const]
  cases hc : classifyFamAxHead ζ₀ ℓ₀ k η with
  | base η₀ =>
    have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
    have hct : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).constType =
        (E₀.get η₀).constType.map (famAxPrefix ζ₀ ℓ₀ k) := by
      rw [hget]; cases E₀.get η₀ <;> rfl
    have hct1 : (E₁.get (η₀.map pre.sigs)).constType = (E₀.get η₀).constType.map pre.sigs := by
      rw [Env.get_map pre η₀]; cases E₀.get η₀ <;> rfl
    have htyEq : axMap pre.sigs T.term (((axEnv E₀ A).get
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).constType{ls}.wkClosed (n := n)) =
        (E₁.get (η₀.map pre.sigs)).constType{ls}.wkClosed (n := n) := by
      rw [hct, hct1, Expr.wkClosed_eq_rename, ← axMap_rename,
        ← axMap_instL pre.sigs T.term T.term_instL, axMap_of_prefix, Expr.wkClosed_eq_rename]
    rw [htyEq] at iht ⊢
    exact DefeqR.constDF iht (T.base η₀ _ trivial)
  | fam s =>
    have hct := axEnvAux_get_fam E₀ A k (Nat.le_refl _) s
    have htyEq : axMap pre.sigs T.term (((axEnv E₀ A).get
        (famAxHeadOf ζ₀ ℓ₀ k s)).constType{ls}.wkClosed (n := n)) =
        ((A s).map pre.sigs){ls}.wkClosed (n := n) := by
      rw [hct, Expr.wkClosed_eq_rename, ← axMap_rename,
        ← axMap_instL pre.sigs T.term T.term_instL, axMap_of_prefix, Expr.wkClosed_eq_rename]
    rw [htyEq]
    exact (T.term_typed s ls).wkClosed (Γ := axMapCtx pre.sigs T.term Γ)

private theorem axInst_sound_indDF (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n} {ι' : IndSig}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι')) (s : Fin ι'.nsorts)
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps₁ ps₂ : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (is₁ is₂ : Fin (ι'.nindices s) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (ihps : ∀ p, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (ps₁ p) ≡ axMap pre.sigs T.term (ps₂ p) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.paramType ls ps₁ p))
    (ihis : ∀ i, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (is₁ i) ≡ axMap pre.sigs T.term (is₂ i) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.indexType ls s ps₁ is₁ i)) :
    E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (.ind η s ls ps₁ is₁) ≡ axMap pre.sigs T.term (.ind η s ls ps₂ is₂) :
      axMap pre.sigs T.term (.sort (((axEnv E₀ A).get η).block.level{ls})) := by
  obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hblk : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : (E₁.get (η₀.map pre.sigs)).block = (E₀.get η₀).block.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  have hpt := axInst_paramType T η₀ ls ps₁
  have hit : ∀ i, axMap pre.sigs T.term (((axEnv E₀ A).get
      (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.indexType ls s ps₁ is₁ i) =
      (E₁.get (η₀.map pre.sigs)).block.indexType ls s
        (fun q => axMap pre.sigs T.term (ps₁ q)) (fun j => axMap pre.sigs T.term (is₁ j)) i := fun i => by
    rw [hblk, hblk1]
    unfold Inductive.indexType
    simp only [Inductive.map, Ctx.proj_eq_entry, ctx_entry_map, ← axMap_subst,
      ← axMap_instL pre.sigs T.term T.term_instL, axMap_of_prefix]
    congr 1; funext v
    cases v using Fin.addCases with
    | left q => simp only [Fin.append_left]
    | right j => simp only [Fin.append_right]
  rw [axMap_ind, axMap_ind, axMap_sort, unstepFamAxHead_base]
  have hlv : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.level =
      (E₁.get (η₀.map pre.sigs)).block.level := by rw [hblk, hblk1]; rfl
  rw [hlv]
  exact DefeqR.indDF (fun p => hpt p ▸ ihps p) (fun i => hit i ▸ ihis i) (T.base η₀ _ trivial)

private theorem axInst_sound_ctorDF (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n} {ι' : IndSig}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι')) (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s))
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps₁ ps₂ : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (fds₁ fds₂ : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (recFds₁ recFds₂ : Fin (ι'.ctors s c).nrecFields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (fLv : Fin (ι'.ctors s c).nfields → Level ℓ) (rLv : Fin (ι'.ctors s c).nrecFields → Level ℓ)
    (ihps : ∀ p, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (ps₁ p) ≡ axMap pre.sigs T.term (ps₂ p) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.paramType ls ps₁ p))
    (ihf : ∀ f, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (fds₁ f) ≡ axMap pre.sigs T.term (fds₂ f) :
      axMap pre.sigs T.term (((((axEnv E₀ A).get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))))
    (ihr : ∀ f, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (recFds₁ f) ≡ axMap pre.sigs T.term (recFds₂ f) :
      axMap pre.sigs T.term (((((axEnv E₀ A).get η).block.ctors s c).recursive f).instantiatedType
        ((axEnv E₀ A).get η).block η ls ps₁ (Fin.append ps₁ fds₁)))
    (ihft : ∀ f, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term ((((axEnv E₀ A).get η).block.ctors s c).ordinaryFieldExpr ls ps₁ fds₁ f) ≡
      axMap pre.sigs T.term ((((axEnv E₀ A).get η).block.ctors s c).ordinaryFieldExpr ls ps₂ fds₂ f) :
      axMap pre.sigs T.term (.sort (fLv f)))
    (ihrt : ∀ f, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term ((((axEnv E₀ A).get η).block.ctors s c).recursiveFieldExpr
        ((axEnv E₀ A).get η).block η ls ps₁ fds₁ f) ≡
      axMap pre.sigs T.term ((((axEnv E₀ A).get η).block.ctors s c).recursiveFieldExpr
        ((axEnv E₀ A).get η).block η ls ps₂ fds₂ f) :
      axMap pre.sigs T.term (.sort (rLv f)))
    (iht : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (.ind η s ls ps₁ ((((axEnv E₀ A).get η).block.ctors s c).targetIndex ls ps₁ fds₁)) ≡
      axMap pre.sigs T.term (.ind η s ls ps₂ ((((axEnv E₀ A).get η).block.ctors s c).targetIndex ls ps₂ fds₂)) :
      axMap pre.sigs T.term (.sort (((axEnv E₀ A).get η).block.level{ls}))) :
    E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (.ctor η s c ls ps₁ fds₁ recFds₁) ≡
      axMap pre.sigs T.term (.ctor η s c ls ps₂ fds₂ recFds₂) :
      axMap pre.sigs T.term (.ind η s ls ps₁ ((((axEnv E₀ A).get η).block.ctors s c).targetIndex ls ps₁ fds₁)) := by
  obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hblk : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : (E₁.get (η₀.map pre.sigs)).block = (E₀.get η₀).block.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  have hpt := axInst_paramType T η₀ ls ps₁
  have hord : ∀ f, axMap pre.sigs T.term
      (((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) =
      ((((E₁.get (η₀.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append (fun q => axMap pre.sigs T.term (ps₁ q)) fun previous : Fin f.val =>
          axMap pre.sigs T.term (fds₁ (previous.castLE f.isLt.le)))) := fun f => by
    rw [hblk, hblk1]
    simp only [Inductive.map, Ctor.map, Field.map, ← axMap_subst,
      ← axMap_instL pre.sigs T.term T.term_instL, axMap_of_prefix]
    congr 1; funext v; cases v using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  have hrecT := axInst_recField_instantiatedType T η₀ s c ls ps₁ fds₁
  have hofe : ∀ (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
      (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) f,
      axMap pre.sigs T.term
      ((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).ordinaryFieldExpr ls ps fds f) =
      (((E₁.get (η₀.map pre.sigs)).block.ctors s c).ordinaryFieldExpr ls
        (fun q => axMap pre.sigs T.term (ps q)) (fun g => axMap pre.sigs T.term (fds g)) f) := fun ps fds f => by
    rw [hblk, hblk1]
    simp only [Ctor.ordinaryFieldExpr, Inductive.map, Ctor.map, Field.map,
      ← axMap_subst, ← axMap_instL pre.sigs T.term T.term_instL, axMap_of_prefix]
    congr 1; funext v; cases v using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  have hrfe : ∀ (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
      (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) f,
      axMap pre.sigs T.term
      ((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).recursiveFieldExpr
        ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps fds f) =
      (((E₁.get (η₀.map pre.sigs)).block.ctors s c).recursiveFieldExpr
        (E₁.get (η₀.map pre.sigs)).block (η₀.map pre.sigs) ls
        (fun q => axMap pre.sigs T.term (ps q)) (fun g => axMap pre.sigs T.term (fds g)) f) := fun ps fds f =>
    axInst_recField_instantiatedType T η₀ s c ls ps fds f
  have hti : ∀ (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
      (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n) i,
      axMap pre.sigs T.term
      ((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).targetIndex ls ps fds i) =
      (((E₁.get (η₀.map pre.sigs)).block.ctors s c).targetIndex ls
        (fun q => axMap pre.sigs T.term (ps q)) (fun g => axMap pre.sigs T.term (fds g)) i) := fun ps fds i => by
    rw [hblk, hblk1]
    simp only [Ctor.targetIndex, Inductive.map, Ctor.map,
      ← axMap_subst, ← axMap_instL pre.sigs T.term T.term_instL, axMap_of_prefix]
    congr 1; funext v; cases v using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  rw [axMap_ind, axMap_ind, axMap_sort, unstepFamAxHead_base] at iht
  rw [axMap_ctor, axMap_ctor, axMap_ind, unstepFamAxHead_base]
  have hlv : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.level =
      (E₁.get (η₀.map pre.sigs)).block.level := by rw [hblk, hblk1]; rfl
  have hti1 : (fun i => axMap pre.sigs T.term
      ((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).targetIndex ls ps₁ fds₁ i)) =
      (((E₁.get (η₀.map pre.sigs)).block.ctors s c).targetIndex ls
        (fun q => axMap pre.sigs T.term (ps₁ q)) (fun g => axMap pre.sigs T.term (fds₁ g))) :=
    funext (hti ps₁ fds₁)
  have hti2 : (fun i => axMap pre.sigs T.term
      ((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).targetIndex ls ps₂ fds₂ i)) =
      (((E₁.get (η₀.map pre.sigs)).block.ctors s c).targetIndex ls
        (fun q => axMap pre.sigs T.term (ps₂ q)) (fun g => axMap pre.sigs T.term (fds₂ g))) :=
    funext (hti ps₂ fds₂)
  rw [hti1]
  exact DefeqR.ctorDF
    (fun p => hpt p ▸ ihps p)
    (fun f => hord f ▸ ihf f)
    (fun f => hrecT f ▸ ihr f)
    (fun f => by simpa only [axMap_sort, hofe] using ihft f)
    (fun f => by simpa only [axMap_sort, hrfe] using ihrt f)
    (by rwa [hti1, hti2, hlv] at iht)
    (T.base η₀ _ trivial)

private theorem axInst_sound_recrDF (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n} {ι' : IndSig}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι')) (s : ι'.SortIdx)
    (ls : Fin ι'.nlevels → Level ℓ) (l : Level ℓ)
    (ps₁ ps₂ : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (ms₁ ms₂ : ι'.SortIdx → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (mins₁ mins₂ : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (is₁ is₂ : Fin (ι'.allNindices s) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (maj₁ maj₂ : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (hal : ((axEnv E₀ A).get η).block.RecAllowed ls l)
    (ihps : ∀ p, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (ps₁ p) ≡ axMap pre.sigs T.term (ps₂ p) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.paramType ls ps₁ p))
    (ihms : ∀ t, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (ms₁ t) ≡ axMap pre.sigs T.term (ms₂ t) :
      axMap pre.sigs T.term ((axEnv E₀ A).allMotiveType η ls ps₁ l t))
    (ihmins : ∀ t c, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (mins₁ t c) ≡ axMap pre.sigs T.term (mins₂ t c) :
      axMap pre.sigs T.term ((axEnv E₀ A).allCaseFnType η ls ps₁ ms₁ t c))
    (ihis : ∀ i, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (is₁ i) ≡ axMap pre.sigs T.term (is₂ i) :
      axMap pre.sigs T.term ((axEnv E₀ A).allIndexType η ls s ps₁ is₁ i))
    (ihmaj : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term maj₁ ≡ axMap pre.sigs T.term maj₂ :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.sortType η s ls ps₁ is₁))
    (ihres : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (Inductive.motiveResult (ms₁ s) is₁ maj₁) ≡
      axMap pre.sigs T.term (Inductive.motiveResult (ms₂ s) is₂ maj₂) :
      axMap pre.sigs T.term (.sort l)) :
    E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (.recr η s ls l ps₁ ms₁ mins₁ is₁ maj₁) ≡
      axMap pre.sigs T.term (.recr η s ls l ps₂ ms₂ mins₂ is₂ maj₂) :
      axMap pre.sigs T.term (Inductive.motiveResult (ms₁ s) is₁ maj₁) := by
  obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hblk : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : (E₁.get (η₀.map pre.sigs)).block = (E₀.get η₀).block.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  have hal' : (E₁.get (η₀.map pre.sigs)).block.RecAllowed ls l := by
    rw [hblk1, Inductive.recAllowed_map]
    rw [hblk, Inductive.recAllowed_map] at hal
    exact hal
  have hpt := axInst_paramType T η₀ ls ps₁
  have hmot := axInst_allMotiveType T η₀ ls ps₁ l
  have hcase := axInst_allCaseFnType T η₀ ls ps₁ ms₁
  have hidx := axInst_allIndexType T η₀ ls s ps₁ is₁
  have hsortT : axMap pre.sigs T.term
      (((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.sortType
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) s ls ps₁ is₁) =
      (E₁.get (η₀.map pre.sigs)).block.sortType (η₀.map pre.sigs) s ls
        (fun q => axMap pre.sigs T.term (ps₁ q)) (fun j => axMap pre.sigs T.term (is₁ j)) := by
    cases s with
    | inl s₀ =>
      dsimp only [Inductive.sortType]
      rw [axMap_ind, unstepFamAxHead_base]
    | inr a₀ =>
      let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ (ι'.nparams + ι'.auxNindices a₀) :=
        fun p => .var ⟨p.val, by omega⟩
      let isV {ζ : Sigs} : Fin (ι'.auxNindices a₀) → Expr ζ ℓ (ι'.nparams + ι'.auxNindices a₀) :=
        fun j => .var ⟨ι'.nparams + j.val, by omega⟩
      have h1 : ((E₀.get η₀).block.sortType η₀ (.inr a₀) ls psV isV).map (famAxPrefix ζ₀ ℓ₀ k) =
          ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.sortType
            (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) (.inr a₀) ls psV isV := by
        rw [hblk]
        exact Inductive.sortType_map (E₀.get η₀).block (famAxPrefix ζ₀ ℓ₀ k) ls psV η₀ (.inr a₀) isV
      have h2 : ((E₀.get η₀).block.sortType η₀ (.inr a₀) ls psV isV).map pre.sigs =
          (E₁.get (η₀.map pre.sigs)).block.sortType (η₀.map pre.sigs) (.inr a₀) ls psV isV := by
        rw [hblk1]
        exact Inductive.sortType_map (E₀.get η₀).block pre.sigs ls psV η₀ (.inr a₀) isV
      have hsubL : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.sortType
            (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) (.inr a₀) ls ps₁ is₁ =
          (((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.sortType
            (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) (.inr a₀) ls psV isV).subst (Fin.append ps₁ is₁) := by
        rw [Inductive.sortType_subst]; congr 1
        · funext p; exact (Fin.append_left ps₁ is₁ p).symm
        · funext j; exact (Fin.append_right ps₁ is₁ j).symm
      have hsubR : (E₁.get (η₀.map pre.sigs)).block.sortType (η₀.map pre.sigs) (.inr a₀) ls
            (fun q => axMap pre.sigs T.term (ps₁ q)) (fun j => axMap pre.sigs T.term (is₁ j)) =
          ((E₁.get (η₀.map pre.sigs)).block.sortType (η₀.map pre.sigs) (.inr a₀) ls psV isV).subst
            (fun v => axMap pre.sigs T.term (Fin.append ps₁ is₁ v)) := by
        rw [Inductive.sortType_subst]; congr 1
        · funext p; exact (congrArg (axMap pre.sigs T.term) (Fin.append_left ps₁ is₁ p)).symm
        · funext j; exact (congrArg (axMap pre.sigs T.term) (Fin.append_right ps₁ is₁ j)).symm
      rw [hsubL, ← h1, ← axMap_subst, axMap_of_prefix, h2, hsubR]
  have hmres : ∀ (ms : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
      (is : Fin (ι'.allNindices s) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
      (maj : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n),
      axMap pre.sigs T.term (Inductive.motiveResult ms is maj) =
      Inductive.motiveResult (axMap pre.sigs T.term ms) (fun j => axMap pre.sigs T.term (is j))
        (axMap pre.sigs T.term maj) := fun ms is maj => by
    unfold Inductive.motiveResult
    rw [axMap_app, axMap_apps]
  rw [axMap_sort, hmres, hmres] at ihres
  rw [axMap_recr, axMap_recr, unstepFamAxHead_base, hmres]
  exact DefeqR.recrDF hal'
    (fun p => hpt p ▸ ihps p)
    (fun t => hmot t ▸ ihms t)
    (fun t c => hcase t c ▸ ihmins t c)
    (fun i => hidx i ▸ ihis i)
    (hsortT ▸ ihmaj)
    ihres (T.base η₀ _ trivial)

private theorem axInst_sound_etaStruct (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n} {ι' : IndSig}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι')) (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s))
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (is : Fin (ι'.nindices s) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (maj : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (hs : ((axEnv E₀ A).get η).block.IsStructure s c)
    (ihps : ∀ p, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (ps p) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.paramType ls ps p))
    (ihmaj : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term maj : axMap pre.sigs T.term (.ind η s ls ps is))
    (ihreb : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (hs.rebuildTerm η ls ps maj) : axMap pre.sigs T.term (.ind η s ls ps is)) :
    E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (hs.rebuildTerm η ls ps maj) ≡ axMap pre.sigs T.term maj :
      axMap pre.sigs T.term (.ind η s ls ps is) := by
  obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hblk : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : (E₁.get (η₀.map pre.sigs)).block = (E₀.get η₀).block.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  have hs0 : (E₀.get η₀).block.IsStructure s c := by
    rw [hblk] at hs
    exact ⟨hs.ctor_unique, hs.no_nested, hs.no_indices, hs.no_recursive, hs.projectable⟩
  have hs1 : (E₁.get (η₀.map pre.sigs)).block.IsStructure s c := by
    rw [hblk1]; exact hs0.map pre.sigs
  have hpt := axInst_paramType T η₀ ls ps
  have hreb : axMap pre.sigs T.term
      (hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps maj) =
      hs1.rebuildTerm (η₀.map pre.sigs) ls (fun q => axMap pre.sigs T.term (ps q))
        (axMap pre.sigs T.term maj) := by
    let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ (ι'.nparams + 1) := fun p => .var ⟨p.val, by omega⟩
    let majV {ζ : Sigs} : Expr ζ ℓ (ι'.nparams + 1) := .var (Fin.last ι'.nparams)
    have h1 : (hs0.rebuildTerm η₀ ls psV majV).map (famAxPrefix ζ₀ ℓ₀ k) =
        hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls psV majV := by
      simp [hblk, psV, majV]
    have h2 : (hs0.rebuildTerm η₀ ls psV majV).map pre.sigs =
        hs1.rebuildTerm (η₀.map pre.sigs) ls psV majV := by
      simp [hblk1, psV, majV]
    have hsub1 : hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps maj =
        (hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls psV majV).subst (Subst.extend ps maj) := by
      rw [Inductive.IsStructure.rebuildTerm_subst]
      congr 1
      · funext p; exact (Subst.extend_castSucc ps maj p).symm
      · simp [majV, Subst.extend_last]
    have hsub2 : hs1.rebuildTerm (η₀.map pre.sigs) ls (fun q => axMap pre.sigs T.term (ps q))
          (axMap pre.sigs T.term maj) =
        (hs1.rebuildTerm (η₀.map pre.sigs) ls psV majV).subst
          (fun v => axMap pre.sigs T.term (Subst.extend ps maj v)) := by
      rw [Inductive.IsStructure.rebuildTerm_subst]
      congr 1
      · funext p; exact (congrArg (axMap pre.sigs T.term) (Subst.extend_castSucc ps maj p)).symm
      · simp [majV, Subst.extend_last]
    rw [hsub1, ← h1, ← axMap_subst, axMap_of_prefix, h2, hsub2]
  rw [axMap_ind, unstepFamAxHead_base] at ihmaj ihreb ⊢
  rw [hreb] at ihreb ⊢
  exact DefeqR.etaStruct hs1 (fun p => hpt p ▸ ihps p) ihmaj ihreb (T.base η₀ _ trivial)

private theorem axInst_sound_iota (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n} {ι' : IndSig}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι')) (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s))
    (ls : Fin ι'.nlevels → Level ℓ) (u : Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (ms : ι'.SortIdx → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (recFds : Fin (ι'.ctors s c).nrecFields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (hal : ((axEnv E₀ A).get η).block.RecAllowed ls u)
    (ihps : ∀ p, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (ps p) : axMap pre.sigs T.term (((axEnv E₀ A).get η).block.paramType ls ps p))
    (ihms : ∀ t, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (ms t) : axMap pre.sigs T.term ((axEnv E₀ A).allMotiveType η ls ps u t))
    (ihmins : ∀ t c₁, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (mins t c₁) : axMap pre.sigs T.term ((axEnv E₀ A).allCaseFnType η ls ps ms t c₁))
    (ihf : ∀ f, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (fds f) :
      axMap pre.sigs T.term (((((axEnv E₀ A).get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (ihr : ∀ f, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (recFds f) :
      axMap pre.sigs T.term (((((axEnv E₀ A).get η).block.ctors s c).recursive f).instantiatedType
        ((axEnv E₀ A).get η).block η ls ps (Fin.append ps fds)))
    (iht : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.iotaType η ls ps ms s c fds recFds) :
      axMap pre.sigs T.term (.sort u))
    (ihl : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.iotaLhs η ls u ps ms mins s c fds recFds) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.iotaType η ls ps ms s c fds recFds))
    (ihra : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.iotaRhs η ls u ps ms mins s c fds recFds) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.iotaType η ls ps ms s c fds recFds)) :
    E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.iotaLhs η ls u ps ms mins s c fds recFds) ≡
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.iotaRhs η ls u ps ms mins s c fds recFds) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.iotaType η ls ps ms s c fds recFds) := by
  obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hblk : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : (E₁.get (η₀.map pre.sigs)).block = (E₀.get η₀).block.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  have hal' : (E₁.get (η₀.map pre.sigs)).block.RecAllowed ls u := by
    rw [hblk1, Inductive.recAllowed_map]; rw [hblk, Inductive.recAllowed_map] at hal; exact hal
  have hpt := axInst_paramType T η₀ ls ps
  have hmot := axInst_allMotiveType T η₀ ls ps u
  have hcase := axInst_allCaseFnType T η₀ ls ps ms
  have hord : ∀ f, axMap pre.sigs T.term
      (((((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) =
      ((((E₁.get (η₀.map pre.sigs)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append (fun q => axMap pre.sigs T.term (ps q)) fun previous : Fin f.val =>
          axMap pre.sigs T.term (fds (previous.castLE f.isLt.le)))) := fun f => by
    rw [hblk, hblk1]
    simp only [Inductive.map, Ctor.map, Field.map, ← axMap_subst,
      ← axMap_instL pre.sigs T.term T.term_instL, axMap_of_prefix]
    congr 1; funext v; cases v using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  have hrecT := axInst_recField_instantiatedType T η₀ s c ls ps fds
  let mTot := ι'.casesEnd + (ι'.ctors s c).nfields + (ι'.ctors s c).nrecFields
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ mTot :=
    fun p => .var ⟨p.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let msV {ζ : Sigs} : ι'.SortIdx → Expr ζ ℓ mTot := fun w =>
    match w with
    | .inl s' => .var ⟨ι'.nparams + s'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.nparams + ι'.nsorts + a'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let minsV {ζ : Sigs} : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr ζ ℓ mTot := fun t c₁ =>
    match t with
    | .inl s' => .var ⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val, by
        have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt
        dsimp [mTot, IndSig.casesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val, by
        have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt
        dsimp [mTot, IndSig.casesEnd]; omega⟩
  let fdsV {ζ : Sigs} : Fin (ι'.ctors s c).nfields → Expr ζ ℓ mTot :=
    fun f => .var ⟨ι'.casesEnd + f.val, by dsimp [mTot]; omega⟩
  let recFdsV {ζ : Sigs} : Fin (ι'.ctors s c).nrecFields → Expr ζ ℓ mTot :=
    fun r => .var ⟨ι'.casesEnd + (ι'.ctors s c).nfields + r.val, by dsimp [mTot]; omega⟩
  let subIota : Subst (famAxSigs ζ₀ ℓ₀ k) ℓ mTot n := fun v =>
    if h1 : v.val < ι'.nparams then ps ⟨v.val, h1⟩
    else if h2 : v.val < ι'.nparams + ι'.nsorts then ms (.inl ⟨v.val - ι'.nparams, by omega⟩)
    else if h3 : v.val < ι'.motivesEnd then ms (.inr ⟨v.val - ι'.nparams - ι'.nsorts, by dsimp [IndSig.motivesEnd] at h3; omega⟩)
    else if h4 : v.val < ι'.casesEnd then
      let idx := v.val - ι'.motivesEnd
      if h5 : idx < Fin.sum ι'.nctors then
        let ⟨s', c'⟩ := Fin.decodeSigma ι'.nctors ⟨idx, h5⟩
        mins (.inl s') c'
      else
        let ⟨a', c'⟩ := Fin.decodeSigma ι'.auxNctors ⟨idx - Fin.sum ι'.nctors, by dsimp [IndSig.casesEnd] at h4; omega⟩
        mins (.inr a') c'
    else if h6 : v.val < ι'.casesEnd + (ι'.ctors s c).nfields then
      fds ⟨v.val - ι'.casesEnd, by omega⟩
    else
      recFds ⟨v.val - ι'.casesEnd - (ι'.ctors s c).nfields, by have hv := v.isLt; dsimp [mTot] at hv; omega⟩
  have hpsS : (fun p => (psV p).subst subIota) = ps := by
    funext p; dsimp only [psV]; rw [Expr.subst_var]; dsimp only [subIota]; rw [dite_eq_left p.isLt]
  have hmsS : (fun w => (msV w).subst subIota) = ms := by
    funext w; cases w with
    | inl s' =>
      dsimp only [msV]; rw [Expr.subst_var]; dsimp only [subIota]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg (fun x => ms (.inl x)) (Fin.ext (by dsimp only; omega))
    | inr a' =>
      dsimp only [msV]; rw [Expr.subst_var]; dsimp only [subIota]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by dsimp [IndSig.motivesEnd]; omega)]
      exact congrArg (fun x => ms (.inr x)) (Fin.ext (by dsimp only; omega))
  have hminsS : (fun t c₁ => (minsV t c₁).subst subIota) = mins := by
    funext t c₁
    cases t with
    | inl s' =>
      dsimp only [minsV]; rw [Expr.subst_var]; dsimp only [subIota]
      have hlt1 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt2 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt3 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.motivesEnd) := by omega
      have hlt4 : ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.casesEnd := by
        have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
      have hlt5 : (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < Fin.sum ι'.nctors :=
        (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt
      rw [dite_eq_right hlt1, dite_eq_right hlt2, dite_eq_right hlt3, dite_eq_left hlt4]
      rw [dite_eq_left (by omega)]
      have heq : (⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val - ι'.motivesEnd,
          by omega⟩ : Fin (Fin.sum ι'.nctors)) = Fin.encodeSigma ι'.nctors ⟨s', c₁⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq, Fin.decodeSigma_encodeSigma]
    | inr a' =>
      dsimp only [minsV]; rw [Expr.subst_var]; dsimp only [subIota]
      have hlt1 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt2 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt3 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.motivesEnd) := by omega
      have hlt4 : ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.casesEnd := by
        have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
      have hlt5 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd < Fin.sum ι'.nctors) := by omega
      rw [dite_eq_right hlt1, dite_eq_right hlt2, dite_eq_right hlt3, dite_eq_left hlt4]
      rw [dite_eq_right hlt5]
      have heq : (⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd - Fin.sum ι'.nctors,
          by dsimp [IndSig.casesEnd] at hlt4; omega⟩ : Fin (Fin.sum ι'.auxNctors)) =
          Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, Fin.decodeSigma_encodeSigma]
  have hfdsS : (fun f => (fdsV f).subst subIota) = fds := by
    funext f
    dsimp only [fdsV]; rw [Expr.subst_var]; dsimp only [subIota]
    rw [dite_eq_right (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega),
      dite_eq_right (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega),
      dite_eq_right (by dsimp [IndSig.casesEnd]; omega),
      dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hrecFdsS : (fun r => (recFdsV r).subst subIota) = recFds := by
    funext r
    dsimp only [recFdsV]; rw [Expr.subst_var]; dsimp only [subIota]
    rw [dite_eq_right (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega),
      dite_eq_right (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega),
      dite_eq_right (by dsimp [IndSig.casesEnd]; omega),
      dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hpsS' : (fun p => (psV p).subst (fun v => axMap pre.sigs T.term (subIota v))) =
      fun p => axMap pre.sigs T.term (ps p) := by
    funext p; have h := congrFun hpsS p; dsimp only [psV] at h ⊢; rw [Expr.subst_var] at h ⊢; rw [h]
  have hmsS' : (fun w => (msV w).subst (fun v => axMap pre.sigs T.term (subIota v))) =
      fun w => axMap pre.sigs T.term (ms w) := by
    funext w; have h := congrFun hmsS w; cases w <;> (dsimp only [msV] at h ⊢; rw [Expr.subst_var] at h ⊢; rw [h])
  have hminsS' : (fun t c₁ => (minsV t c₁).subst (fun v => axMap pre.sigs T.term (subIota v))) =
      fun t c₁ => axMap pre.sigs T.term (mins t c₁) := by
    funext t c₁; have h := congrFun (congrFun hminsS t) c₁; cases t <;> (dsimp only [minsV] at h ⊢; rw [Expr.subst_var] at h ⊢; rw [h])
  have hfdsS' : (fun f => (fdsV f).subst (fun v => axMap pre.sigs T.term (subIota v))) =
      fun f => axMap pre.sigs T.term (fds f) := by
    funext f; have h := congrFun hfdsS f; dsimp only [fdsV] at h ⊢; rw [Expr.subst_var] at h ⊢; rw [h]
  have hrecFdsS' : (fun r => (recFdsV r).subst (fun v => axMap pre.sigs T.term (subIota v))) =
      fun r => axMap pre.sigs T.term (recFds r) := by
    funext r; have h := congrFun hrecFdsS r; dsimp only [recFdsV] at h ⊢; rw [Expr.subst_var] at h ⊢; rw [h]
  have hpsM1 : (fun p => (psV (ζ := ζ₀) p).map (famAxPrefix ζ₀ ℓ₀ k)) = psV := funext fun _ => rfl
  have hpsM2 : (fun p => (psV (ζ := ζ₀) p).map pre.sigs) = psV := funext fun _ => rfl
  have hmsM1 : (fun w => (msV (ζ := ζ₀) w).map (famAxPrefix ζ₀ ℓ₀ k)) = msV := by funext w; cases w <;> rfl
  have hmsM2 : (fun w => (msV (ζ := ζ₀) w).map pre.sigs) = msV := by funext w; cases w <;> rfl
  have hminsM1 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map (famAxPrefix ζ₀ ℓ₀ k)) = minsV := by funext t c₁; cases t <;> rfl
  have hminsM2 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map pre.sigs) = minsV := by funext t c₁; cases t <;> rfl
  have hfdsM1 : (fun f => (fdsV (ζ := ζ₀) f).map (famAxPrefix ζ₀ ℓ₀ k)) = fdsV := funext fun _ => rfl
  have hfdsM2 : (fun f => (fdsV (ζ := ζ₀) f).map pre.sigs) = fdsV := funext fun _ => rfl
  have hrecFdsM1 : (fun r => (recFdsV (ζ := ζ₀) r).map (famAxPrefix ζ₀ ℓ₀ k)) = recFdsV := funext fun _ => rfl
  have hrecFdsM2 : (fun r => (recFdsV (ζ := ζ₀) r).map pre.sigs) = recFdsV := funext fun _ => rfl
  have hiotaT : axMap pre.sigs T.term
      (((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.iotaType
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps ms s c fds recFds) =
      (E₁.get (η₀.map pre.sigs)).block.iotaType (η₀.map pre.sigs) ls
        (fun p => axMap pre.sigs T.term (ps p)) (fun w => axMap pre.sigs T.term (ms w)) s c
        (fun f => axMap pre.sigs T.term (fds f)) (fun r => axMap pre.sigs T.term (recFds r)) := by
    have h1 : ((E₀.get η₀).block.iotaType η₀ ls psV msV s c fdsV recFdsV).map (famAxPrefix ζ₀ ℓ₀ k) =
        ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.iotaType
          (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls psV msV s c fdsV recFdsV := by
      rw [hblk]
      have hm := Inductive.iotaType_map (E₀.get η₀).block (famAxPrefix ζ₀ ℓ₀ k) η₀ ls psV msV s c fdsV recFdsV
      rw [hpsM1, hmsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : ((E₀.get η₀).block.iotaType η₀ ls psV msV s c fdsV recFdsV).map pre.sigs =
        (E₁.get (η₀.map pre.sigs)).block.iotaType (η₀.map pre.sigs) ls psV msV s c fdsV recFdsV := by
      rw [hblk1]
      have hm := Inductive.iotaType_map (E₀.get η₀).block pre.sigs η₀ ls psV msV s c fdsV recFdsV
      rw [hpsM2, hmsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaType_subst, ← h1,
      ← axMap_subst, axMap_of_prefix, h2, Inductive.iotaType_subst,
      hpsS', hmsS', hfdsS', hrecFdsS']
  have hiotaL : axMap pre.sigs T.term
      (((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.iotaLhs
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls u ps ms mins s c fds recFds) =
      (E₁.get (η₀.map pre.sigs)).block.iotaLhs (η₀.map pre.sigs) ls u
        (fun p => axMap pre.sigs T.term (ps p)) (fun w => axMap pre.sigs T.term (ms w))
        (fun t c₁ => axMap pre.sigs T.term (mins t c₁)) s c
        (fun f => axMap pre.sigs T.term (fds f)) (fun r => axMap pre.sigs T.term (recFds r)) := by
    have h1 : ((E₀.get η₀).block.iotaLhs η₀ ls u psV msV minsV s c fdsV recFdsV).map (famAxPrefix ζ₀ ℓ₀ k) =
        ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.iotaLhs
          (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls u psV msV minsV s c fdsV recFdsV := by
      rw [hblk]
      have hm := Inductive.iotaLhs_map (E₀.get η₀).block (famAxPrefix ζ₀ ℓ₀ k) η₀ ls u psV msV minsV s c fdsV recFdsV
      rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : ((E₀.get η₀).block.iotaLhs η₀ ls u psV msV minsV s c fdsV recFdsV).map pre.sigs =
        (E₁.get (η₀.map pre.sigs)).block.iotaLhs (η₀.map pre.sigs) ls u psV msV minsV s c fdsV recFdsV := by
      rw [hblk1]
      have hm := Inductive.iotaLhs_map (E₀.get η₀).block pre.sigs η₀ ls u psV msV minsV s c fdsV recFdsV
      rw [hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaLhs_subst, ← h1,
      ← axMap_subst, axMap_of_prefix, h2, Inductive.iotaLhs_subst,
      hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  have hiotaR : axMap pre.sigs T.term
      (((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.iotaRhs
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls u ps ms mins s c fds recFds) =
      (E₁.get (η₀.map pre.sigs)).block.iotaRhs (η₀.map pre.sigs) ls u
        (fun p => axMap pre.sigs T.term (ps p)) (fun w => axMap pre.sigs T.term (ms w))
        (fun t c₁ => axMap pre.sigs T.term (mins t c₁)) s c
        (fun f => axMap pre.sigs T.term (fds f)) (fun r => axMap pre.sigs T.term (recFds r)) := by
    have h1 : ((E₀.get η₀).block.iotaRhs η₀ ls u psV msV minsV s c fdsV recFdsV).map (famAxPrefix ζ₀ ℓ₀ k) =
        ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.iotaRhs
          (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls u psV msV minsV s c fdsV recFdsV := by
      rw [hblk]
      have hm := Inductive.iotaRhs_map (E₀.get η₀).block (famAxPrefix ζ₀ ℓ₀ k) η₀ ls u psV msV minsV s c fdsV recFdsV
      rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : ((E₀.get η₀).block.iotaRhs η₀ ls u psV msV minsV s c fdsV recFdsV).map pre.sigs =
        (E₁.get (η₀.map pre.sigs)).block.iotaRhs (η₀.map pre.sigs) ls u psV msV minsV s c fdsV recFdsV := by
      rw [hblk1]
      have hm := Inductive.iotaRhs_map (E₀.get η₀).block pre.sigs η₀ ls u psV msV minsV s c fdsV recFdsV
      rw [hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaRhs_subst, ← h1,
      ← axMap_subst, axMap_of_prefix, h2, Inductive.iotaRhs_subst,
      hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  rw [axMap_sort] at iht
  rw [hiotaT] at iht ihl ihra ⊢
  rw [hiotaL] at ihl ⊢
  rw [hiotaR] at ihra ⊢
  exact DefeqR.iota hal' (fun p => hpt p ▸ ihps p) (fun t => hmot t ▸ ihms t)
    (fun t c₁ => hcase t c₁ ▸ ihmins t c₁) (fun f => hord f ▸ ihf f)
    (fun f => hrecT f ▸ ihr f) iht ihl ihra (T.base η₀ _ trivial)

private theorem axInst_auxParams (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι')) (a : Fin ι'.nnested)
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (q : Fin ((E₀.get η₀).block.auxSorts a).containerSig.nparams) :
    axMap pre.sigs T.term (((E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k)).auxParams
      (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) a ls ps q) =
    ((E₀.get η₀).block.map pre.sigs).auxParams (η₀.map pre.sigs) a ls
      (fun p => axMap pre.sigs T.term (ps p)) q := by
  have h1 : ((E₀.get η₀).block.auxParams η₀ a ls (fun p => .var p) q).map (famAxPrefix ζ₀ ℓ₀ k) =
      ((E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k)).auxParams
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) a ls (fun p => .var p) q :=
    Inductive.auxParams_map (E₀.get η₀).block (famAxPrefix ζ₀ ℓ₀ k) ls (fun p => .var p) η₀ a q
  have h2 : ((E₀.get η₀).block.auxParams η₀ a ls (fun p => .var p) q).map pre.sigs =
      ((E₀.get η₀).block.map pre.sigs).auxParams (η₀.map pre.sigs) a ls (fun p => .var p) q :=
    Inductive.auxParams_map (E₀.get η₀).block pre.sigs ls (fun p => .var p) η₀ a q
  have hs1 : ((E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k)).auxParams
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) a ls ps q =
      (((E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k)).auxParams
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) a ls (fun p => .var p) q).subst ps := by
    unfold Inductive.auxParams; simp only [Expr.subst_subst]; rfl
  have hs2 : ((E₀.get η₀).block.map pre.sigs).auxParams (η₀.map pre.sigs) a ls
        (fun p => axMap pre.sigs T.term (ps p)) q =
      (((E₀.get η₀).block.map pre.sigs).auxParams (η₀.map pre.sigs) a ls (fun p => .var p) q).subst
        (fun p => axMap pre.sigs T.term (ps p)) := by
    unfold Inductive.auxParams; simp only [Expr.subst_subst]; rfl
  rw [hs1, ← h1, ← axMap_subst, axMap_of_prefix, h2, hs2]

private theorem axInst_auxOrd (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι')) (a : Fin ι'.nnested)
    (c : Fin (ι'.auxNctors a)) (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (f : Fin (ι'.auxCtors a c).ctorNfields) :
    axMap pre.sigs T.term
      (let I' := ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block
       let aux := I'.auxSorts a
       let I_a := ((axEnv E₀ A).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I'.auxLevels a ls}.subst
         (Fin.append (I'.auxParams (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) a ls ps)
           fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) =
    (let I' := (E₁.get (η₀.map pre.sigs)).block
     let aux := I'.auxSorts a
     let I_a := (E₁.get aux.head).block
     let c' := c.cast aux.nctors_eq.symm
     ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I'.auxLevels a ls}.subst
       (Fin.append (I'.auxParams (η₀.map pre.sigs) a ls (fun p => axMap pre.sigs T.term (ps p)))
         fun previous : Fin f.val => axMap pre.sigs T.term (fds (previous.castLE f.isLt.le)))) := by
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hblk : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : (E₁.get (η₀.map pre.sigs)).block = (E₀.get η₀).block.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  have hauxHead := axEnvAux_get_base E₀ A k (Nat.le_refl _) ((E₀.get η₀).block.auxSorts a).head
  have hblkA : ((axEnv E₀ A).get (((E₀.get η₀).block.auxSorts a).head.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hauxHead]; cases E₀.get ((E₀.get η₀).block.auxSorts a).head; rfl
  have hblkA1 : (E₁.get (((E₀.get η₀).block.auxSorts a).head.map pre.sigs)).block =
      (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map pre.sigs := by
    rw [Env.get_map pre ((E₀.get η₀).block.auxSorts a).head]
    cases E₀.get ((E₀.get η₀).block.auxSorts a).head; rfl
  dsimp only
  generalize hB1 : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block = B1
  generalize hB2 : (E₁.get (η₀.map pre.sigs)).block = B2
  rw [hblk] at hB1; rw [hblk1] at hB2; subst hB1; subst hB2
  have hblkA' : ((axEnv E₀ A).get (((E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k)).auxSorts a).head).block =
      (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (famAxPrefix ζ₀ ℓ₀ k) := hblkA
  have hblkA1' : (E₁.get (((E₀.get η₀).block.map pre.sigs).auxSorts a).head).block =
      (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map pre.sigs := hblkA1
  rw [hblkA', hblkA1', Inductive.auxLevels_map, Inductive.auxLevels_map, ← axMap_subst]
  congr 1
  · funext v
    cases v using Fin.addCases with
    | left q => rw [Fin.append_left]; exact (axInst_auxParams T η₀ a ls ps q).trans (Fin.append_left _ _ q).symm
    | right j =>
      rw [Fin.append_right]
      exact Eq.symm (Fin.append_right
        (((Inductive.map pre.sigs (E₀.get η₀).block).auxParams (η₀.map pre.sigs) a ls
          fun p => axMap pre.sigs T.term (ps p)))
        (fun previous => axMap pre.sigs T.term (fds (Fin.castLE (by omega) previous))) j)
  · let e0 := (((E₀.get ((E₀.get η₀).block.auxSorts a).head).block.ctors
        ((E₀.get η₀).block.auxSorts a).sort
        (c.cast ((E₀.get η₀).block.auxSorts a).nctors_eq.symm)).ordinary
        (f.cast (((E₀.get η₀).block.auxSorts a).ctorArity_eq c).1.symm)).type
    change axMap pre.sigs T.term ((e0.map (famAxPrefix ζ₀ ℓ₀ k)){(E₀.get η₀).block.auxLevels a ls}) =
      (e0.map pre.sigs){(E₀.get η₀).block.auxLevels a ls}
    rw [← axMap_instL pre.sigs T.term T.term_instL, axMap_of_prefix]

private theorem axInst_auxRec (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι')) (a : Fin ι'.nnested)
    (c : Fin (ι'.auxNctors a)) (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (f : Fin (ι'.auxCtors a c).ctorNrecFields) :
    axMap pre.sigs T.term
      (let I' := ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block
       let aux := I'.auxSorts a
       let I_a := ((axEnv E₀ A).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
         I_a aux.head (I'.auxLevels a ls)
         (I'.auxParams (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) a ls ps)
         (Fin.append (I'.auxParams (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) a ls ps)
           fun g => fds (g.cast (aux.ctorArity_eq c).1))) =
    (let I' := (E₁.get (η₀.map pre.sigs)).block
     let aux := I'.auxSorts a
     let I_a := (E₁.get aux.head).block
     let c' := c.cast aux.nctors_eq.symm
     ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
       I_a aux.head (I'.auxLevels a ls)
       (I'.auxParams (η₀.map pre.sigs) a ls (fun p => axMap pre.sigs T.term (ps p)))
       (Fin.append (I'.auxParams (η₀.map pre.sigs) a ls (fun p => axMap pre.sigs T.term (ps p)))
         fun g => axMap pre.sigs T.term (fds (g.cast (aux.ctorArity_eq c).1)))) := by
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hblk : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : (E₁.get (η₀.map pre.sigs)).block = (E₀.get η₀).block.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  let aux0 := (E₀.get η₀).block.auxSorts a
  let I_a0 := (E₀.get aux0.head).block
  let c'0 := c.cast aux0.nctors_eq.symm
  let r0 := (I_a0.ctors aux0.sort c'0).recursive (f.cast (aux0.ctorArity_eq c).2.symm)
  have hauxHead := axEnvAux_get_base E₀ A k (Nat.le_refl _) aux0.head
  have hblkA : ((axEnv E₀ A).get (aux0.head.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      I_a0.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hauxHead]; dsimp [I_a0]; cases E₀.get aux0.head; rfl
  have hblkA1 : (E₁.get (aux0.head.map pre.sigs)).block = I_a0.map pre.sigs := by
    dsimp [I_a0]; rw [Env.get_map pre aux0.head]; cases E₀.get aux0.head; rfl
  dsimp only
  generalize hB1 : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block = B1
  generalize hB2 : (E₁.get (η₀.map pre.sigs)).block = B2
  rw [hblk] at hB1; rw [hblk1] at hB2; subst hB1; subst hB2
  have hblkA' : ((axEnv E₀ A).get (((E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k)).auxSorts a).head).block =
      I_a0.map (famAxPrefix ζ₀ ℓ₀ k) := hblkA
  have hblkA1' : (E₁.get (((E₀.get η₀).block.map pre.sigs).auxSorts a).head).block =
      I_a0.map pre.sigs := hblkA1
  rw [hblkA', hblkA1', Inductive.auxLevels_map, Inductive.auxLevels_map]
  have h1 : (r0.instantiatedType I_a0 aux0.head ((E₀.get η₀).block.auxLevels a ls)
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).map (famAxPrefix ζ₀ ℓ₀ k) =
      (r0.map (famAxPrefix ζ₀ ℓ₀ k)).instantiatedType
        (I_a0.map (famAxPrefix ζ₀ ℓ₀ k)) (aux0.head.map (famAxPrefix ζ₀ ℓ₀ k))
        ((E₀.get η₀).block.auxLevels a ls) (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v) := by
    have hm := RecField.instantiatedType_map r0 I_a0 (famAxPrefix ζ₀ ℓ₀ k) aux0.head
      ((E₀.get η₀).block.auxLevels a ls) (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
    have hpsM : (fun (i : Fin aux0.containerSig.nparams) => Expr.map (famAxPrefix ζ₀ ℓ₀ k)
        (Expr.var (ζ := ζ₀) (ℓ := ℓ) (n := aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) ⟨i.val, by omega⟩)) =
        (fun (p : Fin aux0.containerSig.nparams) => Expr.var ⟨p.val, by omega⟩) := funext fun _ => rfl
    have hsubM : Subst.map (famAxPrefix ζ₀ ℓ₀ k)
        (fun v : Fin (aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) =>
          Expr.var (ζ := ζ₀) (ℓ := ℓ) v) = (fun v => Expr.var v) := funext fun _ => rfl
    rw [hpsM, hsubM] at hm; exact hm
  have h2 : (r0.instantiatedType I_a0 aux0.head ((E₀.get η₀).block.auxLevels a ls)
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).map pre.sigs =
      (r0.map pre.sigs).instantiatedType (I_a0.map pre.sigs) (aux0.head.map pre.sigs)
        ((E₀.get η₀).block.auxLevels a ls) (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v) := by
    have hm := RecField.instantiatedType_map r0 I_a0 pre.sigs aux0.head
      ((E₀.get η₀).block.auxLevels a ls) (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
    have hpsM : (fun (i : Fin aux0.containerSig.nparams) => Expr.map pre.sigs
        (Expr.var (ζ := ζ₀) (ℓ := ℓ) (n := aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) ⟨i.val, by omega⟩)) =
        (fun (p : Fin aux0.containerSig.nparams) => Expr.var ⟨p.val, by omega⟩) := funext fun _ => rfl
    have hsubM : Subst.map pre.sigs
        (fun v : Fin (aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) =>
          Expr.var (ζ := ζ₀) (ℓ := ℓ) v) = (fun v => Expr.var v) := funext fun _ => rfl
    rw [hpsM, hsubM] at hm; exact hm
  let aps1 : Fin aux0.containerSig.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n :=
    ((E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k)).auxParams (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) a ls ps
  let aps2 : Fin aux0.containerSig.nparams → Expr ζ₁ ℓ n :=
    ((E₀.get η₀).block.map pre.sigs).auxParams (η₀.map pre.sigs) a ls (fun p => axMap pre.sigs T.term (ps p))
  let afd1 : Fin (aux0.containerSig.ctors aux0.sort c'0).nfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n :=
    fun g => fds (g.cast (aux0.ctorArity_eq c).1)
  let afd2 : Fin (aux0.containerSig.ctors aux0.sort c'0).nfields → Expr ζ₁ ℓ n :=
    fun g => axMap pre.sigs T.term (fds (g.cast (aux0.ctorArity_eq c).1))
  have hsub1 : (r0.map (famAxPrefix ζ₀ ℓ₀ k)).instantiatedType
        (I_a0.map (famAxPrefix ζ₀ ℓ₀ k)) (aux0.head.map (famAxPrefix ζ₀ ℓ₀ k))
        ((E₀.get η₀).block.auxLevels a ls) aps1 (Fin.append aps1 afd1) =
      ((r0.map (famAxPrefix ζ₀ ℓ₀ k)).instantiatedType
        (I_a0.map (famAxPrefix ζ₀ ℓ₀ k)) (aux0.head.map (famAxPrefix ζ₀ ℓ₀ k))
        ((E₀.get η₀).block.auxLevels a ls)
        (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append aps1 afd1) := by
    rw [RecField.instantiatedType_subst]; congr 1; funext p; exact (Fin.append_left aps1 afd1 p).symm
  have hsub2 : (r0.map pre.sigs).instantiatedType
        (I_a0.map pre.sigs) (aux0.head.map pre.sigs)
        ((E₀.get η₀).block.auxLevels a ls) aps2 (Fin.append aps2 afd2) =
      ((r0.map pre.sigs).instantiatedType
        (I_a0.map pre.sigs) (aux0.head.map pre.sigs)
        ((E₀.get η₀).block.auxLevels a ls)
        (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append aps2 afd2) := by
    rw [RecField.instantiatedType_subst]; congr 1; funext p; exact (Fin.append_left aps2 afd2 p).symm
  change axMap pre.sigs T.term ((r0.map (famAxPrefix ζ₀ ℓ₀ k)).instantiatedType
      (I_a0.map (famAxPrefix ζ₀ ℓ₀ k)) (aux0.head.map (famAxPrefix ζ₀ ℓ₀ k))
      ((E₀.get η₀).block.auxLevels a ls) aps1 (Fin.append aps1 afd1)) =
    (r0.map pre.sigs).instantiatedType (I_a0.map pre.sigs) (aux0.head.map pre.sigs)
      ((E₀.get η₀).block.auxLevels a ls) aps2 (Fin.append aps2 afd2)
  rw [hsub1, ← h1, ← axMap_subst, axMap_of_prefix, h2, hsub2]
  congr 1; funext v
  cases v using Fin.addCases with
  | left q => rw [Fin.append_left]; exact (axInst_auxParams T η₀ a ls ps q).trans (Fin.append_left _ _ q).symm
  | right g => rw [Fin.append_right]; exact (Fin.append_right aps2 afd2 g).symm

private theorem axInst_sound_auxIota (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n} {ι' : IndSig}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.inductive ι')) (a : Fin ι'.nnested) (c : Fin (ι'.auxNctors a))
    (ls : Fin ι'.nlevels → Level ℓ) (u : Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (ms : ι'.SortIdx → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (recFds : Fin (ι'.auxCtors a c).ctorNrecFields → Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n)
    (hal : ((axEnv E₀ A).get η).block.RecAllowed ls u)
    (ihps : ∀ p, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (ps p) : axMap pre.sigs T.term (((axEnv E₀ A).get η).block.paramType ls ps p))
    (ihms : ∀ t, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (ms t) : axMap pre.sigs T.term ((axEnv E₀ A).allMotiveType η ls ps u t))
    (ihmins : ∀ t c₁, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (mins t c₁) : axMap pre.sigs T.term ((axEnv E₀ A).allCaseFnType η ls ps ms t c₁))
    (ihf : ∀ f, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (fds f) :
      axMap pre.sigs T.term (let I := ((axEnv E₀ A).get η).block
        let aux := I.auxSorts a
        let I_a := ((axEnv E₀ A).get aux.head).block
        let c' := c.cast aux.nctors_eq.symm
        ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I.auxLevels a ls}.subst
          (Fin.append (I.auxParams η a ls ps) fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (ihr : ∀ f, E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (recFds f) :
      axMap pre.sigs T.term (let I := ((axEnv E₀ A).get η).block
        let aux := I.auxSorts a
        let I_a := ((axEnv E₀ A).get aux.head).block
        let c' := c.cast aux.nctors_eq.symm
        ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
          I_a aux.head (I.auxLevels a ls) (I.auxParams η a ls ps)
          (Fin.append (I.auxParams η a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))))
    (iht : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term ((axEnv E₀ A).auxIotaType η ls ps ms a c fds recFds) :
      axMap pre.sigs T.term (.sort u))
    (ihl : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term ((axEnv E₀ A).auxIotaLhs η ls u ps ms mins a c fds recFds) :
      axMap pre.sigs T.term ((axEnv E₀ A).auxIotaType η ls ps ms a c fds recFds))
    (ihra : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.auxIotaRhs η ls u ps ms mins a c fds recFds) :
      axMap pre.sigs T.term ((axEnv E₀ A).auxIotaType η ls ps ms a c fds recFds)) :
    E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term ((axEnv E₀ A).auxIotaLhs η ls u ps ms mins a c fds recFds) ≡
      axMap pre.sigs T.term (((axEnv E₀ A).get η).block.auxIotaRhs η ls u ps ms mins a c fds recFds) :
      axMap pre.sigs T.term ((axEnv E₀ A).auxIotaType η ls ps ms a c fds recFds) := by
  obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
  let hpreF := axEnvPrefix E₀ A k (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ℓ₀ k := axEnvPrefix_sigs E₀ A k (Nat.le_refl _)
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hblk : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : (E₁.get (η₀.map pre.sigs)).block = (E₀.get η₀).block.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  have hal' : (E₁.get (η₀.map pre.sigs)).block.RecAllowed ls u := by
    rw [hblk1, Inductive.recAllowed_map]; rw [hblk, Inductive.recAllowed_map] at hal; exact hal
  have hpt := axInst_paramType T η₀ ls ps
  have hmot := axInst_allMotiveType T η₀ ls ps u
  have hcase := axInst_allCaseFnType T η₀ ls ps ms
  let mTot := ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + (ι'.auxCtors a c).ctorNrecFields
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ mTot :=
    fun p => .var ⟨p.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let msV {ζ : Sigs} : ι'.SortIdx → Expr ζ ℓ mTot := fun w =>
    match w with
    | .inl s' => .var ⟨ι'.nparams + s'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.nparams + ι'.nsorts + a'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let minsV {ζ : Sigs} : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr ζ ℓ mTot := fun t c₁ =>
    match t with
    | .inl s' => .var ⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val, by
        have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt
        dsimp [mTot, IndSig.casesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val, by
        have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt
        dsimp [mTot, IndSig.casesEnd]; omega⟩
  let fdsV {ζ : Sigs} : Fin (ι'.auxCtors a c).ctorNfields → Expr ζ ℓ mTot :=
    fun f => .var ⟨ι'.casesEnd + f.val, by dsimp [mTot]; omega⟩
  let recFdsV {ζ : Sigs} : Fin (ι'.auxCtors a c).ctorNrecFields → Expr ζ ℓ mTot :=
    fun r => .var ⟨ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val, by dsimp [mTot]; omega⟩
  let subAux : Subst (famAxSigs ζ₀ ℓ₀ k) ℓ mTot n := fun v =>
    if h1 : v.val < ι'.nparams then ps ⟨v.val, h1⟩
    else if h2 : v.val < ι'.nparams + ι'.nsorts then ms (.inl ⟨v.val - ι'.nparams, by omega⟩)
    else if h3 : v.val < ι'.motivesEnd then ms (.inr ⟨v.val - ι'.nparams - ι'.nsorts, by dsimp [IndSig.motivesEnd] at h3; omega⟩)
    else if h4 : v.val < ι'.casesEnd then
      let idx := v.val - ι'.motivesEnd
      if h5 : idx < Fin.sum ι'.nctors then
        let ⟨s', c'⟩ := Fin.decodeSigma ι'.nctors ⟨idx, h5⟩
        mins (.inl s') c'
      else
        let ⟨a', c'⟩ := Fin.decodeSigma ι'.auxNctors ⟨idx - Fin.sum ι'.nctors, by dsimp [IndSig.casesEnd] at h4; omega⟩
        mins (.inr a') c'
    else if h6 : v.val < ι'.casesEnd + (ι'.auxCtors a c).ctorNfields then
      fds ⟨v.val - ι'.casesEnd, by omega⟩
    else
      recFds ⟨v.val - ι'.casesEnd - (ι'.auxCtors a c).ctorNfields, by have hv := v.isLt; dsimp [mTot] at hv; omega⟩
  have hpsS : (fun p => (psV p).subst subAux) = ps := by
    funext p; dsimp only [psV]; rw [Expr.subst_var]; dsimp only [subAux]; rw [dite_eq_left p.isLt]
  have hmsS : (fun w => (msV w).subst subAux) = ms := by
    funext w; cases w with
    | inl s' =>
      dsimp only [msV]; rw [Expr.subst_var]; dsimp only [subAux]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg (fun x => ms (.inl x)) (Fin.ext (by dsimp only; omega))
    | inr a' =>
      dsimp only [msV]; rw [Expr.subst_var]; dsimp only [subAux]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by dsimp [IndSig.motivesEnd]; omega)]
      exact congrArg (fun x => ms (.inr x)) (Fin.ext (by dsimp only; omega))
  have hminsS : (fun t c₁ => (minsV t c₁).subst subAux) = mins := by
    funext t c₁
    cases t with
    | inl s' =>
      dsimp only [minsV]; rw [Expr.subst_var]; dsimp only [subAux]
      have hlt1 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt2 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt3 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.motivesEnd) := by omega
      have hlt4 : ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.casesEnd := by
        have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
      have hlt5 : (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < Fin.sum ι'.nctors :=
        (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt
      rw [dite_eq_right hlt1, dite_eq_right hlt2, dite_eq_right hlt3, dite_eq_left hlt4]
      rw [dite_eq_left (by omega)]
      have heq : (⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val - ι'.motivesEnd,
          by omega⟩ : Fin (Fin.sum ι'.nctors)) = Fin.encodeSigma ι'.nctors ⟨s', c₁⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq, Fin.decodeSigma_encodeSigma]
    | inr a' =>
      dsimp only [minsV]; rw [Expr.subst_var]; dsimp only [subAux]
      have hlt1 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt2 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt3 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.motivesEnd) := by omega
      have hlt4 : ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.casesEnd := by
        have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
      have hlt5 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd < Fin.sum ι'.nctors) := by omega
      rw [dite_eq_right hlt1, dite_eq_right hlt2, dite_eq_right hlt3, dite_eq_left hlt4]
      rw [dite_eq_right hlt5]
      have heq : (⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd - Fin.sum ι'.nctors,
          by dsimp [IndSig.casesEnd] at hlt4; omega⟩ : Fin (Fin.sum ι'.auxNctors)) =
          Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, Fin.decodeSigma_encodeSigma]
  have hfdsS : (fun f => (fdsV f).subst subAux) = fds := by
    funext f
    dsimp only [fdsV]; rw [Expr.subst_var]; dsimp only [subAux]
    rw [dite_eq_right (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega),
      dite_eq_right (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega),
      dite_eq_right (by dsimp [IndSig.casesEnd]; omega),
      dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hrecFdsS : (fun r => (recFdsV r).subst subAux) = recFds := by
    funext r
    dsimp only [recFdsV]; rw [Expr.subst_var]; dsimp only [subAux]
    rw [dite_eq_right (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega),
      dite_eq_right (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega),
      dite_eq_right (by dsimp [IndSig.casesEnd]; omega),
      dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  have hpsS' : (fun p => (psV p).subst (fun v => axMap pre.sigs T.term (subAux v))) =
      fun p => axMap pre.sigs T.term (ps p) := by
    funext p; have h := congrFun hpsS p; dsimp only [psV] at h ⊢; rw [Expr.subst_var] at h ⊢; rw [h]
  have hmsS' : (fun w => (msV w).subst (fun v => axMap pre.sigs T.term (subAux v))) =
      fun w => axMap pre.sigs T.term (ms w) := by
    funext w; have h := congrFun hmsS w; cases w <;> (dsimp only [msV] at h ⊢; rw [Expr.subst_var] at h ⊢; rw [h])
  have hminsS' : (fun t c₁ => (minsV t c₁).subst (fun v => axMap pre.sigs T.term (subAux v))) =
      fun t c₁ => axMap pre.sigs T.term (mins t c₁) := by
    funext t c₁; have h := congrFun (congrFun hminsS t) c₁; cases t <;> (dsimp only [minsV] at h ⊢; rw [Expr.subst_var] at h ⊢; rw [h])
  have hfdsS' : (fun f => (fdsV f).subst (fun v => axMap pre.sigs T.term (subAux v))) =
      fun f => axMap pre.sigs T.term (fds f) := by
    funext f; have h := congrFun hfdsS f; dsimp only [fdsV] at h ⊢; rw [Expr.subst_var] at h ⊢; rw [h]
  have hrecFdsS' : (fun r => (recFdsV r).subst (fun v => axMap pre.sigs T.term (subAux v))) =
      fun r => axMap pre.sigs T.term (recFds r) := by
    funext r; have h := congrFun hrecFdsS r; dsimp only [recFdsV] at h ⊢; rw [Expr.subst_var] at h ⊢; rw [h]
  have hpsM1 : (fun p => (psV (ζ := ζ₀) p).map (famAxPrefix ζ₀ ℓ₀ k)) = psV := funext fun _ => rfl
  have hpsM2 : (fun p => (psV (ζ := ζ₀) p).map pre.sigs) = psV := funext fun _ => rfl
  have hmsM1 : (fun w => (msV (ζ := ζ₀) w).map (famAxPrefix ζ₀ ℓ₀ k)) = msV := by funext w; cases w <;> rfl
  have hmsM2 : (fun w => (msV (ζ := ζ₀) w).map pre.sigs) = msV := by funext w; cases w <;> rfl
  have hminsM1 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map (famAxPrefix ζ₀ ℓ₀ k)) = minsV := by funext t c₁; cases t <;> rfl
  have hminsM2 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map pre.sigs) = minsV := by funext t c₁; cases t <;> rfl
  have hfdsM1 : (fun f => (fdsV (ζ := ζ₀) f).map (famAxPrefix ζ₀ ℓ₀ k)) = fdsV := funext fun _ => rfl
  have hfdsM2 : (fun f => (fdsV (ζ := ζ₀) f).map pre.sigs) = fdsV := funext fun _ => rfl
  have hrecFdsM1 : (fun r => (recFdsV (ζ := ζ₀) r).map (famAxPrefix ζ₀ ℓ₀ k)) = recFdsV := funext fun _ => rfl
  have hrecFdsM2 : (fun r => (recFdsV (ζ := ζ₀) r).map pre.sigs) = recFdsV := funext fun _ => rfl
  have hauxT : axMap pre.sigs T.term
      ((axEnv E₀ A).auxIotaType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls ps ms a c fds recFds) =
      E₁.auxIotaType (η₀.map pre.sigs) ls
        (fun p => axMap pre.sigs T.term (ps p)) (fun w => axMap pre.sigs T.term (ms w)) a c
        (fun f => axMap pre.sigs T.term (fds f)) (fun r => axMap pre.sigs T.term (recFds r)) := by
    have h1 : (E₀.auxIotaType η₀ ls psV msV a c fdsV recFdsV).map (famAxPrefix ζ₀ ℓ₀ k) =
        (axEnv E₀ A).auxIotaType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls psV msV a c fdsV recFdsV := by
      have hm := Env.auxIotaType_map η₀ ls psV msV hpreF a c fdsV recFdsV
      rw [hpreFsigs, hpsM1, hmsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : (E₀.auxIotaType η₀ ls psV msV a c fdsV recFdsV).map pre.sigs =
        E₁.auxIotaType (η₀.map pre.sigs) ls psV msV a c fdsV recFdsV := by
      have hm := Env.auxIotaType_map η₀ ls psV msV pre a c fdsV recFdsV
      rw [hpsM2, hmsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hfdsS, ← hrecFdsS, ← Env.auxIotaType_subst, ← h1,
      ← axMap_subst, axMap_of_prefix, h2, Env.auxIotaType_subst,
      hpsS', hmsS', hfdsS', hrecFdsS']
  have hauxL : axMap pre.sigs T.term
      ((axEnv E₀ A).auxIotaLhs (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls u ps ms mins a c fds recFds) =
      E₁.auxIotaLhs (η₀.map pre.sigs) ls u
        (fun p => axMap pre.sigs T.term (ps p)) (fun w => axMap pre.sigs T.term (ms w))
        (fun t c₁ => axMap pre.sigs T.term (mins t c₁)) a c
        (fun f => axMap pre.sigs T.term (fds f)) (fun r => axMap pre.sigs T.term (recFds r)) := by
    have h1 : (E₀.auxIotaLhs η₀ ls u psV msV minsV a c fdsV recFdsV).map (famAxPrefix ζ₀ ℓ₀ k) =
        (axEnv E₀ A).auxIotaLhs (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls u psV msV minsV a c fdsV recFdsV := by
      have hm := Env.auxIotaLhs_map η₀ ls u psV msV minsV hpreF a c fdsV recFdsV
      rw [hpreFsigs, hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : (E₀.auxIotaLhs η₀ ls u psV msV minsV a c fdsV recFdsV).map pre.sigs =
        E₁.auxIotaLhs (η₀.map pre.sigs) ls u psV msV minsV a c fdsV recFdsV := by
      have hm := Env.auxIotaLhs_map η₀ ls u psV msV minsV pre a c fdsV recFdsV
      rw [hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Env.auxIotaLhs_subst, ← h1,
      ← axMap_subst, axMap_of_prefix, h2, Env.auxIotaLhs_subst,
      hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  have hauxR : axMap pre.sigs T.term
      (((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.auxIotaRhs
        (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls u ps ms mins a c fds recFds) =
      (E₁.get (η₀.map pre.sigs)).block.auxIotaRhs (η₀.map pre.sigs) ls u
        (fun p => axMap pre.sigs T.term (ps p)) (fun w => axMap pre.sigs T.term (ms w))
        (fun t c₁ => axMap pre.sigs T.term (mins t c₁)) a c
        (fun f => axMap pre.sigs T.term (fds f)) (fun r => axMap pre.sigs T.term (recFds r)) := by
    have h1 : ((E₀.get η₀).block.auxIotaRhs η₀ ls u psV msV minsV a c fdsV recFdsV).map (famAxPrefix ζ₀ ℓ₀ k) =
        ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).block.auxIotaRhs
          (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) ls u psV msV minsV a c fdsV recFdsV := by
      rw [hblk]
      have hm := Inductive.auxIotaRhs_map (E₀.get η₀).block (famAxPrefix ζ₀ ℓ₀ k) η₀ ls u psV msV minsV a c fdsV recFdsV
      rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : ((E₀.get η₀).block.auxIotaRhs η₀ ls u psV msV minsV a c fdsV recFdsV).map pre.sigs =
        (E₁.get (η₀.map pre.sigs)).block.auxIotaRhs (η₀.map pre.sigs) ls u psV msV minsV a c fdsV recFdsV := by
      rw [hblk1]
      have hm := Inductive.auxIotaRhs_map (E₀.get η₀).block pre.sigs η₀ ls u psV msV minsV a c fdsV recFdsV
      rw [hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.auxIotaRhs_subst, ← h1,
      ← axMap_subst, axMap_of_prefix, h2, Inductive.auxIotaRhs_subst,
      hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  rw [axMap_sort] at iht
  rw [hauxT] at iht ihl ihra ⊢
  rw [hauxL] at ihl ⊢
  rw [hauxR] at ihra ⊢
  exact DefeqR.auxIota hal' (fun p => hpt p ▸ ihps p) (fun t => hmot t ▸ ihms t)
    (fun t c₁ => hcase t c₁ ▸ ihmins t c₁) (fun f => axInst_auxOrd T η₀ a c ls ps fds f ▸ ihf f)
    (fun f => axInst_auxRec T η₀ a c ls ps fds f ▸ ihr f) iht ihl ihra (T.base η₀ _ trivial)

private theorem axInst_sound_delta (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n nl : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n}
    (η : Head (famAxSigs ζ₀ ℓ₀ k) (.const .def nl)) (ls : Fin nl → Level ℓ) (l : Level ℓ)
    (iht : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (((axEnv E₀ A).get η).constType{ls}.wkClosed (n := n)) :
      axMap pre.sigs T.term (.sort l))
    (ihv : E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (((axEnv E₀ A).get η).defValue{ls}.wkClosed (n := n)) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).constType{ls}.wkClosed (n := n))) :
    E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁]
      axMap pre.sigs T.term (.const η ls) ≡
      axMap pre.sigs T.term (((axEnv E₀ A).get η).defValue{ls}.wkClosed (n := n)) :
      axMap pre.sigs T.term (((axEnv E₀ A).get η).constType{ls}.wkClosed (n := n)) := by
  obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
  have hget := axEnvAux_get_base E₀ A k (Nat.le_refl _) η₀
  have hct : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).constType =
      (E₀.get η₀).constType.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hct1 : (E₁.get (η₀.map pre.sigs)).constType = (E₀.get η₀).constType.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  have hval : ((axEnv E₀ A).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).defValue =
      (E₀.get η₀).defValue.map (famAxPrefix ζ₀ ℓ₀ k) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hval1 : (E₁.get (η₀.map pre.sigs)).defValue = (E₀.get η₀).defValue.map pre.sigs := by
    rw [Env.get_map pre η₀]; cases E₀.get η₀; rfl
  have htyEq : axMap pre.sigs T.term (((axEnv E₀ A).get
      (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).constType{ls}.wkClosed (n := n)) =
      (E₁.get (η₀.map pre.sigs)).constType{ls}.wkClosed (n := n) := by
    rw [hct, hct1, Expr.wkClosed_eq_rename, ← axMap_rename,
      ← axMap_instL pre.sigs T.term T.term_instL, axMap_of_prefix, Expr.wkClosed_eq_rename]
  have hvEq : axMap pre.sigs T.term (((axEnv E₀ A).get
      (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).defValue{ls}.wkClosed (n := n)) =
      (E₁.get (η₀.map pre.sigs)).defValue{ls}.wkClosed (n := n) := by
    rw [hval, hval1, Expr.wkClosed_eq_rename, ← axMap_rename,
      ← axMap_instL pre.sigs T.term T.term_instL, axMap_of_prefix, Expr.wkClosed_eq_rename]
  rw [axMap_const, classifyFamAxHead_base]
  rw [axMap_sort] at iht
  rw [htyEq] at iht ihv ⊢
  rw [hvEq] at ihv ⊢
  exact DefeqR.delta iht ihv (T.base η₀ _ trivial)

/-- **Main instantiation metatheorem:** every `Defeq` derivation in `axEnv E₀ A`
translates under `axMap pre.sigs T.term` into `DefeqR E₁ K₁`. -/
theorem axInst_sound (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n}
    {e₁ e₂ t : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n}
    (h : (axEnv E₀ A)[Γ] ⊢ e₁ ≡ e₂ : t) :
    E₁[axMapCtx pre.sigs T.term Γ] ⊢[K₁] axMap pre.sigs T.term e₁ ≡ axMap pre.sigs T.term e₂ :
      axMap pre.sigs T.term t := by
  induction h with
  | @var n Γ v l _ ih =>
    rw [← axMapCtx_get pre.sigs T.term Γ v] at ih ⊢
    exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | @constDF n nl kind Γ η ls l _ _ iht =>
    exact axInst_sound_constDF T η ls l iht
  | @indDF n Γ ι' η s ls ps₁ ps₂ is₁ is₂ _ _ _ ihps ihis =>
    exact axInst_sound_indDF T η s ls ps₁ ps₂ is₁ is₂ ihps ihis
  | @ctorDF n Γ ι' η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ fLv rLv _ _ _ _ _ _ _ ihps ihf ihr ihft ihrt iht =>
    exact axInst_sound_ctorDF T η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ fLv rLv ihps ihf ihr ihft ihrt iht
  | @recrDF n Γ ι' η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal _ _ _ _ _ _ _
      ihps ihms ihmins ihis ihmaj ihres =>
    exact axInst_sound_recrDF T η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal ihps ihms ihmins ihis ihmaj ihres
  | appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    simp only [← axMap_inst] at ihres ⊢
    exact .appDF iht iht' ihf iha ihres
  | lamDF _ _ _ _ _ iht iht' iht₂' ihe₁ ihe₂ =>
    exact .lamDF iht iht' iht₂' ihe₁ ihe₂
  | forallEDF _ _ _ iht ih₁ ih₂ =>
    exact .forallEDF iht ih₁ ih₂
  | defeqDF _ _ iht ihe =>
    exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihte ihee =>
    simp only [← axMap_inst] at ihte ihee ⊢
    exact .beta iht iht' ihe' ihe ihte ihee
  | zeta _ _ _ _ iht ihv ihr ihe =>
    simp only [← axMap_inst] at ihe ⊢
    exact .zeta iht ihv ihr ihe
  | eta _ _ _ _ _ iht iht' ihtw ihew ihe =>
    simp only [axMap_lamE, axMap_app, axMap_var, axMap_forallE, axMap_wk, axMap_wkFrom] at ihtw ihew ⊢
    exact .eta iht iht' ihtw ihew ihe
  | @etaStruct n Γ ι' η s c ls ps is maj hs _ _ _ _ ihps ihmaj ihreb =>
    exact axInst_sound_etaStruct T η s c ls ps is maj hs ihps ihmaj ihreb
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    exact .proofIrrel ihp ih1 ih2
  | @iota n Γ ι' η s c ls u ps ms mins fds recFds hal _ _ _ _ _ _ _ _ _
      ihps ihms ihmins ihf ihr iht ihl ihra =>
    exact axInst_sound_iota T η s c ls u ps ms mins fds recFds hal ihps ihms ihmins ihf ihr iht ihl ihra
  | @auxIota n Γ ι' η a c ls u ps ms mins fds recFds hal _ _ _ _ _ _ _ _ _
      ihps ihms ihmins ihf ihr iht ihl ihra =>
    exact axInst_sound_auxIota T η a c ls u ps ms mins fds recFds hal ihps ihms ihmins ihf ihr iht ihl ihra
  | @delta n nl Γ η ls l _ _ _ iht ihv =>
    exact axInst_sound_delta T η ls l iht ihv
  | @quotDF n Γ η l α₁ α₂ r₁ r₂ _ _ _ ihα ihr =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    rw [axMap_quot, axMap_quot, axMap_sort, unstepFamAxHead_base]
    exact DefeqR.quotDF ihα (axInst_quotRelType T α₁ ▸ ihr) (T.base η₀ _ trivial)
  | @quotMkDF n Γ η l α₁ α₂ r₁ r₂ a₁ a₂ _ _ _ _ ihα ihr iha =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    rw [axMap_quotMk, axMap_quotMk, axMap_quot, unstepFamAxHead_base]
    exact DefeqR.quotMkDF ihα (axInst_quotRelType T α₁ ▸ ihr) iha (T.base η₀ _ trivial)
  | @quotLiftDF n Γ η l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ _ _ _ _ _ _ _
      ihα ihr ihβ ihf ihh iha =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    rw [axMap_forallE, axMap_wk] at ihf
    rw [axMap_quot, unstepFamAxHead_base] at iha
    rw [axMap_quotLift, axMap_quotLift, unstepFamAxHead_base]
    exact DefeqR.quotLiftDF ihα (axInst_quotRelType T α₁ ▸ ihr) ihβ ihf
      (axInst_quotCompatType T η₀ l₂ α₁ r₁ β₁ f₁ ▸ ihh) iha (T.base η₀ _ trivial)
  | @quotIndDF n Γ η l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ _ _ _ _ _ _ _
      ihα ihr ihβ ihf iha ihres =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hmot : axMap pre.sigs T.term (Quot.motiveType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) l α₁ r₁) =
        Quot.motiveType (η₀.map pre.sigs) l (axMap pre.sigs T.term α₁) (axMap pre.sigs T.term r₁) := by
      unfold Quot.motiveType
      rw [axMap_forallE, axMap_quot, axMap_sort, unstepFamAxHead_base]
    have hmin : axMap pre.sigs T.term (Quot.minorType (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) l α₁ r₁ β₁) =
        Quot.minorType (η₀.map pre.sigs) l (axMap pre.sigs T.term α₁) (axMap pre.sigs T.term r₁)
          (axMap pre.sigs T.term β₁) := by
      unfold Quot.minorType Quot.minorQuotMk
      rw [axMap_forallE, axMap_app, axMap_quotMk, axMap_var, unstepFamAxHead_base, axMap_wk, axMap_wk, axMap_wk]
    rw [axMap_quot, unstepFamAxHead_base] at iha
    rw [axMap_app, axMap_app, axMap_sort] at ihres
    rw [axMap_quotInd, axMap_quotInd, axMap_app, unstepFamAxHead_base]
    exact DefeqR.quotIndDF ihα (axInst_quotRelType T α₁ ▸ ihr) (hmot ▸ ihβ) (hmin ▸ ihf)
      iha ihres (T.base η₀ _ trivial)
  | @quotIota n Γ η l₁ l₂ α r β f h a _ _ _ _ _ _ _ _ _
      ihα ihr ihβ ihf ihh iha ihl ihra =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    rw [axMap_forallE, axMap_wk] at ihf
    rw [axMap_quotLift, axMap_quotMk, unstepFamAxHead_base] at ihl ⊢
    rw [axMap_app] at ihra ⊢
    exact DefeqR.quotIota ihα (axInst_quotRelType T α ▸ ihr) ihβ ihf
      (axInst_quotCompatType T η₀ l₂ α r β f ▸ ihh) iha ihl ihra (T.base η₀ _ trivial)

theorem axInst_typeEq (T : AxInst E₀ A E₁ pre K₁)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n}
    {t₁ t₂ : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n}
    (h : (axEnv E₀ A)[Γ] ⊢ t₁ ≡ t₂ typ) :
    TypeEqR E₁ K₁ (axMapCtx pre.sigs T.term Γ) (axMap pre.sigs T.term t₁) (axMap pre.sigs T.term t₂) := by
  induction h with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u, axInst_sound T hd⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact .tail ih ⟨u, axInst_sound T hd⟩

theorem axInst_teleWF (T : AxInst E₀ A E₁ pre K₁)
    {ℓ a b : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 a}
    {Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b}
    (h : TeleWF (axEnv E₀ A) P Γ Δ) :
    TeleWFR E₁ K₁ P (axMapCtx pre.sigs T.term Γ) (axMapCtx pre.sigs T.term Δ) := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    refine .snoc ih ⟨u, hPu, ?_⟩
    have h1 := axInst_sound T hty
    rw [axMapCtx_append] at h1
    exact h1

end Sound

/-! ### 5. General rule-set telescope helpers -/

theorem ctx_lam_typed_R {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n m : Nat}
    {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m} {body ret : Expr ζ ℓ m} {l : Level ℓ}
    (hΔ : TeleWFR E K (fun _ => True) Γ Δ)
    (hret : E[Γ ++ Δ] ⊢[K] ret : .sort l)
    (hbody : E[Γ ++ Δ] ⊢[K] body : ret) :
    E[Γ] ⊢[K] Δ.lam body : Δ.pi ret := by
  induction Δ generalizing l with
  | nil => exact hbody
  | snoc Δ t ih =>
    have .snoc hΔ' ⟨u, _, ht⟩ := hΔ
    have hlam : E[Γ ++ Δ] ⊢[K] .lam t body : .forallE t ret :=
      .lamDF ht hret hret hbody hbody
    have hpi : E[Γ ++ Δ] ⊢[K] .forallE t ret : .sort (.imax u l) :=
      .forallEDF ht hret hret
    exact ih hΔ' hpi hlam

theorem typeEqR_retype {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {e₁ e₂ A B : Expr ζ ℓ n}
    (hAB : TypeEqR E K Γ A B) (he : E[Γ] ⊢[K] e₁ ≡ e₂ : A) :
    E[Γ] ⊢[K] e₁ ≡ e₂ : B := by
  induction hAB with
  | single d => obtain ⟨_, hd⟩ := d; exact .defeqDF hd he
  | tail _ d ih => obtain ⟨_, hd⟩ := d; exact .defeqDF hd ih

theorem typeEqR_symm {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n}
    (hAB : TypeEqR E K Γ A B) : TypeEqR E K Γ B A := by
  induction hAB with
  | single d => obtain ⟨u, hd⟩ := d; exact .single ⟨u, hd.symm⟩
  | tail _ d ih => obtain ⟨u, hd⟩ := d; exact Relation.TransGen.trans (.single ⟨u, hd.symm⟩) ih

theorem typeEqR_trans {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {A B C : Expr ζ ℓ n}
    (hAB : TypeEqR E K Γ A B) (hBC : TypeEqR E K Γ B C) : TypeEqR E K Γ A C :=
  Relation.TransGen.trans hAB hBC

theorem typeEqR_right_isType {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n}
    (hAB : TypeEqR E K Γ A B) : ∃ u, E[Γ] ⊢[K] B : .sort u := by
  cases hAB with
  | single d => obtain ⟨u, hd⟩ := d; exact ⟨u, hd.right⟩
  | tail _ d => obtain ⟨u, hd⟩ := d; exact ⟨u, hd.right⟩

theorem typeEqR_left_isType {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} {A B : Expr ζ ℓ n}
    (hAB : TypeEqR E K Γ A B) : ∃ u, E[Γ] ⊢[K] A : .sort u :=
  typeEqR_right_isType (typeEqR_symm hAB)

theorem typeEqR_forallE {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {A₁ A₂ : Expr ζ ℓ n} {B₁ B₂ : Expr ζ ℓ (n + 1)}
    (hA : TypeEqR E K Γ A₁ A₂) (hB : TypeEqR E K (Γ.snoc A₁) B₁ B₂) :
    TypeEqR E K Γ (.forallE A₁ B₁) (.forallE A₂ B₂) := by
  have hDom : ∀ {X Y : Expr ζ ℓ n},
      TypeEqR E K Γ X Y → (∃ u, E[Γ.snoc X] ⊢[K] B₁ : .sort u) →
      TypeEqR E K Γ (.forallE X B₁) (.forallE Y B₁) := by
    intro X Y hXY hBX
    induction hXY with
    | single d =>
      obtain ⟨uX, hd⟩ := d; obtain ⟨uB, hB1⟩ := hBX
      exact .single ⟨Level.imax uX uB, .forallEDF hd hB1 (DefeqR.snocConv hd hB1)⟩
    | @tail M N hXM d ih =>
      obtain ⟨uM, hd⟩ := d; obtain ⟨uB, hB1⟩ := hBX
      have hBM : E[Γ.snoc M] ⊢[K] B₁ : .sort uB := by
        clear ih hd
        induction hXM with
        | single d0 => obtain ⟨_, hd0⟩ := d0; exact DefeqR.snocConv hd0 hB1
        | tail _ d0 ih0 => obtain ⟨_, hd0⟩ := d0; exact DefeqR.snocConv hd0 ih0
      exact .tail ih ⟨Level.imax uM uB, .forallEDF hd hBM (DefeqR.snocConv hd hBM)⟩
  have hCod : ∀ {P Q : Expr ζ ℓ (n + 1)},
      TypeEqR E K (Γ.snoc A₂) P Q → TypeEqR E K Γ (.forallE A₂ P) (.forallE A₂ Q) := by
    intro P Q hPQ
    obtain ⟨uA, hA2⟩ := typeEqR_right_isType hA
    induction hPQ with
    | single d => obtain ⟨uB, hd⟩ := d; exact .single ⟨Level.imax uA uB, .forallEDF hA2 hd hd⟩
    | tail _ d ih => obtain ⟨uB, hd⟩ := d; exact .tail ih ⟨Level.imax uA uB, .forallEDF hA2 hd hd⟩
  have hstep1 : ∀ {X Y : Expr ζ ℓ n} {u : Level ℓ}, E[Γ] ⊢[K] X ≡ Y : .sort u →
      ∀ {C₁ C₂}, TypeEqR E K (Γ.snoc X) C₁ C₂ → TypeEqR E K (Γ.snoc Y) C₁ C₂ := by
    intro X Y u hXY C₁ C₂ hC
    induction hC with
    | single d => obtain ⟨w, hd⟩ := d; exact .single ⟨w, DefeqR.snocConv hXY hd⟩
    | tail _ d ih => obtain ⟨w, hd⟩ := d; exact .tail ih ⟨w, DefeqR.snocConv hXY hd⟩
  have hB_in_A2 : TypeEqR E K (Γ.snoc A₂) B₁ B₂ := by
    clear hCod hDom
    induction hA with
    | single d => obtain ⟨_, hd⟩ := d; exact hstep1 hd hB
    | tail _ d ih => obtain ⟨_, hd⟩ := d; exact hstep1 hd ih
  exact typeEqR_trans (hDom hA (typeEqR_left_isType hB)) (hCod hB_in_A2)

theorem typeEqR_pi_body {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n m : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n m}
    (hΔ : TeleWFR E K (fun _ => True) Γ Δ) :
    ∀ {b₁ b₂ : Expr ζ ℓ m},
      TypeEqR E K (Γ ++ Δ) b₁ b₂ → TypeEqR E K Γ (Δ.pi b₁) (Δ.pi b₂) := by
  induction hΔ with
  | nil => intro _ _ hb; exact hb
  | snoc _ ht ih =>
    intro b₁ b₂ hb
    obtain ⟨u, _, hty⟩ := ht
    exact ih (typeEqR_forallE (.single ⟨u, hty⟩) hb)

/-! ### 6. Instance 1: Congruence of axiom types -/

/-- Instance 1: if `A j ≡ A' j` at `.sort (u j)` in `E₀`, every judgment of `axEnv E₀ A` is
identical as a judgment of `axEnv E₀ A'`. -/
def axInstCongr {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}
    {A A' : Fin k → Expr ζ₀ ℓ₀ 0} {u : Fin k → Level ℓ₀}
    (hconv : ∀ j, E₀[.nil] ⊢ A j ≡ A' j : .sort (u j)) :
    AxInst E₀ A (axEnv E₀ A') (axEnvPrefix E₀ A' k (Nat.le_refl k)) .all where
  term j {_} ls := .const (famAxHeadOf ζ₀ ℓ₀ k j) ls
  term_instL _ {_ _} _ _ := Expr.inst_const _ _ _
  term_typed j {ℓ} ls := by
    have hpre := axEnvPrefix_sigs E₀ A' k (Nat.le_refl k)
    have hmap := Defeq.map (axEnvPrefix E₀ A' k (Nat.le_refl k)) (hconv j)
    have hinst := hmap.instLevel ls
    have hct := axEnvAux_get_fam E₀ A' k (Nat.le_refl k) j
    have hwk0 : ∀ e : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ 0, e.wkClosed (n := 0) = e := fun e => by
      rw [Expr.wkClosed_eq_rename]
      have hid : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun v => v.elim0
      rw [hid, Expr.rename_id]
    have hA'ty : (axEnv E₀ A')[.nil] ⊢
        ((axEnv E₀ A').get (famAxHeadOf ζ₀ ℓ₀ k j)).constType{ls}.wkClosed : .sort (u j){ls} := by
      rw [hct, hwk0]
      simpa [hpre] using hinst.right
    have hc : (axEnv E₀ A')[.nil] ⊢
        .const (famAxHeadOf ζ₀ ℓ₀ k j) ls :
        ((axEnv E₀ A').get (famAxHeadOf ζ₀ ℓ₀ k j)).constType{ls}.wkClosed :=
      DefeqR.constDF hA'ty trivial
    rw [hct, hwk0] at hc
    have hc' : (axEnv E₀ A')[.nil] ⊢ .const (famAxHeadOf ζ₀ ℓ₀ k j) ls :
        ((A' j).map (axEnvPrefix E₀ A' k (Nat.le_refl k)).sigs){ls} := by
      simpa [hpre] using hc
    exact DefeqR.defeqDF (by simpa using hinst.symm) hc'
  base := HeadRuleSet.MapsTo.all_right _ _

theorem axEnv_congr {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}
    {A A' : Fin k → Expr ζ₀ ℓ₀ 0} {u : Fin k → Level ℓ₀}
    (hconv : ∀ j, E₀[.nil] ⊢ A j ≡ A' j : .sort (u j))
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n}
    {e₁ e₂ t : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n}
    (h : (axEnv E₀ A)[Γ] ⊢ e₁ ≡ e₂ : t) :
    (axEnv E₀ A')[Γ] ⊢ e₁ ≡ e₂ : t := by
  have hs := axInst_sound (axInstCongr hconv) h
  have hpre : (axEnvPrefix E₀ A' k (Nat.le_refl k)).sigs = famAxPrefix ζ₀ ℓ₀ k :=
    axEnvPrefix_sigs E₀ A' k (Nat.le_refl k)
  simpa only [axInstCongr, hpre, axMap_id, axMapCtx_id] using hs

theorem axEnv_typeEq_congr {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}
    {A A' : Fin k → Expr ζ₀ ℓ₀ 0} {u : Fin k → Level ℓ₀}
    (hconv : ∀ j, E₀[.nil] ⊢ A j ≡ A' j : .sort (u j))
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 n}
    {t₁ t₂ : Expr (famAxSigs ζ₀ ℓ₀ k) ℓ n}
    (h : (axEnv E₀ A)[Γ] ⊢ t₁ ≡ t₂ typ) :
    (axEnv E₀ A')[Γ] ⊢ t₁ ≡ t₂ typ := by
  have hs := axInst_typeEq (axInstCongr hconv) h
  have hpre : (axEnvPrefix E₀ A' k (Nat.le_refl k)).sigs = famAxPrefix ζ₀ ℓ₀ k :=
    axEnvPrefix_sigs E₀ A' k (Nat.le_refl k)
  simpa only [axInstCongr, hpre, axMap_id, axMapCtx_id] using hs

theorem axEnv_teleWF_congr {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ k : Nat}
    {A A' : Fin k → Expr ζ₀ ℓ₀ 0} {u : Fin k → Level ℓ₀}
    (hconv : ∀ j, E₀[.nil] ⊢ A j ≡ A' j : .sort (u j))
    {ℓ a b : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ 0 a} {Δ : Ctx (famAxSigs ζ₀ ℓ₀ k) ℓ a b}
    (h : TeleWF (axEnv E₀ A) P Γ Δ) :
    TeleWF (axEnv E₀ A') P Γ Δ := by
  have hs := axInst_teleWF (axInstCongr hconv) h
  have hpre : (axEnvPrefix E₀ A' k (Nat.le_refl k)).sigs = famAxPrefix ζ₀ ℓ₀ k :=
    axEnvPrefix_sigs E₀ A' k (Nat.le_refl k)
  simpa only [axInstCongr, hpre, axMapCtx_id] using hs

/-! ### 7. Instance 2: Collapse into `E₀` and R1 Conservativity -/

private theorem expr_map_refl {ζ : Sigs} {ℓ n : Nat} (e : Expr ζ ℓ n) :
    e.map Sigs.Prefix.refl = e := by
  exact (Expr.functor ℓ n).map_id_apply ζ e

private theorem ctx_map_refl {ζ : Sigs} {ℓ a b : Nat} (Γ : Ctx ζ ℓ a b) :
    Ctx.map Sigs.Prefix.refl Γ = Γ := by
  induction Γ with
  | nil => rfl
  | snoc Γ t ih =>
    change (Ctx.map Sigs.Prefix.refl Γ).snoc (t.map Sigs.Prefix.refl) = Γ.snoc t
    rw [ih, expr_map_refl]

/-- Instance 2: send every family axiom `j` of type `(params ++ indices j).pi (.sort level)` to
the constant function into `PUnit.type ηPU level` over `params ++ indices j`. -/
def axInstCollapse {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ np k : Nat}
    {params : Ctx ζ₀ ℓ₀ 0 np} {nidx : Fin k → Nat}
    {indices : (j : Fin k) → Ctx ζ₀ ℓ₀ np (np + nidx j)} {level : Level ℓ₀}
    (ηPU : Head ζ₀ (.inductive PUnit.sig)) (hPU : (E₀.get ηPU).block = PUnit.block)
    (hp : TeleWF E₀ (fun _ => True) .nil params)
    (hi : ∀ j, TeleWF E₀ (fun _ => True) params (indices j)) :
    AxInst E₀ (fun j => (params ++ indices j).pi (.sort level)) E₀ Env.Prefix.refl .all where
  term j {_} ls := ((params ++ indices j){ls}).lam (PUnit.type ηPU level{ls})
  term_instL j {_ _} ls ls' := by
    rw [Ctx.lam_instL, PUnit.type_instL, Ctx.instL_instL, Level.inst_inst]
  term_typed j {ℓ} ls := by
    have harg0 : TeleWF E₀ (fun _ => True) .nil (params ++ indices j) :=
      hp.append (by simpa using hi j)
    have harg : TeleWF E₀ (fun _ => True) .nil ((params ++ indices j){ls}) := by
      simpa using harg0.instLevel (Q := fun _ => True) ls (fun _ => trivial)
    have hlam : E₀[.nil] ⊢
        ((params ++ indices j){ls}).lam (PUnit.type ηPU level{ls}) :
        ((params ++ indices j){ls}).pi (.sort level{ls}) :=
      ctx_lam_typed_R harg .sortDF (PUnit.type_typed hPU level{ls})
    have hmapId : ∀ e : Expr ζ₀ ℓ₀ 0, e.map (Env.Prefix.refl (E := E₀)).sigs = e := fun e =>
      expr_map_refl e
    rw [hmapId, Ctx.pi_instL]
    simpa [Expr.inst_sort] using hlam
  base := HeadRuleSet.MapsTo.all_right _ _

/-- **R1 (conservativity):** `axEnv` proves nothing new about predecessor expressions. -/
theorem axEnv_conservative {ζ₀ : Sigs} {E₀ : Env ζ₀} {ℓ₀ np k : Nat}
    {params : Ctx ζ₀ ℓ₀ 0 np} {nidx : Fin k → Nat}
    {indices : (j : Fin k) → Ctx ζ₀ ℓ₀ np (np + nidx j)} {level : Level ℓ₀}
    {A : Fin k → Expr ζ₀ ℓ₀ 0} {uA : Fin k → Level ℓ₀}
    (ηPU : Head ζ₀ (.inductive PUnit.sig)) (hPU : (E₀.get ηPU).block = PUnit.block)
    (hp : TeleWF E₀ (fun _ => True) .nil params)
    (hi : ∀ j, TeleWF E₀ (fun _ => True) params (indices j))
    (hconv : ∀ j, E₀[.nil] ⊢ A j ≡ (params ++ indices j).pi (.sort level) : .sort (uA j))
    {ℓ n : Nat} {Γ : Ctx ζ₀ ℓ 0 n} {e₁ e₂ t : Expr ζ₀ ℓ n}
    (h : (axEnv E₀ A)[Γ.map (famAxPrefix ζ₀ ℓ₀ k)] ⊢
      e₁.map (famAxPrefix ζ₀ ℓ₀ k) ≡ e₂.map (famAxPrefix ζ₀ ℓ₀ k) : t.map (famAxPrefix ζ₀ ℓ₀ k)) :
    E₀[Γ] ⊢ e₁ ≡ e₂ : t := by
  have h1 := axEnv_congr hconv h
  have h2 := axInst_sound (axInstCollapse ηPU hPU hp hi) h1
  rw [axMapCtx_of_prefix, axMap_of_prefix, axMap_of_prefix, axMap_of_prefix] at h2
  have hpre : (Env.Prefix.refl (E := E₀)).sigs = Sigs.Prefix.refl := rfl
  rw [hpre, expr_map_refl, expr_map_refl, expr_map_refl, ctx_map_refl] at h2
  exact h2

end Model
