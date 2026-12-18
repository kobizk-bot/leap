module

public import Metalean.Checker.Value.NoRecSound
public import Metalean.Checker.Value.PartialHead
import Metalean.Typing.Map
import Metalean.Typing.InstLevel

@[expose] public section

/-!
# Family-Only Axiom World → `DefeqNoRec` Bridge (`FamAxBridge`)

During inductive-block checking (`kernel/src/inductive.rs`), constructors and nested-container
parameters are checked after the `m` primary type formers `T_0, ..., T_{m-1}` have been declared
(with no constructors, recursors, ι/K reductions, projections, or structure-η on the new block).

This module formalizes that staged family-only axiom extension:
- `famAxSigs ζ₀ ℓ₀ k` and `famAxEnv E₀ params indices level`: extends a well-formed environment
  `E₀` with `k ≤ nsorts` opaque axioms `T_s : Π params, Π (indices s), Sort level`.
- `substFamAxM`: structural translation from `famAxSigs ζ₀ ι.nlevels ι.nsorts` into
  `ζ₀.snoc (.inductive ι)`, sending every predecessor head `η₀` to `.there η₀` and every family
  axiom `s` at levels `ls` to `(indHeadSpec (E₀.snoc (.inductive I)) .here s ls).term.wkClosed`.
- `famAx_to_noRec`: every `Defeq` derivation in `famAxEnv` translates directly into
  `DefeqNoRec E₀ I` (for any `I : Inductive ζ₀ ι` with matching header `(params, indices, level)`),
  plus `TypeEqNoRec` and `TeleWFNoRec` corollaries.
- `famIndTerm_apps_defeqNoRec` and `CtxEquivNoRec` / `TeleEquivNoRec` transport: β-saturates
  applied family-axiom terms `(famIndTerm E₀ I s ls).wkClosed.apps (Fin.append ps is)` to bare
  `.ind .here s ls ps is` in `DefeqNoRec E₀ I` and transports `DefeqNoRec` / `TypeEqNoRec` /
  `TeleWFNoRec` across `TypeEqNoRec`-equivalent contexts and telescopes.
-/

set_option autoImplicit false

open CategoryTheory Metalean Metalean.Checker.Value

namespace Layered.Check

/-! ### 1. Family-Only Axiom Extension `famAxSigs` & `famAxEnv` -/

/-- Signature extending `ζ₀` with `k` opaque axioms of universe arity `ℓ₀`. -/
def famAxSigs (ζ₀ : Sigs) (ℓ₀ : Nat) : Nat → Sigs
  | 0 => ζ₀
  | k + 1 => (famAxSigs ζ₀ ℓ₀ k).snoc (.const .axiom ℓ₀)

/-- Signature inclusion `ζ₀ ⟶ famAxSigs ζ₀ ℓ₀ k`. -/
def famAxPrefix (ζ₀ : Sigs) (ℓ₀ : Nat) : (k : Nat) → (ζ₀ ⟶ famAxSigs ζ₀ ℓ₀ k)
  | 0 => .refl
  | k + 1 => .step (famAxPrefix ζ₀ ℓ₀ k)

/-- The `j`-th family axiom head (`j < k`) inside `famAxSigs ζ₀ ℓ₀ k`. -/
def famAxHeadOf (ζ₀ : Sigs) (ℓ₀ : Nat) : (k : Nat) → Fin k → Head (famAxSigs ζ₀ ℓ₀ k) (.const .axiom ℓ₀)
  | 0, j => j.elim0
  | k + 1, j =>
    if h : j.val = k then .here
    else .there (famAxHeadOf ζ₀ ℓ₀ k ⟨j.val, by omega⟩)

/-- Classification of any head in `famAxSigs ζ₀ ℓ₀ k` into either a predecessor head in `ζ₀` or one
of the `k` family axioms `Fin k`. -/
inductive FamAxHead (ζ₀ : Sigs) (ℓ₀ : Nat) :
    (k : Nat) → {sig : Sig} → Head (famAxSigs ζ₀ ℓ₀ k) sig → Type where
  | base {k : Nat} {sig : Sig} (η : Head ζ₀ sig) :
      FamAxHead ζ₀ ℓ₀ k (η.map (famAxPrefix ζ₀ ℓ₀ k))
  | fam {k : Nat} (s : Fin k) :
      FamAxHead ζ₀ ℓ₀ k (famAxHeadOf ζ₀ ℓ₀ k s)

/-- Classify any head in `famAxSigs ζ₀ ℓ₀ k`. -/
def classifyFamAxHead (ζ₀ : Sigs) (ℓ₀ : Nat) :
    (k : Nat) → {sig : Sig} → (η : Head (famAxSigs ζ₀ ℓ₀ k) sig) → FamAxHead ζ₀ ℓ₀ k η
  | 0, _, η => .base η
  | k + 1, _, η =>
    match η with
    | .here =>
      have h : famAxHeadOf ζ₀ ℓ₀ (k + 1) ⟨k, Nat.lt_succ_self k⟩ = .here := by
        simp only [famAxHeadOf, ↓reduceDIte]; rfl
      h ▸ .fam ⟨k, Nat.lt_succ_self k⟩
    | .there η' =>
      match classifyFamAxHead ζ₀ ℓ₀ k η' with
      | .base η₀ => .base η₀
      | .fam s =>
        have h : (famAxHeadOf ζ₀ ℓ₀ k s).there =
            famAxHeadOf ζ₀ ℓ₀ (k + 1) ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ := by
          have hne : s.val ≠ k := Nat.ne_of_lt s.isLt
          simp only [famAxHeadOf, hne, ↓reduceDIte]
        h ▸ .fam ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩

/-- For any signature other than `.const .axiom ℓ₀`, every head in `famAxSigs ζ₀ ℓ₀ k` comes from
a predecessor head in `ζ₀`. -/
def unstepFamAxHead {ζ₀ : Sigs} {ℓ₀ k : Nat} {sig : Sig}
    (hne : sig ≠ .const .axiom ℓ₀) (η : Head (famAxSigs ζ₀ ℓ₀ k) sig) :
    { η₀ : Head ζ₀ sig // η = η₀.map (famAxPrefix ζ₀ ℓ₀ k) } :=
  match classifyFamAxHead ζ₀ ℓ₀ k η with
  | .base η₀ => ⟨η₀, rfl⟩
  | .fam _ => (hne rfl).elim

/-- Closed Pi-type of family `s` in `ζ₀`: `Π params, Π (indices s), Sort level`. -/
def famFormerType {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (params : Ctx ζ₀ ℓ₀ 0 np) (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) (s : Fin nsorts) : Expr ζ₀ ℓ₀ 0 :=
  (params ++ indices s).pi (.sort level)

/-- Environment extending `E₀` with the first `k ≤ nsorts` family axioms `T_0, ..., T_{k-1}`. -/
def famAxEnvAux {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) : (k : Nat) → (hk : k ≤ nsorts) → Env (famAxSigs ζ₀ ℓ₀ k)
  | 0, _ => E₀
  | k + 1, hk =>
    (famAxEnvAux E₀ params indices level k (Nat.le_of_succ_le hk)).snoc
      (.axiom ((famFormerType params indices level ⟨k, hk⟩).map (famAxPrefix ζ₀ ℓ₀ k)))

/-- Environment prefix `E₀.as ⟶ (famAxEnvAux E₀ ... k hk).as`. -/
def famAxEnvPrefix {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) : (k : Nat) → (hk : k ≤ nsorts) →
    (E₀.as ⟶ (famAxEnvAux E₀ params indices level k hk).as)
  | 0, _ => .refl
  | k + 1, hk => .step (famAxEnvPrefix E₀ params indices level k (Nat.le_of_succ_le hk))

theorem famAxEnvPrefix_sigs {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) (k : Nat) (hk : k ≤ nsorts) :
    (famAxEnvPrefix E₀ params indices level k hk).sigs = famAxPrefix ζ₀ ℓ₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Sigs.Prefix.step (ih (Nat.le_of_succ_le hk))

/-- Full family-only axiom environment extending `E₀` with all `nsorts` primary type formers. -/
abbrev famAxEnv {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) : Env (famAxSigs ζ₀ ℓ₀ nsorts) :=
  famAxEnvAux E₀ params indices level nsorts (Nat.le_refl nsorts)

/-- Looking up a predecessor head in `famAxEnvAux` returns its lifted `E₀` entry. -/
theorem famAxEnvAux_get_base {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) (k : Nat) (hk : k ≤ nsorts) {sig : Sig} (η₀ : Head ζ₀ sig) :
    (famAxEnvAux E₀ params indices level k hk).get (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) =
      (E₀.get η₀).map (famAxPrefix ζ₀ ℓ₀ k) := by
  have h := Env.get_map (famAxEnvPrefix E₀ params indices level k hk) η₀
  rwa [famAxEnvPrefix_sigs] at h

/-- Looking up family axiom `s` in `famAxEnvAux` returns its lifted `famFormerType`. -/
theorem famAxEnvAux_get_fam {ζ₀ : Sigs} {ℓ₀ np nsorts : Nat} {ni : Fin nsorts → Nat}
    (E₀ : Env ζ₀) (params : Ctx ζ₀ ℓ₀ 0 np)
    (indices : (s : Fin nsorts) → Ctx ζ₀ ℓ₀ np (np + ni s))
    (level : Level ℓ₀) :
    ∀ (k : Nat) (hk : k ≤ nsorts) (s : Fin k),
      ((famAxEnvAux E₀ params indices level k hk).get (famAxHeadOf ζ₀ ℓ₀ k s)).constType =
        (famFormerType params indices level ⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩).map
          (famAxPrefix ζ₀ ℓ₀ k)
  | 0, _, s => s.elim0
  | k + 1, hk, s => by
    by_cases heq : s.val = k
    · have hhead : famAxHeadOf ζ₀ ℓ₀ (k + 1) s = .here := by
        simp only [famAxHeadOf, heq, ↓reduceDIte]; rfl
      rw [hhead]
      have hseq : (⟨s.val, Nat.lt_of_lt_of_le s.isLt hk⟩ : Fin nsorts) = ⟨k, hk⟩ := Fin.ext heq
      rw [hseq]
      change ((famFormerType params indices level ⟨k, hk⟩).map (famAxPrefix ζ₀ ℓ₀ k)).map
        (.step .refl) = _
      simp only [Expr.map_eq_mapHead, Expr.mapHead_comp]
      rw [← Sigs.Prefix.toHeadRen_comp]
      rfl
    · have hlt : s.val < k := by omega
      have hhead : famAxHeadOf ζ₀ ℓ₀ (k + 1) s =
          .there (famAxHeadOf ζ₀ ℓ₀ k ⟨s.val, hlt⟩) := by
        simp only [famAxHeadOf, heq, ↓reduceDIte]; rfl
      rw [hhead]
      change (((famAxEnvAux E₀ params indices level k (Nat.le_of_succ_le hk)).get
        (famAxHeadOf ζ₀ ℓ₀ k ⟨s.val, hlt⟩)).map (.step .refl)).constType = _
      have hct : ∀ {ζ₁ ζ₂ : Sigs} {pre : ζ₁ ⟶ ζ₂} {e : Entry ζ₁ (.const .axiom ℓ₀)},
          (e.map pre).constType = e.constType.map pre := by
        intro _ _ _ e; cases e; rfl
      rw [hct, famAxEnvAux_get_fam E₀ params indices level k (Nat.le_of_succ_le hk) ⟨s.val, hlt⟩]
      simp only [Expr.map_eq_mapHead, Expr.mapHead_comp]
      rw [← Sigs.Prefix.toHeadRen_comp]
      rfl

/-! ### 2. Structural Translation `substFamAxM` (`famAxSigs → ζ₀.snoc (.inductive ι)`) -/

/-- Closed `indHeadSpec` term for sort `s` of `I` at levels `ls`, in `ζ₀.snoc (.inductive ι)`. -/
def famIndTerm {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ : Nat} (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) :
    Expr (ζ₀.snoc (.inductive ι)) ℓ 0 :=
  (indHeadSpec (E₀.snoc (.inductive I)) .here s ls).term

theorem famIndTerm_instL {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ₁ ℓ₂ : Nat} (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ₁)
    (ls' : Param ℓ₁ → Level ℓ₂) :
    (famIndTerm E₀ I s ls){ls'} = famIndTerm E₀ I s (fun j => (ls j){ls'}) := by
  unfold famIndTerm
  rw [← HeadSpec.term_instL]
  congr 1
  unfold HeadSpec.instL indHeadSpec
  simp only [Ctx.instL_instL, Expr.inst_ind, Expr.inst_sort, Level.inst_inst]
  congr 1

/-- Structural mapping of `k` family axioms (`Fin k`) into closed expressions in
`ζ₀.snoc (.inductive ι)` commuting with universe instantiation. -/
structure FamMap {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (k : Nat) where
  nindices : Fin k → Nat
  indices : (j : Fin k) → Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + nindices j)
  term : (j : Fin k) → {ℓ : Nat} → (Fin ι.nlevels → Level ℓ) → Expr (ζ₀.snoc (.inductive ι)) ℓ 0
  term_instL : ∀ j {ℓ₁ ℓ₂} (ls : Fin ι.nlevels → Level ℓ₁) (ls' : Param ℓ₁ → Level ℓ₂),
    (term j ls){ls'} = term j (fun i => (ls i){ls'})

/-- The `k`-axiom family-only environment associated with `M : FamMap E₀ I k`. -/
abbrev FamMap.env {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat}
    (M : FamMap E₀ I k) : Env (famAxSigs ζ₀ ι.nlevels k) :=
  famAxEnv E₀ I.params M.indices I.level

/-- Typed family-axiom target extending `FamMap E₀ I k` with `DefeqNoRec` typing of every
family-axiom target term `term j ls`. Instantiated at `k = ι.nsorts` (`famTargetPrimary`) for
World 2 and at `k = ι.nsorts + ι.nnested` (`famTargetExtended`) for World 1 of nested checking. -/
structure FamTarget {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (k : Nat)
    extends FamMap E₀ I k where
  term_noRec_typed : ∀ j {ℓ n} (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (ls : Fin ι.nlevels → Level ℓ),
    DefeqNoRec E₀ I Γ (term j ls).wkClosed (term j ls).wkClosed
      (((I.params ++ indices j).pi (.sort I.level)).map (.step .refl)){ls}.wkClosed

/-- Primary `nsorts`-axiom structural map (`famIndTerm`). -/
def famMapPrimary {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) :
    FamMap E₀ I ι.nsorts where
  nindices := ι.nindices
  indices := I.indices
  term := fun s {_} ls => famIndTerm E₀ I s ls
  term_instL := fun s {_ _} ls ls' => famIndTerm_instL E₀ I s ls ls'

/-- Structural translation of expressions from `famAxSigs ζ₀ ι.nlevels k` into
`ζ₀.snoc (.inductive ι)`: predecessor heads lift via `.there`, and family axioms `s` map to
`(M.term s ls).wkClosed`. -/
def substFamAxM {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k) {ℓ : Nat} :
    {n : Nat} → Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n →
      Expr (ζ₀.snoc (.inductive ι)) ℓ n
  | _, .var v => .var v
  | _, .sort l => .sort l
  | _, .const (kind := kind) (nlevels := nl) η ls =>
    match classifyFamAxHead ζ₀ ι.nlevels k η with
    | .base η₀ => .const (.there η₀) ls
    | .fam s => (M.term s ls).wkClosed
  | _, .ind η s ls ps is =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .ind (.there η₀) s ls (fun p => substFamAxM M (ps p)) (fun i => substFamAxM M (is i))
  | _, .ctor η s c ls ps fds recFds =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .ctor (.there η₀) s c ls (fun p => substFamAxM M (ps p))
      (fun f => substFamAxM M (fds f)) (fun r => substFamAxM M (recFds r))
  | _, .recr η s ls l ps ms mins is maj =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .recr (.there η₀) s ls l (fun p => substFamAxM M (ps p))
      (fun t => substFamAxM M (ms t)) (fun t c => substFamAxM M (mins t c))
      (fun i => substFamAxM M (is i)) (substFamAxM M maj)
  | _, .quot η l α r =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quot (.there η₀) l (substFamAxM M α) (substFamAxM M r)
  | _, .quotMk η l α r a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotMk (.there η₀) l (substFamAxM M α) (substFamAxM M r) (substFamAxM M a)
  | _, .quotLift η l₁ l₂ α r β f h a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotLift (.there η₀) l₁ l₂ (substFamAxM M α) (substFamAxM M r)
      (substFamAxM M β) (substFamAxM M f) (substFamAxM M h) (substFamAxM M a)
  | _, .quotInd η l α r β f a =>
    let η₀ := (unstepFamAxHead (by intro h; cases h) η).1
    .quotInd (.there η₀) l (substFamAxM M α) (substFamAxM M r)
      (substFamAxM M β) (substFamAxM M f) (substFamAxM M a)
  | _, .app f a => .app (substFamAxM M f) (substFamAxM M a)
  | _, .lam t b => .lam (substFamAxM M t) (substFamAxM M b)
  | _, .forallE t b => .forallE (substFamAxM M t) (substFamAxM M b)
  | _, .letE t v b => .letE (substFamAxM M t) (substFamAxM M v) (substFamAxM M b)

@[local simp] private theorem substFamAxM_var {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    (v : Var n) :
    substFamAxM M (.var v : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .var v := rfl

@[local simp] private theorem substFamAxM_sort {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    (l : Level ℓ) :
    substFamAxM M (.sort l : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .sort l := rfl

@[local simp] private theorem substFamAxM_const {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    {kind : ConstKind} {nl : Nat}
    (η : Head (famAxSigs ζ₀ ι.nlevels k) (.const kind nl)) (ls : Fin nl → Level ℓ) :
    substFamAxM M (.const η ls : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      match classifyFamAxHead ζ₀ ι.nlevels k η with
      | .base η₀ => .const (.there η₀) ls
      | .fam s => (M.term s ls).wkClosed := rfl

@[local simp] private theorem substFamAxM_ind {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    {ι' : IndSig} (η : Head (famAxSigs ζ₀ ι.nlevels k) (.inductive ι'))
    (s : Fin ι'.nsorts) (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n)
    (is : Fin (ι'.nindices s) → Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    substFamAxM M (.ind η s ls ps is : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .ind (.there (unstepFamAxHead (by intro h; cases h) η).1) s ls
        (fun p => substFamAxM M (ps p)) (fun i => substFamAxM M (is i)) := rfl

@[local simp] private theorem substFamAxM_ctor {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    {ι' : IndSig} (η : Head (famAxSigs ζ₀ ι.nlevels k) (.inductive ι'))
    (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s)) (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n)
    (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n)
    (recFds : Fin (ι'.ctors s c).nrecFields → Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    substFamAxM M (.ctor η s c ls ps fds recFds : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .ctor (.there (unstepFamAxHead (by intro h; cases h) η).1) s c ls
        (fun p => substFamAxM M (ps p)) (fun f => substFamAxM M (fds f))
        (fun r => substFamAxM M (recFds r)) := rfl

@[local simp] private theorem substFamAxM_recr {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    {ι' : IndSig} (η : Head (famAxSigs ζ₀ ι.nlevels k) (.inductive ι'))
    (s : ι'.SortIdx) (ls : Fin ι'.nlevels → Level ℓ) (l : Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n)
    (ms : ι'.SortIdx → Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n)
    (mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n)
    (is : Fin (ι'.allNindices s) → Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n)
    (maj : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    substFamAxM M (.recr η s ls l ps ms mins is maj : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .recr (.there (unstepFamAxHead (by intro h; cases h) η).1) s ls l
        (fun p => substFamAxM M (ps p)) (fun t => substFamAxM M (ms t))
        (fun t c => substFamAxM M (mins t c)) (fun i => substFamAxM M (is i))
        (substFamAxM M maj) := rfl

@[local simp] private theorem substFamAxM_quot {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    (η : Head (famAxSigs ζ₀ ι.nlevels k) .quot) (l : Level ℓ)
    (α r : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    substFamAxM M (.quot η l α r : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .quot (.there (unstepFamAxHead (by intro h; cases h) η).1) l
        (substFamAxM M α) (substFamAxM M r) := rfl

@[local simp] private theorem substFamAxM_quotMk {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    (η : Head (famAxSigs ζ₀ ι.nlevels k) .quot) (l : Level ℓ)
    (α r a : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    substFamAxM M (.quotMk η l α r a : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .quotMk (.there (unstepFamAxHead (by intro h; cases h) η).1) l
        (substFamAxM M α) (substFamAxM M r) (substFamAxM M a) := rfl

@[local simp] private theorem substFamAxM_quotLift {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    (η : Head (famAxSigs ζ₀ ι.nlevels k) .quot) (l₁ l₂ : Level ℓ)
    (α r β f h a : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    substFamAxM M (.quotLift η l₁ l₂ α r β f h a : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .quotLift (.there (unstepFamAxHead (by intro h; cases h) η).1) l₁ l₂
        (substFamAxM M α) (substFamAxM M r) (substFamAxM M β) (substFamAxM M f) (substFamAxM M h) (substFamAxM M a) := rfl

@[local simp] private theorem substFamAxM_quotInd {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    (η : Head (famAxSigs ζ₀ ι.nlevels k) .quot) (l : Level ℓ)
    (α r β f a : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    substFamAxM M (.quotInd η l α r β f a : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .quotInd (.there (unstepFamAxHead (by intro h; cases h) η).1) l
        (substFamAxM M α) (substFamAxM M r) (substFamAxM M β) (substFamAxM M f) (substFamAxM M a) := rfl

@[local simp] private theorem substFamAxM_app {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    (f a : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    substFamAxM M (.app f a : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .app (substFamAxM M f) (substFamAxM M a) := rfl

@[local simp] private theorem substFamAxM_lam {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    (t : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) (b : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ (n + 1)) :
    substFamAxM M (.lam t b : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .lam (substFamAxM M t) (substFamAxM M b) := rfl

@[local simp] private theorem substFamAxM_forallE {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    (t : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) (b : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ (n + 1)) :
    substFamAxM M (.forallE t b : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .forallE (substFamAxM M t) (substFamAxM M b) := rfl

@[local simp] private theorem substFamAxM_letE {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {k ℓ n : Nat} (M : FamMap E₀ I k)
    (t v : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) (b : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ (n + 1)) :
    substFamAxM M (.letE t v b : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) =
      .letE (substFamAxM M t) (substFamAxM M v) (substFamAxM M b) := rfl

/-- Apply `substFamAxM` entry-by-entry across a telescope. -/
def substFamAxCtxM {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k) {ℓ : Nat} :
    {a b : Nat} → Ctx (famAxSigs ζ₀ ι.nlevels k) ℓ a b →
      Ctx (ζ₀.snoc (.inductive ι)) ℓ a b
  | _, _, .nil => .nil
  | _, _, .snoc Δ t => .snoc (substFamAxCtxM M Δ) (substFamAxM M t)

/-- `Head.map` along `famAxPrefix` is injective. -/
theorem head_map_famAxPrefix_inj {ζ₀ : Sigs} {ℓ₀ : Nat} :
    ∀ (k : Nat) {sig : Sig} {η₁ η₂ : Head ζ₀ sig},
      η₁.map (famAxPrefix ζ₀ ℓ₀ k) = η₂.map (famAxPrefix ζ₀ ℓ₀ k) → η₁ = η₂
  | 0, _, _, _, h => h
  | k + 1, _, _, _, h => head_map_famAxPrefix_inj k (Head.there.inj h)

/-- `classifyFamAxHead` on a lifted predecessor head returns `.base η₀`. -/
theorem classifyFamAxHead_base {ζ₀ : Sigs} {ℓ₀ : Nat} :
    ∀ (k : Nat) {sig : Sig} (η₀ : Head ζ₀ sig),
      classifyFamAxHead ζ₀ ℓ₀ k (η₀.map (famAxPrefix ζ₀ ℓ₀ k)) = .base η₀
  | 0, _, _ => rfl
  | k + 1, _, η₀ => by
    simp only [famAxPrefix, Head.map, classifyFamAxHead, classifyFamAxHead_base k η₀]
    rfl

/-- `unstepFamAxHead` on a lifted predecessor head recovers `η₀`. -/
theorem unstepFamAxHead_base {ζ₀ : Sigs} {ℓ₀ k : Nat} {sig : Sig}
    (hne : sig ≠ .const .axiom ℓ₀) (η₀ : Head ζ₀ sig) :
    (unstepFamAxHead hne (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).1 = η₀ := by
  have h := (unstepFamAxHead hne (η₀.map (famAxPrefix ζ₀ ℓ₀ k))).2
  exact (head_map_famAxPrefix_inj k h).symm

/-- `substFamAxM` commutes with variable renaming. -/
theorem substFamAxM_rename {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ m n : Nat} (r : Ren m n) :
    ∀ (e : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ m),
      (substFamAxM M e).rename r = substFamAxM M (e.rename r) := by
  intro e
  induction e generalizing n with
  | const η ls =>
    change (substFamAxM M (.const η ls)).rename r = substFamAxM M (.const η ls)
    simp only [substFamAxM_const]
    cases classifyFamAxHead ζ₀ ι.nlevels k η with
    | base η₀ => rfl
    | fam s => exact Expr.wkClosed_rename r (M.term s ls)
  | _ => simp [*]

@[simp] theorem substFamAxM_wkFrom {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ n : Nat} (cut : Nat) (e : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    substFamAxM M (e.wkFrom cut) = (substFamAxM M e).wkFrom cut :=
  (substFamAxM_rename M (Ren.wkFrom cut) e).symm

@[simp] theorem substFamAxM_wk {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ n : Nat} (e : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    substFamAxM M e.wk = (substFamAxM M e).wk :=
  substFamAxM_wkFrom M n e

theorem substFamAxM_apps {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {kf : Nat} (M : FamMap E₀ I kf)
    {ℓ n k : Nat} (f : Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (xs : Fin k → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n) :
    substFamAxM M (f.apps xs) = (substFamAxM M f).apps (fun j => substFamAxM M (xs j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Expr.apps, Fin.foldl_succ_last, substFamAxM_app]
    exact congrArg (fun g => Expr.app g (substFamAxM M (xs (Fin.last k))))
      (ih (fun i => xs i.castSucc))

private theorem famSubst_lift
    {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {k ℓ m n : Nat} (M : FamMap E₀ I k)
    (σ : Subst (famAxSigs ζ₀ ι.nlevels k) ℓ m n) :
    (fun v => substFamAxM M (σ.lift v)) = Subst.lift (fun v => substFamAxM M (σ v)) := by
  funext v
  cases v using Fin.lastCases with
  | last => simp only [Subst.lift_last, substFamAxM_var]
  | cast w => simp only [Subst.lift_castSucc, substFamAxM_wk]

/-- `substFamAxM` commutes with substitution. -/
theorem substFamAxM_subst {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ m n : Nat} (σ : Subst (famAxSigs ζ₀ ι.nlevels k) ℓ m n) :
    ∀ (e : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ m),
      (substFamAxM M e).subst (fun v => substFamAxM M (σ v)) = substFamAxM M (e.subst σ) := by
  intro e
  induction e generalizing n with
  | const η ls =>
    simp only [substFamAxM_const, Expr.subst_const]
    cases classifyFamAxHead ζ₀ ι.nlevels k η with
    | base η₀ => rfl
    | fam s => exact Expr.wkClosed_subst (M.term s ls) _
  | lam t b iht ihb =>
    simp only [substFamAxM_lam, Expr.subst_lam, iht, ← famSubst_lift M σ, ihb]
  | forallE t b iht ihb =>
    simp only [substFamAxM_forallE, Expr.subst_forallE, iht, ← famSubst_lift M σ, ihb]
  | letE t v b iht ihv ihb =>
    simp only [substFamAxM_letE, Expr.subst_letE, iht, ihv, ← famSubst_lift M σ, ihb]
  | _ => simp [*]

/-- `substFamAxM` commutes with single-variable instantiation `.inst`. -/
theorem substFamAxM_inst {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ n : Nat} (b : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ (n + 1))
    (a : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ n) :
    (substFamAxM M b).inst (substFamAxM M a) = substFamAxM M (b.inst a) := by
  unfold Expr.inst
  rw [← substFamAxM_subst]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | last => rw [Subst.extend_last, Subst.extend_last]
  | cast w => rw [Subst.extend_castSucc, Subst.extend_castSucc]; rfl

/-- `substFamAxM` commutes with universe-level instantiation. -/
theorem substFamAxM_instL {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ₁ ℓ₂ n : Nat} (ls' : Param ℓ₁ → Level ℓ₂) :
    ∀ (e : Expr (famAxSigs ζ₀ ι.nlevels k) ℓ₁ n),
      (substFamAxM M e){ls'} = substFamAxM M e{ls'} := by
  intro e
  induction e with
  | const η ls =>
    simp only [substFamAxM_const, Expr.inst_const]
    cases classifyFamAxHead ζ₀ ι.nlevels k η with
    | base η₀ => rfl
    | fam s =>
      change (M.term s ls).wkClosed{ls'} = (M.term s (fun j => (ls j){ls'})).wkClosed
      rw [Expr.instL_wkClosed, M.term_instL]
  | _ => simp [funext_iff, *]

private theorem substFamAxM_of_prefix_head {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ n : Nat} :
    ∀ (e : Expr ζ₀ ℓ n),
      substFamAxM M (e.mapHead (famAxPrefix ζ₀ ι.nlevels k).toHeadRen) =
        e.mapHead (Sigs.Prefix.step .refl).toHeadRen := by
  intro e
  induction e <;> simp [Expr.mapHead, Sigs.Prefix.toHeadRen_apply,
    classifyFamAxHead_base, unstepFamAxHead_base, *] <;> rfl

/-- On any predecessor expression lifted via `famAxPrefix`, `substFamAxM` is exact prefix lifting
`.map (.step .refl)`. -/
theorem substFamAxM_of_prefix {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ n : Nat} (e : Expr ζ₀ ℓ n) :
    substFamAxM M (e.map (famAxPrefix ζ₀ ι.nlevels k)) = e.map (.step .refl) := by
  simpa only [Expr.map_eq_mapHead] using substFamAxM_of_prefix_head M e

theorem substFamAxCtxM_of_prefix {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ a b : Nat} (Δ : Ctx ζ₀ ℓ a b) :
    substFamAxCtxM M (Δ.map (famAxPrefix ζ₀ ι.nlevels k)) = Δ.map (.step .refl) := by
  induction Δ with
  | nil => simp [Ctx.map, Tele.map, substFamAxCtxM]
  | snoc Δ t ih => simp [Ctx.map, Tele.map, substFamAxCtxM, ih, substFamAxM_of_prefix]

theorem substFamAxCtxM_append {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ a b c : Nat} (Γ : Ctx (famAxSigs ζ₀ ι.nlevels k) ℓ a b)
    (Δ : Ctx (famAxSigs ζ₀ ι.nlevels k) ℓ b c) :
    substFamAxCtxM M (Γ ++ Δ) = substFamAxCtxM M Γ ++ substFamAxCtxM M Δ := by
  induction Δ with
  | nil => simp [Tele.append_nil, substFamAxCtxM]
  | snoc Δ t ih => simp only [Tele.append_snoc, substFamAxCtxM, ih]

theorem substFamAxCtxM_get {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {k : Nat} (M : FamMap E₀ I k)
    {ℓ n : Nat} (Γ : Ctx (famAxSigs ζ₀ ι.nlevels k) ℓ 0 n) (v : Var n) :
    (substFamAxCtxM M Γ).get v = substFamAxM M (Γ.get v) := by
  induction Γ with
  | nil => exact v.elim0
  | snoc Γ t ih =>
    cases v using Fin.lastCases with
    | last =>
      simp only [substFamAxCtxM, Ctx.get_last, Expr.wk, Expr.wkFrom]
      exact substFamAxM_rename M (Ren.wkFrom _) t
    | cast w =>
      have hne : w.val ≠ _ := Nat.ne_of_lt w.isLt
      simp only [substFamAxCtxM, Ctx.get, Fin.val_castSucc, hne, ↓reduceDIte, Expr.wk, Expr.wkFrom]
      have hcast : w.castSucc.castLT (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.castSucc.isLt) hne) = w :=
        Fin.ext rfl
      rw [hcast, ih w, substFamAxM_rename]

/-- Backwards-compatible primary (`k = ι.nsorts`) expression translation. -/
abbrev substFamAx {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ n : Nat}
    (e : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n) : Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
  substFamAxM (famMapPrimary E₀ I) e

/-- Backwards-compatible primary (`k = ι.nsorts`) telescope translation. -/
abbrev substFamAxCtx {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ a b : Nat}
    (Δ : Ctx (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ a b) : Ctx (ζ₀.snoc (.inductive ι)) ℓ a b :=
  substFamAxCtxM (famMapPrimary E₀ I) Δ

theorem substFamAx_of_prefix {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} (e : Expr ζ₀ ℓ n) :
    substFamAx E₀ I (e.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = e.map (.step .refl) :=
  substFamAxM_of_prefix (famMapPrimary E₀ I) e

theorem substFamAxCtx_of_prefix {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ a b : Nat} (Δ : Ctx ζ₀ ℓ a b) :
    substFamAxCtx E₀ I (Δ.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts)) = Δ.map (.step .refl) :=
  substFamAxCtxM_of_prefix (famMapPrimary E₀ I) Δ

/-! ### 3. Typing `famIndTerm` in `DefeqNoRec E₀ I` -/

private theorem ctx_lam_typed_R {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {ℓ n m : Nat}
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

private theorem teleWF_map_noRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ a b : Nat} {P : Level ℓ → Prop} {Γ : Ctx ζ₀ ℓ 0 a} {Δ : Ctx ζ₀ ℓ a b}
    (h : TeleWF E₀ P Γ Δ) :
    TeleWFNoRec E₀ I P (Γ.map (.step .refl)) (Δ.map (.step .refl)) := by
  let pStep : ζ₀ ⟶ ζ₀.snoc (.inductive ι) := .step .refl
  induction h with
  | nil =>
    change TeleWFNoRec E₀ I P _ .nil
    exact .nil
  | @snoc _ Δ' A _ ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    change TeleWFNoRec E₀ I P _ ((Ctx.map pStep Δ').snoc (A.map pStep))
    refine .snoc ih ⟨u, hPu, ?_⟩
    have hm : DefeqNoRec E₀ I (Ctx.map pStep (Γ ++ Δ')) (A.map pStep) (A.map pStep) (.sort u) :=
      DefeqR.map (K₂ := .noRec) (Env.Prefix.step (entry := .inductive I) .refl)
        (fun η k _ => by change HeadRuleSet.noRec.allow (.there η) k; trivial) hty
    simpa [Ctx.map_append] using hm

private theorem ctx_get_eq_entry_subst {ζ : Sigs} {ℓ n : Nat} (Γ : Ctx ζ ℓ 0 n) (v : Var n) :
    Ctx.get v Γ =
      (Γ.entry (Nat.zero_le v.val) v.isLt).subst (fun w : Fin v.val => .var ⟨w.val, by omega⟩) := by
  induction Γ with
  | nil => exact v.elim0
  | @snoc m Δ A ih =>
    cases v using Fin.lastCases with
    | last =>
      rw [Ctx.get_last, Ctx.entry_snoc_self, ← Expr.subst_wk]
      congr 1
    | cast y =>
      have hne : y.val ≠ m := Nat.ne_of_lt y.isLt
      have h1 : Ctx.get y.castSucc (Δ.snoc A) = (Ctx.get y Δ).wk := by simp [Ctx.get, hne]
      have h2 : Ctx.entry (Δ.snoc A) (Nat.zero_le y.castSucc.val) y.castSucc.isLt =
          Ctx.entry Δ (Nat.zero_le y.val) y.isLt := by
        simp [Ctx.entry, hne]
      rw [h1, h2, ih y, ← Expr.subst_wk, Expr.subst_subst]
      congr 1

private theorem ctxWF_noRec_get_sort {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : TeleWFNoRec E₀ I (fun _ => True) .nil Γ) (v : Var n) :
    ∃ u', DefeqNoRec E₀ I Γ (Γ.get v) (Γ.get v) (.sort u') := by
  induction Γ with
  | nil => exact v.elim0
  | @snoc k' Δ' A ihΔ =>
    have .snoc hΔ' ⟨uA, _, hA⟩ := hΓ
    rw [Tele.nil_append] at hA
    cases v using Fin.lastCases with
    | last => exact ⟨uA, by rw [Ctx.get_last]; exact hA.wk A⟩
    | cast y =>
      obtain ⟨uy, hy⟩ := ihΔ hΔ' y
      have hne' : y.val ≠ k' := Nat.ne_of_lt y.isLt
      have hget' : Ctx.get y.castSucc (Δ'.snoc A) = (Ctx.get y Δ').wk := by
        simp [Ctx.get, hne']
      exact ⟨uy, by rw [hget']; exact hy.wk A⟩

private theorem ctxWF_noRec_var {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (hΓ : TeleWFNoRec E₀ I (fun _ => True) .nil Γ) (v : Var n) :
    DefeqNoRec E₀ I Γ (.var v) (.var v) (Γ.get v) := by
  obtain ⟨_, hty⟩ := ctxWF_noRec_get_sort hΓ v
  exact .var hty

/-- `famIndTerm E₀ I s ls` is well-typed in `DefeqNoRec E₀ I` using only `TeleWF` of `I.params`
and `I.indices s` (no `InductiveBlockWF` or `EnvWF (E₀.snoc (.inductive I))` needed). -/
theorem famIndTerm_noRec_typed {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    {ℓ n : Nat} (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ) :
    DefeqNoRec E₀ I Γ (famIndTerm E₀ I s ls).wkClosed (famIndTerm E₀ I s ls).wkClosed
      (((I.params ++ I.indices s).pi (.sort I.level)).map (.step .refl)){ls}.wkClosed := by
  let pStep : ζ₀ ⟶ ζ₀.snoc (.inductive ι) := .step .refl
  have harg0 : TeleWF E₀ (fun _ => True) .nil (I.params ++ I.indices s) :=
    hp.append (by simpa using hi s)
  have harg : TeleWF E₀ (fun _ => True) .nil ((I.params ++ I.indices s){ls}) := by
    simpa using harg0.instLevel (Q := fun _ => True) ls (fun _ => trivial)
  have hargNoRec : TeleWFNoRec E₀ I (fun _ => True) .nil
      (((I.params ++ I.indices s){ls}).map pStep) := by
    simpa [Ctx.map] using teleWF_map_noRec (I := I) harg
  have hgetVar : ∀ (v : Var (ι.nparams + ι.nindices s)),
      DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
        (.var v) (.var v)
        ((((I.params ++ I.indices s){ls}).map pStep).get v) :=
    ctxWF_noRec_var hargNoRec
  have hps : ∀ p : Fin ι.nparams,
      DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
        (.var ⟨p.val, by omega⟩) (.var ⟨p.val, by omega⟩)
        (((E₀.snoc (.inductive I)).get .here).block.paramType ls
          (fun q => .var ⟨q.val, by omega⟩) p) := fun p => by
    have hv := hgetVar ⟨p.val, by omega⟩
    have hget : (((I.params ++ I.indices s){ls}).map pStep).get ⟨p.val, by omega⟩ =
        ((E₀.snoc (.inductive I)).get .here).block.paramType ls
          (fun q => .var ⟨q.val, by omega⟩) p := by
      rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL,
        Ctx.entry_append_left I.params (I.indices s) (Nat.zero_le _) p.isLt (by omega)]
      unfold Inductive.paramType
      change (((I.params.entry (Nat.zero_le _) p.isLt){ls}).map pStep).subst _ =
        (((I.params.map pStep).entry (Nat.zero_le _) p.isLt){ls}).subst _
      rw [← Ctx.entry_map, Expr.map_instL]
      rfl
    rwa [hget] at hv
  have his : ∀ i : Fin (ι.nindices s),
      DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
        (.var ⟨ι.nparams + i.val, by omega⟩) (.var ⟨ι.nparams + i.val, by omega⟩)
        (((E₀.snoc (.inductive I)).get .here).block.indexType ls s
          (fun q => .var ⟨q.val, by omega⟩)
          (fun j => .var ⟨ι.nparams + j.val, by omega⟩) i) := fun i => by
    have hv := hgetVar ⟨ι.nparams + i.val, by omega⟩
    have hget : (((I.params ++ I.indices s){ls}).map pStep).get ⟨ι.nparams + i.val, by omega⟩ =
        ((E₀.snoc (.inductive I)).get .here).block.indexType ls s
          (fun q => .var ⟨q.val, by omega⟩)
          (fun j => .var ⟨ι.nparams + j.val, by omega⟩) i := by
      rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL]
      dsimp only
      rw [Ctx.entry_append_right I.params (I.indices s) (Nat.zero_le _) (by omega) (by omega)]
      unfold Inductive.indexType
      rw [Ctx.proj_eq_entry]
      change ((((I.indices s).entry (by omega) (by omega)){ls}).map pStep).subst _ =
        ((((I.indices s).map pStep).entry (by omega) (by omega)){ls}).subst _
      rw [← Ctx.entry_map, Expr.map_instL]
      congr 1; funext v
      cases v using Fin.addCases with
      | left q => simp [Fin.append_left]
      | right j => simp [Fin.append_right]
    rwa [hget] at hv
  have hind : DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
      (.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩))
      (.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩))
      (.sort I.level{ls}) :=
    DefeqR.indDF (E := E₀.snoc (.inductive I)) (K := .noRec) hps his rfl
  have hclosed : DefeqNoRec E₀ I .nil (famIndTerm E₀ I s ls) (famIndTerm E₀ I s ls)
      ((((I.params ++ I.indices s){ls}).map pStep).pi (.sort I.level{ls})) := by
    have hlam := ctx_lam_typed_R (Γ := .nil) (Δ := ((I.params ++ I.indices s){ls}).map pStep)
      hargNoRec (.sortDF) (by simpa using hind)
    have htele : (((E₀.snoc (.inductive I)).get .here).block.argTele s){ls} =
        ((I.params ++ I.indices s){ls}).map pStep := by
      change ((I.map pStep).argTele s){ls} = _
      simp [Inductive.argTele, Inductive.map, Ctx.map_append, Ctx.map_instL]
    simpa [famIndTerm, HeadSpec.term, indHeadSpec, htele] using hlam
  have hpiEq : ((((I.params ++ I.indices s){ls}).map pStep).pi (.sort I.level{ls})) =
      (((I.params ++ I.indices s).pi (.sort I.level)).map pStep){ls} := by
    rw [Ctx.map_pi, Ctx.pi_instL]
    simp [Ctx.map_instL]
  rw [← hpiEq]
  exact hclosed.wkClosed (Γ := Γ)

/-! ### 4. Main Bridge Theorem: `famAxEnv` → `DefeqNoRec E₀ I` -/

private theorem substFamAxM_paramType {ζ₀ : Sigs} {ι ι' : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {kf : Nat} (M : FamMap E₀ I kf)
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n) (p : Fin ι'.nparams) :
    substFamAxM M (((M.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.paramType ls ps p) =
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.paramType ls
        (fun q => substFamAxM M (ps q)) p := by
  have hget := famAxEnvAux_get_base E₀ I.params M.indices I.level kf (Nat.le_refl _) η₀
  have hblk : ((M.env).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
      (E₀.get η₀).block.map (.step .refl) := by
    change ((E₀.get η₀).map (.step .refl)).block = _; cases E₀.get η₀; rfl
  rw [hblk, hblk1]
  unfold Inductive.paramType
  simp only [Inductive.map, ctx_entry_map, ← substFamAxM_subst, ← substFamAxM_instL, substFamAxM_of_prefix]

private theorem substFamAxM_allMotiveType {ζ₀ : Sigs} {ι ι' : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {kf : Nat} (M : FamMap E₀ I kf)
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (l : Level ℓ) (t : ι'.SortIdx) :
    substFamAxM M ((M.env).allMotiveType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps l t) =
      (E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls
        (fun q => substFamAxM M (ps q)) l t := by
  let hpreF := famAxEnvPrefix E₀ I.params M.indices I.level kf (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ι.nlevels kf :=
    famAxEnvPrefix_sigs E₀ I.params M.indices I.level kf (Nat.le_refl _)
  have h1 : (E₀.allMotiveType η₀ ls (fun p => .var p) l t).map (famAxPrefix ζ₀ ι.nlevels kf) =
      (M.env).allMotiveType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls (fun p => .var p) l t := by
    have hm := Env.allMotiveType_map hpreF η₀ ls (fun p => .var p) l t
    rw [hpreFsigs] at hm
    exact hm
  have h2 : (E₀.allMotiveType η₀ ls (fun p => .var p) l t).map (.step .refl) =
      (E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls (fun p => .var p) l t :=
    Env.allMotiveType_map (E₁ := E₀) (Env.Prefix.step (entry := .inductive I) .refl) η₀ ls (fun p => .var p) l t
  have hsubL : (M.env).allMotiveType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps l t =
      ((M.env).allMotiveType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls (fun p => .var p) l t).subst ps := by
    rw [Env.allMotiveType_subst]; rfl
  have hsubR : (E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls
        (fun q => substFamAxM M (ps q)) l t =
      ((E₀.snoc (.inductive I)).allMotiveType (.there η₀) ls (fun p => .var p) l t).subst
        (fun q => substFamAxM M (ps q)) := by
    rw [Env.allMotiveType_subst]; rfl
  rw [hsubL, ← h1, ← substFamAxM_subst, substFamAxM_of_prefix, h2, hsubR]

private theorem substFamAxM_allCaseFnType {ζ₀ : Sigs} {ι ι' : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {kf : Nat} (M : FamMap E₀ I kf)
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (ms : ι'.SortIdx → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (t : ι'.SortIdx) (c : Fin (ι'.allNctors t)) :
    substFamAxM M ((M.env).allCaseFnType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps ms t c) =
      (E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls
        (fun q => substFamAxM M (ps q)) (fun u => substFamAxM M (ms u)) t c := by
  let hpreF := famAxEnvPrefix E₀ I.params M.indices I.level kf (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ι.nlevels kf :=
    famAxEnvPrefix_sigs E₀ I.params M.indices I.level kf (Nat.le_refl _)
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ ι'.motivesEnd :=
    fun p => .var ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩
  let msV {ζ : Sigs} : ι'.SortIdx → Expr ζ ℓ ι'.motivesEnd := fun u =>
    match u with
    | .inl s' => .var ⟨ι'.nparams + s'.val, by dsimp [IndSig.motivesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.nparams + ι'.nsorts + a'.val, by dsimp [IndSig.motivesEnd]; omega⟩
  let sub1 : Subst (famAxSigs ζ₀ ι.nlevels kf) ℓ ι'.motivesEnd n := fun v =>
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
  have h1 : (E₀.allCaseFnType η₀ ls psV msV t c).map (famAxPrefix ζ₀ ι.nlevels kf) =
      (M.env).allCaseFnType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls psV msV t c := by
    have hm := Env.allCaseFnType_map hpreF η₀ ls psV msV t c
    rw [hpreFsigs] at hm
    have hps : (fun p => (psV p).map (famAxPrefix ζ₀ ι.nlevels kf)) = psV := funext fun _ => rfl
    have hms : (fun u => (msV u).map (famAxPrefix ζ₀ ι.nlevels kf)) = msV := by
      funext u; cases u <;> rfl
    simpa only [hps, hms] using hm
  have h2 : (E₀.allCaseFnType η₀ ls psV msV t c).map (.step .refl) =
      (E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls psV msV t c := by
    let hpre2 : E₀.as ⟶ (E₀.snoc (.inductive I)).as := Env.Prefix.step .refl
    have hm := Env.allCaseFnType_map hpre2 η₀ ls psV msV t c
    have hps : (fun p => (psV (ζ := ζ₀) p).map hpre2.sigs) = psV := by
      funext p; rfl
    have hms : (fun u => (msV (ζ := ζ₀) u).map hpre2.sigs) = msV := by
      funext u; cases u <;> rfl
    have hs : hpre2.sigs = Sigs.Prefix.step (sig := .inductive ι) .refl := rfl
    rw [hps, hms, hs] at hm
    exact hm
  have hsubL : (M.env).allCaseFnType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps ms t c =
      ((M.env).allCaseFnType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls psV msV t c).subst sub1 := by
    rw [Env.allCaseFnType_subst, hpsSub, hmsSub]
  have hsubR : (E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls
        (fun q => substFamAxM M (ps q)) (fun u => substFamAxM M (ms u)) t c =
      ((E₀.snoc (.inductive I)).allCaseFnType (.there η₀) ls psV msV t c).subst
        (fun v => substFamAxM M (sub1 v)) := by
    rw [Env.allCaseFnType_subst]
    congr 1
    · funext p; simp [psV, sub1, p.isLt]
    · funext u; cases u with
      | inl s' => simp [msV, sub1, show ¬ (ι'.nparams + s'.val < ι'.nparams) by omega,
          show ι'.nparams + s'.val < ι'.nparams + ι'.nsorts by omega]
      | inr a' => simp [msV, sub1, show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams) by omega,
          show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams + ι'.nsorts) by omega,
          show ι'.nparams + ι'.nsorts + a'.val - ι'.nparams - ι'.nsorts = a'.val by omega]
  rw [hsubL, ← h1, ← substFamAxM_subst, substFamAxM_of_prefix, h2, hsubR]

private theorem substFamAxM_allIndexType {ζ₀ : Sigs} {ι ι' : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {kf : Nat} (M : FamMap E₀ I kf)
    (η₀ : Head ζ₀ (.inductive ι')) {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (s : ι'.SortIdx)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (is : Fin (ι'.allNindices s) → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (i : Fin (ι'.allNindices s)) :
    substFamAxM M ((M.env).allIndexType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls s ps is i) =
      (E₀.snoc (.inductive I)).allIndexType (.there η₀) ls s
        (fun q => substFamAxM M (ps q)) (fun j => substFamAxM M (is j)) i := by
  let hpreF := famAxEnvPrefix E₀ I.params M.indices I.level kf (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ι.nlevels kf :=
    famAxEnvPrefix_sigs E₀ I.params M.indices I.level kf (Nat.le_refl _)
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ (ι'.nparams + ι'.allNindices s) :=
    fun p => .var ⟨p.val, by omega⟩
  let isV {ζ : Sigs} : Fin (ι'.allNindices s) → Expr ζ ℓ (ι'.nparams + ι'.allNindices s) :=
    fun j => .var ⟨ι'.nparams + j.val, by omega⟩
  have h1 : (E₀.allIndexType η₀ ls s psV isV i).map (famAxPrefix ζ₀ ι.nlevels kf) =
      (M.env).allIndexType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls s psV isV i := by
    have hm := Env.allIndexType_map hpreF η₀ ls s psV isV i
    rw [hpreFsigs] at hm
    exact hm
  have h2 : (E₀.allIndexType η₀ ls s psV isV i).map (.step .refl) =
      (E₀.snoc (.inductive I)).allIndexType (.there η₀) ls s psV isV i :=
    Env.allIndexType_map (E₁ := E₀) (Env.Prefix.step (entry := .inductive I) .refl) η₀ ls s psV isV i
  have hsubL : (M.env).allIndexType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls s ps is i =
      ((M.env).allIndexType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls s psV isV i).subst (Fin.append ps is) := by
    rw [Env.allIndexType_subst]
    congr 1
    · funext p; exact (Fin.append_left ps is p).symm
    · funext j; exact (Fin.append_right ps is j).symm
  have hsubR : (E₀.snoc (.inductive I)).allIndexType (.there η₀) ls s
        (fun q => substFamAxM M (ps q)) (fun j => substFamAxM M (is j)) i =
      ((E₀.snoc (.inductive I)).allIndexType (.there η₀) ls s psV isV i).subst
        (fun v => substFamAxM M (Fin.append ps is v)) := by
    rw [Env.allIndexType_subst]
    congr 1
    · funext p
      have hL : (Fin.append ps is (Fin.castAdd (ι'.allNindices s) p)) = ps p :=
        Fin.append_left ps is p
      exact (congrArg (substFamAxM M) hL).symm
    · funext j
      have hR : (Fin.append ps is (Fin.natAdd ι'.nparams j)) = is j :=
        Fin.append_right ps is j
      exact (congrArg (substFamAxM M) hR).symm
  rw [hsubL, ← h1, ← substFamAxM_subst, substFamAxM_of_prefix, h2, hsubR]

private theorem substFamAxM_recField_instantiatedType {ζ₀ : Sigs} {ι ι' : IndSig}
    {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {kf : Nat} (M : FamMap E₀ I kf) (η₀ : Head ζ₀ (.inductive ι'))
    {ℓ n : Nat} (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s)) (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (f : Fin (ι'.ctors s c).nrecFields) :
    substFamAxM M
      (((((M.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).recursive f).instantiatedType
        ((M.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps (Fin.append ps fds)) =
      ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursive f).instantiatedType
        ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
        (fun q => substFamAxM M (ps q))
        (Fin.append (fun q => substFamAxM M (ps q)) (fun g => substFamAxM M (fds g))) := by
  have hget := famAxEnvAux_get_base E₀ I.params M.indices I.level kf (Nat.le_refl _) η₀
  have hblk : ((M.env).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
      (E₀.get η₀).block.map (.step .refl) := by
    change ((E₀.get η₀).map (.step .refl)).block = _; cases E₀.get η₀; rfl
  have h1 : ((((E₀.get η₀).block.ctors s c).recursive f).instantiatedType
      (E₀.get η₀).block η₀ ls (fun p => .var ⟨p.val, by omega⟩)
      (fun v => .var v)).map (famAxPrefix ζ₀ ι.nlevels kf) =
    (((((M.env).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).recursive f).instantiatedType
      ((M.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)) := by
    rw [hblk]
    exact RecField.instantiatedType_map (((E₀.get η₀).block.ctors s c).recursive f) (E₀.get η₀).block
      (famAxPrefix ζ₀ ι.nlevels kf) η₀ ls (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
  have h2 : ((((E₀.get η₀).block.ctors s c).recursive f).instantiatedType
      (E₀.get η₀).block η₀ ls (fun p => .var ⟨p.val, by omega⟩)
      (fun v => .var v)).map (.step .refl) =
    ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursive f).instantiatedType
      ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v) := by
    rw [hblk1]
    exact RecField.instantiatedType_map (((E₀.get η₀).block.ctors s c).recursive f) (E₀.get η₀).block
      (Sigs.Prefix.step .refl) η₀ ls (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
  have hsub1 : ((((M.env).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).recursive f).instantiatedType
      ((M.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps (Fin.append ps fds) =
    (((((M.env).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).recursive f).instantiatedType
      ((M.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append ps fds) := by
    rw [RecField.instantiatedType_subst]
    congr 1
    funext p
    exact (Fin.append_left ps fds p).symm
  have hsub2 : ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursive f).instantiatedType
      ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
      (fun q => substFamAxM M (ps q))
      (Fin.append (fun q => substFamAxM M (ps q)) (fun g => substFamAxM M (fds g))) =
    (((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursive f).instantiatedType
      ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst
      (Fin.append (fun q => substFamAxM M (ps q)) (fun g => substFamAxM M (fds g))) := by
    rw [RecField.instantiatedType_subst]
    congr 1
    funext p
    exact (Fin.append_left (fun q => substFamAxM M (ps q)) (fun g => substFamAxM M (fds g)) p).symm
  rw [hsub1, ← h1, ← substFamAxM_subst, substFamAxM_of_prefix, h2, hsub2]
  congr 1; funext v; cases v using Fin.addCases <;> simp

private theorem substFamAxM_quotRelType {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {kf : Nat} (M : FamMap E₀ I kf)
    {ℓ n : Nat} (α : Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n) :
    substFamAxM M (Quot.relType α) = Quot.relType (substFamAxM M α) := by
  simp [Quot.relType, substFamAxM_sort, substFamAxM_forallE]

private theorem substFamAxM_quotCompatType {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι} {kf : Nat} (M : FamMap E₀ I kf)
    (η₀ : Head ζ₀ .quot) {ℓ n : Nat} (l₂ : Level ℓ)
    (α r β f : Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n) :
    substFamAxM M (Quot.compatType ((M.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).eqHead l₂ α r β f) =
      Quot.compatType ((E₀.snoc (.inductive I)).get (.there η₀)).eqHead l₂
        (substFamAxM M α) (substFamAxM M r) (substFamAxM M β) (substFamAxM M f) := by
  have hget := famAxEnvAux_get_base E₀ I.params M.indices I.level kf (Nat.le_refl _) η₀
  have heqH : ((M.env).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).eqHead =
      (E₀.get η₀).eqHead.map (famAxPrefix ζ₀ ι.nlevels kf) := by
    rw [hget]; cases E₀.get η₀; rfl
  have heqH1 : ((E₀.snoc (.inductive I)).get (.there η₀)).eqHead =
      .there (E₀.get η₀).eqHead := by
    change ((E₀.get η₀).map (.step .refl)).eqHead = _; cases E₀.get η₀; rfl
  rw [heqH, heqH1]
  unfold Quot.compatType Quot.eqApp
  simp only [Expr.appList, List.foldl, substFamAxM_var, substFamAxM_ind,
      substFamAxM_app, substFamAxM_forallE, unstepFamAxHead_base, substFamAxM_wk]
  congr 1; congr 1; congr 1; congr 1
  · funext p
    cases p using Fin.cases with
    | zero => simp [substFamAxM_wk]
    | succ q =>
      cases q using Fin.cases with
      | zero => simp [substFamAxM_wk]
      | succ u => exact u.elim0
  · funext i
    cases i using Fin.cases with
    | zero => simp [substFamAxM_wk]
    | succ u => exact u.elim0

private abbrev FamTarget.Translates {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ ι} {kf ℓ n : Nat} (T : FamTarget E₀ I kf)
    (Γ : Ctx (famAxSigs ζ₀ ι.nlevels kf) ℓ 0 n)
    (e₁ e₂ t : Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n) : Prop :=
  DefeqNoRec E₀ I (substFamAxCtxM T.toFamMap Γ) (substFamAxM T.toFamMap e₁)
    (substFamAxM T.toFamMap e₂) (substFamAxM T.toFamMap t)

private abbrev iotaVarCount (sig : IndSig) (fields recursive : Nat) :=
  sig.casesEnd + fields + recursive

private def iotaParamVar {ζ : Sigs} {ℓ : Nat} (sig : IndSig) (fields recursive : Nat) :
    Fin sig.nparams → Expr ζ ℓ (iotaVarCount sig fields recursive) := fun p =>
  .var ⟨p.val, by dsimp [iotaVarCount, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩

private def iotaMotiveVar {ζ : Sigs} {ℓ : Nat} (sig : IndSig) (fields recursive : Nat) :
    sig.SortIdx → Expr ζ ℓ (iotaVarCount sig fields recursive) := fun w =>
  match w with
  | .inl s' =>
    .var ⟨sig.nparams + s'.val, by dsimp [iotaVarCount, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  | .inr a' =>
    .var ⟨sig.nparams + sig.nsorts + a'.val, by
      dsimp [iotaVarCount, IndSig.casesEnd, IndSig.motivesEnd]
      omega⟩

private def iotaCaseVar {ζ : Sigs} {ℓ : Nat} (sig : IndSig) (fields recursive : Nat) :
    (t : sig.SortIdx) → Fin (sig.allNctors t) → Expr ζ ℓ (iotaVarCount sig fields recursive) := fun t c₁ =>
  match t with
  | .inl s' =>
    .var ⟨sig.motivesEnd + (Fin.encodeSigma sig.nctors ⟨s', c₁⟩).val, by
      have bound := (Fin.encodeSigma sig.nctors ⟨s', c₁⟩).isLt
      dsimp [iotaVarCount, IndSig.casesEnd]
      omega⟩
  | .inr a' =>
    .var ⟨sig.motivesEnd + Fin.sum sig.nctors + (Fin.encodeSigma sig.auxNctors ⟨a', c₁⟩).val, by
      have bound := (Fin.encodeSigma sig.auxNctors ⟨a', c₁⟩).isLt
      dsimp [iotaVarCount, IndSig.casesEnd]
      omega⟩

private def iotaFieldVar {ζ : Sigs} {ℓ : Nat} (sig : IndSig) (fields recursive : Nat) :
    Fin fields → Expr ζ ℓ (iotaVarCount sig fields recursive) := fun f =>
  .var ⟨sig.casesEnd + f.val, by dsimp [iotaVarCount]; omega⟩

private def iotaRecFieldVar {ζ : Sigs} {ℓ : Nat} (sig : IndSig) (fields recursive : Nat) :
    Fin recursive → Expr ζ ℓ (iotaVarCount sig fields recursive) := fun r =>
  .var ⟨sig.casesEnd + fields + r.val, by dsimp [iotaVarCount]; omega⟩

private def iotaArgsSubst {ζ : Sigs} {ℓ n fields recursive : Nat} (sig : IndSig)
    (ps : Fin sig.nparams → Expr ζ ℓ n) (ms : sig.SortIdx → Expr ζ ℓ n)
    (mins : (t : sig.SortIdx) → Fin (sig.allNctors t) → Expr ζ ℓ n)
    (fds : Fin fields → Expr ζ ℓ n) (recFds : Fin recursive → Expr ζ ℓ n) :
    Subst ζ ℓ (iotaVarCount sig fields recursive) n := fun v =>
  if h1 : v.val < sig.nparams then ps ⟨v.val, h1⟩
  else if h2 : v.val < sig.nparams + sig.nsorts then ms (.inl ⟨v.val - sig.nparams, by omega⟩)
  else if h3 : v.val < sig.motivesEnd then ms (.inr ⟨v.val - sig.nparams - sig.nsorts, by dsimp [IndSig.motivesEnd] at h3; omega⟩)
  else if h4 : v.val < sig.casesEnd then
    let idx := v.val - sig.motivesEnd
    if h5 : idx < Fin.sum sig.nctors then
      let ⟨s', c'⟩ := Fin.decodeSigma sig.nctors ⟨idx, h5⟩
      mins (.inl s') c'
    else
      let ⟨a', c'⟩ := Fin.decodeSigma sig.auxNctors ⟨idx - Fin.sum sig.nctors, by dsimp [IndSig.casesEnd] at h4; omega⟩
      mins (.inr a') c'
  else if h6 : v.val < sig.casesEnd + fields then
    fds ⟨v.val - sig.casesEnd, by omega⟩
  else
    recFds ⟨v.val - sig.casesEnd - fields, by have hv := v.isLt; dsimp [iotaVarCount] at hv; omega⟩

private theorem iotaParamVar_subst {ζ : Sigs} {ℓ n fields recursive : Nat} (sig : IndSig)
    (ps : Fin sig.nparams → Expr ζ ℓ n) (ms : sig.SortIdx → Expr ζ ℓ n)
    (mins : (t : sig.SortIdx) → Fin (sig.allNctors t) → Expr ζ ℓ n)
    (fds : Fin fields → Expr ζ ℓ n) (recFds : Fin recursive → Expr ζ ℓ n) :
    (fun p => (iotaParamVar sig fields recursive p).subst (iotaArgsSubst sig ps ms mins fds recFds)) = ps := by
  funext p; simp [iotaParamVar, iotaArgsSubst, p.isLt]

private theorem iotaMotiveVar_subst {ζ : Sigs} {ℓ n fields recursive : Nat} (sig : IndSig)
    (ps : Fin sig.nparams → Expr ζ ℓ n) (ms : sig.SortIdx → Expr ζ ℓ n)
    (mins : (t : sig.SortIdx) → Fin (sig.allNctors t) → Expr ζ ℓ n)
    (fds : Fin fields → Expr ζ ℓ n) (recFds : Fin recursive → Expr ζ ℓ n) :
    (fun w => (iotaMotiveVar sig fields recursive w).subst (iotaArgsSubst sig ps ms mins fds recFds)) = ms := by
  funext w; cases w with
  | inl s' => simp [iotaMotiveVar, iotaArgsSubst, show ¬ (sig.nparams + s'.val < sig.nparams) by omega,
      show sig.nparams + s'.val < sig.nparams + sig.nsorts by omega]
  | inr a' => simp [iotaMotiveVar, iotaArgsSubst, show ¬ (sig.nparams + sig.nsorts + a'.val < sig.nparams) by omega,
      show ¬ (sig.nparams + sig.nsorts + a'.val < sig.nparams + sig.nsorts) by omega,
      show sig.nparams + sig.nsorts + a'.val < sig.motivesEnd by dsimp [IndSig.motivesEnd]; omega,
      show sig.nparams + sig.nsorts + a'.val - sig.nparams - sig.nsorts = a'.val by omega]

private theorem iotaCaseVar_subst {ζ : Sigs} {ℓ n fields recursive : Nat} (sig : IndSig)
    (ps : Fin sig.nparams → Expr ζ ℓ n) (ms : sig.SortIdx → Expr ζ ℓ n)
    (mins : (t : sig.SortIdx) → Fin (sig.allNctors t) → Expr ζ ℓ n)
    (fds : Fin fields → Expr ζ ℓ n) (recFds : Fin recursive → Expr ζ ℓ n) :
    (fun t c₁ => (iotaCaseVar sig fields recursive t c₁).subst (iotaArgsSubst sig ps ms mins fds recFds)) = mins := by
  funext t c₁
  cases t with
  | inl s' =>
    simp only [iotaCaseVar, Expr.subst_var, iotaArgsSubst]
    have hlt1 : ¬ (sig.motivesEnd + (Fin.encodeSigma sig.nctors ⟨s', c₁⟩).val < sig.nparams) := by
      dsimp [IndSig.motivesEnd]; omega
    have hlt2 : ¬ (sig.motivesEnd + (Fin.encodeSigma sig.nctors ⟨s', c₁⟩).val < sig.nparams + sig.nsorts) := by
      dsimp [IndSig.motivesEnd]; omega
    have hlt3 : ¬ (sig.motivesEnd + (Fin.encodeSigma sig.nctors ⟨s', c₁⟩).val < sig.motivesEnd) := by omega
    have hlt4 : sig.motivesEnd + (Fin.encodeSigma sig.nctors ⟨s', c₁⟩).val < sig.casesEnd := by
      have := (Fin.encodeSigma sig.nctors ⟨s', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
    have hlt5 : (Fin.encodeSigma sig.nctors ⟨s', c₁⟩).val < Fin.sum sig.nctors :=
      (Fin.encodeSigma sig.nctors ⟨s', c₁⟩).isLt
    simp only [hlt1, hlt2, hlt3, hlt4, ↓reduceDIte, Nat.add_sub_cancel_left, hlt5]
    have heq : (⟨sig.motivesEnd + (Fin.encodeSigma sig.nctors ⟨s', c₁⟩).val - sig.motivesEnd,
        by omega⟩ : Fin (Fin.sum sig.nctors)) = Fin.encodeSigma sig.nctors ⟨s', c₁⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [heq, Fin.decodeSigma_encodeSigma]
  | inr a' =>
    simp only [iotaCaseVar, Expr.subst_var, iotaArgsSubst]
    have hlt1 : ¬ (sig.motivesEnd + Fin.sum sig.nctors + (Fin.encodeSigma sig.auxNctors ⟨a', c₁⟩).val < sig.nparams) := by
      dsimp [IndSig.motivesEnd]; omega
    have hlt2 : ¬ (sig.motivesEnd + Fin.sum sig.nctors + (Fin.encodeSigma sig.auxNctors ⟨a', c₁⟩).val < sig.nparams + sig.nsorts) := by
      dsimp [IndSig.motivesEnd]; omega
    have hlt3 : ¬ (sig.motivesEnd + Fin.sum sig.nctors + (Fin.encodeSigma sig.auxNctors ⟨a', c₁⟩).val < sig.motivesEnd) := by omega
    have hlt4 : sig.motivesEnd + Fin.sum sig.nctors + (Fin.encodeSigma sig.auxNctors ⟨a', c₁⟩).val < sig.casesEnd := by
      have := (Fin.encodeSigma sig.auxNctors ⟨a', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
    have hlt5 : ¬ (sig.motivesEnd + Fin.sum sig.nctors + (Fin.encodeSigma sig.auxNctors ⟨a', c₁⟩).val - sig.motivesEnd < Fin.sum sig.nctors) := by omega
    simp only [hlt1, hlt2, hlt3, hlt4, hlt5, ↓reduceDIte]
    have heq : (⟨sig.motivesEnd + Fin.sum sig.nctors + (Fin.encodeSigma sig.auxNctors ⟨a', c₁⟩).val - sig.motivesEnd - Fin.sum sig.nctors,
        by dsimp [IndSig.casesEnd] at hlt4; omega⟩ : Fin (Fin.sum sig.auxNctors)) =
        Fin.encodeSigma sig.auxNctors ⟨a', c₁⟩ := Fin.ext (by dsimp only; omega)
    rw [heq, Fin.decodeSigma_encodeSigma]

private theorem iotaFieldVar_subst {ζ : Sigs} {ℓ n fields recursive : Nat} (sig : IndSig)
    (ps : Fin sig.nparams → Expr ζ ℓ n) (ms : sig.SortIdx → Expr ζ ℓ n)
    (mins : (t : sig.SortIdx) → Fin (sig.allNctors t) → Expr ζ ℓ n)
    (fds : Fin fields → Expr ζ ℓ n) (recFds : Fin recursive → Expr ζ ℓ n) :
    (fun f => (iotaFieldVar sig fields recursive f).subst (iotaArgsSubst sig ps ms mins fds recFds)) = fds := by
  funext f
  simp only [iotaFieldVar, Expr.subst_var, iotaArgsSubst]
  have h1 : ¬ (sig.casesEnd + f.val < sig.nparams) := by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
  have h2 : ¬ (sig.casesEnd + f.val < sig.nparams + sig.nsorts) := by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
  have h3 : ¬ (sig.casesEnd + f.val < sig.motivesEnd) := by dsimp [IndSig.casesEnd]; omega
  have h4 : ¬ (sig.casesEnd + f.val < sig.casesEnd) := by omega
  have h6 : sig.casesEnd + f.val < sig.casesEnd + fields := by omega
  simp [h1, h2, h3, h4, h6]

private theorem iotaRecFieldVar_subst {ζ : Sigs} {ℓ n fields recursive : Nat} (sig : IndSig)
    (ps : Fin sig.nparams → Expr ζ ℓ n) (ms : sig.SortIdx → Expr ζ ℓ n)
    (mins : (t : sig.SortIdx) → Fin (sig.allNctors t) → Expr ζ ℓ n)
    (fds : Fin fields → Expr ζ ℓ n) (recFds : Fin recursive → Expr ζ ℓ n) :
    (fun r => (iotaRecFieldVar sig fields recursive r).subst (iotaArgsSubst sig ps ms mins fds recFds)) = recFds := by
  funext r
  simp only [iotaRecFieldVar, Expr.subst_var, iotaArgsSubst]
  have h1 : ¬ (sig.casesEnd + fields + r.val < sig.nparams) := by
    dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
  have h2 : ¬ (sig.casesEnd + fields + r.val < sig.nparams + sig.nsorts) := by
    dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
  have h3 : ¬ (sig.casesEnd + fields + r.val < sig.motivesEnd) := by
    dsimp [IndSig.casesEnd]; omega
  have h4 : ¬ (sig.casesEnd + fields + r.val < sig.casesEnd) := by omega
  have h6 : ¬ (sig.casesEnd + fields + r.val < sig.casesEnd + fields) := by omega
  simp [h1, h2, h3, h4, h6, show sig.casesEnd + fields + r.val - sig.casesEnd - fields = r.val by omega]

private theorem translate_iota {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {kf : Nat} (T : FamTarget E₀ I kf)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ι.nlevels kf) ℓ 0 n}
    {ι' : IndSig} {η : Head (famAxSigs ζ₀ ι.nlevels kf) (.inductive ι')}
    {s : Fin ι'.nsorts} {c : Fin (ι'.nctors s)}
    {ls : Fin ι'.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    {ms : ι'.SortIdx → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    {mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    {fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    {recFds : Fin (ι'.ctors s c).nrecFields → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    (hal : (T.env.get η).block.RecAllowed ls u)
    (ihps : ∀ p, T.Translates Γ (ps p) (ps p) ((T.env.get η).block.paramType ls ps p))
    (ihms : ∀ t, T.Translates Γ (ms t) (ms t) (T.env.allMotiveType η ls ps u t))
    (ihmins : ∀ t c₁, T.Translates Γ (mins t c₁) (mins t c₁) (T.env.allCaseFnType η ls ps ms t c₁))
    (ihf : ∀ f, T.Translates Γ (fds f) (fds f)
      ((((T.env.get η).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))))
    (ihr : ∀ f, T.Translates Γ (recFds f) (recFds f)
      ((((T.env.get η).block.ctors s c).recursive f).instantiatedType
        (T.env.get η).block η ls ps (Fin.append ps fds)))
    (iht : T.Translates Γ ((T.env.get η).block.iotaType η ls ps ms s c fds recFds)
      ((T.env.get η).block.iotaType η ls ps ms s c fds recFds) (.sort u))
    (ihl : T.Translates Γ ((T.env.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((T.env.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((T.env.get η).block.iotaType η ls ps ms s c fds recFds))
    (ihra : T.Translates Γ ((T.env.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((T.env.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((T.env.get η).block.iotaType η ls ps ms s c fds recFds)) :
    T.Translates Γ ((T.env.get η).block.iotaLhs η ls u ps ms mins s c fds recFds)
      ((T.env.get η).block.iotaRhs η ls u ps ms mins s c fds recFds)
      ((T.env.get η).block.iotaType η ls ps ms s c fds recFds) := by
  unfold FamTarget.Translates at iht ihl ihra ⊢
  obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
  have hget := famAxEnvAux_get_base E₀ I.params T.indices I.level kf (Nat.le_refl _) η₀
  have hblk : ((T.env).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
      (E₀.get η₀).block.map (.step .refl) := by
    change ((E₀.get η₀).map (.step .refl)).block = _
    cases E₀.get η₀; rfl
  have hal' : ((E₀.snoc (.inductive I)).get (.there η₀)).block.RecAllowed ls u := by
    rw [hblk1, Inductive.recAllowed_map]; rw [hblk, Inductive.recAllowed_map] at hal; exact hal
  have hpt := substFamAxM_paramType T.toFamMap η₀ ls ps
  have hmot := substFamAxM_allMotiveType T.toFamMap η₀ ls ps u
  have hcase := substFamAxM_allCaseFnType T.toFamMap η₀ ls ps ms
  have hord : ∀ f, substFamAxM T.toFamMap
      (((((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) =
      ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append (fun q => substFamAxM T.toFamMap (ps q)) fun previous : Fin f.val =>
          substFamAxM T.toFamMap (fds (previous.castLE f.isLt.le))) := fun f => by
    rw [hblk, hblk1]
    simp only [Inductive.map, Ctor.map, Field.map, ← substFamAxM_subst, ← substFamAxM_instL, substFamAxM_of_prefix]
    congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  have hrecT := substFamAxM_recField_instantiatedType T.toFamMap η₀ s c ls ps fds
  -- Translate the variable templates through the two prefixes, then substitute the arguments.
  let fields := (ι'.ctors s c).nfields
  let recursive := (ι'.ctors s c).nrecFields
  let psV {ζ : Sigs} := iotaParamVar (ζ := ζ) (ℓ := ℓ) ι' fields recursive
  let msV {ζ : Sigs} := iotaMotiveVar (ζ := ζ) (ℓ := ℓ) ι' fields recursive
  let minsV {ζ : Sigs} := iotaCaseVar (ζ := ζ) (ℓ := ℓ) ι' fields recursive
  let fdsV {ζ : Sigs} := iotaFieldVar (ζ := ζ) (ℓ := ℓ) ι' fields recursive
  let recFdsV {ζ : Sigs} := iotaRecFieldVar (ζ := ζ) (ℓ := ℓ) ι' fields recursive
  let subIota := iotaArgsSubst ι' ps ms mins fds recFds
  have hpsS : (fun p => (psV p).subst subIota) = ps :=
    iotaParamVar_subst ι' ps ms mins fds recFds
  have hmsS : (fun t => (msV t).subst subIota) = ms :=
    iotaMotiveVar_subst ι' ps ms mins fds recFds
  have hminsS : (fun t c₁ => (minsV t c₁).subst subIota) = mins :=
    iotaCaseVar_subst ι' ps ms mins fds recFds
  have hfdsS : (fun f => (fdsV f).subst subIota) = fds :=
    iotaFieldVar_subst ι' ps ms mins fds recFds
  have hrecFdsS : (fun r => (recFdsV r).subst subIota) = recFds :=
    iotaRecFieldVar_subst ι' ps ms mins fds recFds
  have hpsS' : (fun p => (psV p).subst (fun v => substFamAxM T.toFamMap (subIota v))) =
      fun p => substFamAxM T.toFamMap (ps p) := by
    funext p; have h := congrFun hpsS p; simp only [psV, iotaParamVar, Expr.subst_var] at h ⊢; rw [h]
  have hmsS' : (fun w => (msV w).subst (fun v => substFamAxM T.toFamMap (subIota v))) =
      fun w => substFamAxM T.toFamMap (ms w) := by
    funext w; have h := congrFun hmsS w; cases w <;> (simp only [msV, iotaMotiveVar, Expr.subst_var] at h ⊢; rw [h])
  have hminsS' : (fun t c₁ => (minsV t c₁).subst (fun v => substFamAxM T.toFamMap (subIota v))) =
      fun t c₁ => substFamAxM T.toFamMap (mins t c₁) := by
    funext t c₁; have h := congrFun (congrFun hminsS t) c₁; cases t <;> (simp only [minsV, iotaCaseVar, Expr.subst_var] at h ⊢; rw [h])
  have hfdsS' : (fun f => (fdsV f).subst (fun v => substFamAxM T.toFamMap (subIota v))) =
      fun f => substFamAxM T.toFamMap (fds f) := by
    funext f; have h := congrFun hfdsS f; simp only [fdsV, iotaFieldVar, Expr.subst_var] at h ⊢; rw [h]
  have hrecFdsS' : (fun r => (recFdsV r).subst (fun v => substFamAxM T.toFamMap (subIota v))) =
      fun r => substFamAxM T.toFamMap (recFds r) := by
    funext r; have h := congrFun hrecFdsS r; simp only [recFdsV, iotaRecFieldVar, Expr.subst_var] at h ⊢; rw [h]
  have hpsM1 : (fun p => (psV (ζ := ζ₀) p).map (famAxPrefix ζ₀ ι.nlevels kf)) = psV := rfl
  have hpsM2 : (fun p => (psV (ζ := ζ₀) p).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = psV := rfl
  have hmsM1 : (fun w => (msV (ζ := ζ₀) w).map (famAxPrefix ζ₀ ι.nlevels kf)) = msV := by
    funext w; cases w <;> rfl
  have hmsM2 : (fun w => (msV (ζ := ζ₀) w).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = msV := by
    funext w; cases w <;> rfl
  have hminsM1 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map (famAxPrefix ζ₀ ι.nlevels kf)) = minsV := by
    funext t c₁; cases t <;> rfl
  have hminsM2 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = minsV := by
    funext t c₁; cases t <;> rfl
  have hfdsM1 : (fun f => (fdsV (ζ := ζ₀) f).map (famAxPrefix ζ₀ ι.nlevels kf)) = fdsV := rfl
  have hfdsM2 : (fun f => (fdsV (ζ := ζ₀) f).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = fdsV := rfl
  have hrecFdsM1 : (fun r => (recFdsV (ζ := ζ₀) r).map (famAxPrefix ζ₀ ι.nlevels kf)) = recFdsV := rfl
  have hrecFdsM2 : (fun r => (recFdsV (ζ := ζ₀) r).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = recFdsV := rfl
  have hiotaT : substFamAxM T.toFamMap
      (((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.iotaType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps ms s c fds recFds) =
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaType (.there η₀) ls
        (fun p => substFamAxM T.toFamMap (ps p)) (fun w => substFamAxM T.toFamMap (ms w)) s c
        (fun f => substFamAxM T.toFamMap (fds f)) (fun r => substFamAxM T.toFamMap (recFds r)) := by
    have h1 : ((E₀.get η₀).block.iotaType η₀ ls psV msV s c fdsV recFdsV).map
        (famAxPrefix ζ₀ ι.nlevels kf) =
        ((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.iotaType
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls psV msV s c fdsV recFdsV := by
      rw [hblk]
      have hm := Inductive.iotaType_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels kf)
        η₀ ls psV msV s c fdsV recFdsV
      rw [hpsM1, hmsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : ((E₀.get η₀).block.iotaType η₀ ls psV msV s c fdsV recFdsV).map (.step .refl) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaType (.there η₀) ls
          psV msV s c fdsV recFdsV := by
      rw [hblk1]
      have hm := Inductive.iotaType_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl)
        η₀ ls psV msV s c fdsV recFdsV
      rw [hpsM2, hmsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaType_subst, ← h1,
      ← substFamAxM_subst, substFamAxM_of_prefix, h2, Inductive.iotaType_subst,
      hpsS', hmsS', hfdsS', hrecFdsS']
  have hiotaL : substFamAxM T.toFamMap
      (((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.iotaLhs
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls u ps ms mins s c fds recFds) =
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaLhs (.there η₀) ls u
        (fun p => substFamAxM T.toFamMap (ps p)) (fun w => substFamAxM T.toFamMap (ms w))
        (fun t c₁ => substFamAxM T.toFamMap (mins t c₁)) s c
        (fun f => substFamAxM T.toFamMap (fds f)) (fun r => substFamAxM T.toFamMap (recFds r)) := by
    have h1 : ((E₀.get η₀).block.iotaLhs η₀ ls u psV msV minsV s c fdsV recFdsV).map
        (famAxPrefix ζ₀ ι.nlevels kf) =
        ((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.iotaLhs
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls u psV msV minsV s c fdsV recFdsV := by
      rw [hblk]
      have hm := Inductive.iotaLhs_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels kf)
        η₀ ls u psV msV minsV s c fdsV recFdsV
      rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : ((E₀.get η₀).block.iotaLhs η₀ ls u psV msV minsV s c fdsV recFdsV).map (.step .refl) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaLhs (.there η₀) ls u
          psV msV minsV s c fdsV recFdsV := by
      rw [hblk1]
      have hm := Inductive.iotaLhs_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl)
        η₀ ls u psV msV minsV s c fdsV recFdsV
      rw [hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaLhs_subst, ← h1,
      ← substFamAxM_subst, substFamAxM_of_prefix, h2, Inductive.iotaLhs_subst,
      hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  have hiotaR : substFamAxM T.toFamMap
      (((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.iotaRhs
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls u ps ms mins s c fds recFds) =
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaRhs (.there η₀) ls u
        (fun p => substFamAxM T.toFamMap (ps p)) (fun w => substFamAxM T.toFamMap (ms w))
        (fun t c₁ => substFamAxM T.toFamMap (mins t c₁)) s c
        (fun f => substFamAxM T.toFamMap (fds f)) (fun r => substFamAxM T.toFamMap (recFds r)) := by
    have h1 : ((E₀.get η₀).block.iotaRhs η₀ ls u psV msV minsV s c fdsV recFdsV).map
        (famAxPrefix ζ₀ ι.nlevels kf) =
        ((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.iotaRhs
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls u psV msV minsV s c fdsV recFdsV := by
      rw [hblk]
      have hm := Inductive.iotaRhs_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels kf)
        η₀ ls u psV msV minsV s c fdsV recFdsV
      rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : ((E₀.get η₀).block.iotaRhs η₀ ls u psV msV minsV s c fdsV recFdsV).map (.step .refl) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.iotaRhs (.there η₀) ls u
          psV msV minsV s c fdsV recFdsV := by
      rw [hblk1]
      have hm := Inductive.iotaRhs_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl)
        η₀ ls u psV msV minsV s c fdsV recFdsV
      rw [hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaRhs_subst, ← h1,
      ← substFamAxM_subst, substFamAxM_of_prefix, h2, Inductive.iotaRhs_subst,
      hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  rw [hiotaT] at iht ihl ihra ⊢
  rw [hiotaL] at ihl ⊢
  rw [hiotaR] at ihra ⊢
  exact DefeqR.iota hal' (fun p => hpt p ▸ ihps p) (fun t => hmot t ▸ ihms t)
    (fun t c₁ => hcase t c₁ ▸ ihmins t c₁) (fun f => hord f ▸ ihf f)
    (fun f => hrecT f ▸ ihr f) iht ihl ihra trivial

private theorem substFamAxM_auxIotaParams
    {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {kf : Nat} (T : FamTarget E₀ I kf)
    {ℓ n : Nat} {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι'))
    (a : Fin ι'.nnested) (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n) :
    ∀ q : Fin ((E₀.get η₀).block.auxSorts a).containerSig.nparams,
      substFamAxM T.toFamMap (((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf)).auxParams
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) a ls ps q) =
      ((E₀.get η₀).block.map (.step .refl)).auxParams (.there η₀) a ls
        (fun p => substFamAxM T.toFamMap (ps p)) q := by
  intro q
  have h1 : ((E₀.get η₀).block.auxParams η₀ a ls (fun p => .var p) q).map
      (famAxPrefix ζ₀ ι.nlevels kf) =
      ((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf)).auxParams
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) a ls (fun p => .var p) q :=
    Inductive.auxParams_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels kf) ls
      (fun p => .var p) η₀ a q
  have h2 : ((E₀.get η₀).block.auxParams η₀ a ls (fun p => .var p) q).map (.step .refl) =
      ((E₀.get η₀).block.map (.step .refl)).auxParams (.there η₀) a ls (fun p => .var p) q :=
    Inductive.auxParams_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl) ls
      (fun p => .var p) η₀ a q
  have hs1 : ((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf)).auxParams
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) a ls ps q =
      (((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf)).auxParams
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) a ls (fun p => .var p) q).subst ps := by
    unfold Inductive.auxParams; simp only [Expr.subst_subst]; rfl
  have hs2 : ((E₀.get η₀).block.map (.step .refl)).auxParams (.there η₀) a ls
        (fun p => substFamAxM T.toFamMap (ps p)) q =
      (((E₀.get η₀).block.map (.step .refl)).auxParams (.there η₀) a ls (fun p => .var p) q).subst
        (fun p => substFamAxM T.toFamMap (ps p)) := by
    unfold Inductive.auxParams; simp only [Expr.subst_subst]; rfl
  rw [hs1, ← h1, ← substFamAxM_subst, substFamAxM_of_prefix, h2, hs2]

private theorem substFamAxM_auxIotaOrdinary
    {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {kf : Nat} (T : FamTarget E₀ I kf)
    {ℓ n : Nat} {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι'))
    (a : Fin ι'.nnested) (c : Fin (ι'.auxNctors a))
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (hblk : (T.env.get (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf))
    (hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
      (E₀.get η₀).block.map (.step .refl)) :
    ∀ f : Fin (ι'.auxCtors a c).ctorNfields, substFamAxM T.toFamMap
      (let I' := ((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block
       let aux := I'.auxSorts a
       let I_a := ((T.env).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I'.auxLevels a ls}.subst
         (Fin.append (I'.auxParams (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) a ls ps)
           fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) =
      (let I' := ((E₀.snoc (.inductive I)).get (.there η₀)).block
       let aux := I'.auxSorts a
       let I_a := ((E₀.snoc (.inductive I)).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I'.auxLevels a ls}.subst
         (Fin.append (I'.auxParams (.there η₀) a ls (fun p => substFamAxM T.toFamMap (ps p)))
           fun previous : Fin f.val => substFamAxM T.toFamMap (fds (previous.castLE f.isLt.le)))) := by
  intro f
  have hauxP := substFamAxM_auxIotaParams T η₀ a ls ps
  have hauxHead := famAxEnvAux_get_base E₀ I.params T.indices I.level kf (Nat.le_refl _)
    ((E₀.get η₀).block.auxSorts a).head
  have hblkA : ((T.env).get
      (((E₀.get η₀).block.auxSorts a).head.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
      (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (famAxPrefix ζ₀ ι.nlevels kf) := by
    rw [hauxHead]; cases E₀.get ((E₀.get η₀).block.auxSorts a).head; rfl
  have hblkA1 : ((E₀.snoc (.inductive I)).get (.there ((E₀.get η₀).block.auxSorts a).head)).block =
      (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (.step .refl) := by
    change ((E₀.get ((E₀.get η₀).block.auxSorts a).head).map (.step .refl)).block = _
    cases E₀.get ((E₀.get η₀).block.auxSorts a).head; rfl
  dsimp only
  generalize hB1 : ((T.env).get
    (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block = B1
  generalize hB2 : ((E₀.snoc (.inductive I)).get (.there η₀)).block = B2
  rw [hblk] at hB1; rw [hblk1] at hB2; subst hB1; subst hB2
  have hblkA' : ((T.env).get
      (((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf)).auxSorts a).head).block =
      (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (famAxPrefix ζ₀ ι.nlevels kf) := hblkA
  have hblkA1' : ((E₀.snoc (.inductive I)).get
      (((E₀.get η₀).block.map (.step .refl)).auxSorts a).head).block =
      (E₀.get ((E₀.get η₀).block.auxSorts a).head).block.map (.step .refl) := hblkA1
  rw [hblkA', hblkA1', Inductive.auxLevels_map, Inductive.auxLevels_map, ← substFamAxM_subst]
  congr 1
  · funext v
    cases v using Fin.addCases with
    | left q =>
      rw [Fin.append_left]
      exact (hauxP q).trans (Fin.append_left _ _ q).symm
    | right j =>
      rw [Fin.append_right]
      exact Eq.symm (Fin.append_right
        (((Inductive.map (Sigs.Prefix.step (sig := .inductive ι) .refl) (E₀.get η₀).block).auxParams
          (.there η₀) a ls fun p => substFamAxM T.toFamMap (ps p)))
        (fun previous => substFamAxM T.toFamMap (fds (Fin.castLE (by omega) previous))) j)
  · let e0 := (((E₀.get ((E₀.get η₀).block.auxSorts a).head).block.ctors
        ((E₀.get η₀).block.auxSorts a).sort
        (c.cast ((E₀.get η₀).block.auxSorts a).nctors_eq.symm)).ordinary
        (f.cast (((E₀.get η₀).block.auxSorts a).ctorArity_eq c).1.symm)).type
    change substFamAxM T.toFamMap ((e0.map (famAxPrefix ζ₀ ι.nlevels kf)){(E₀.get η₀).block.auxLevels a ls}) =
      (e0.map (.step .refl)){(E₀.get η₀).block.auxLevels a ls}
    rw [← substFamAxM_instL, substFamAxM_of_prefix]

private theorem substFamAxM_auxIotaRecursive
    {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {kf : Nat} (T : FamTarget E₀ I kf)
    {ℓ n : Nat} {ι' : IndSig} (η₀ : Head ζ₀ (.inductive ι'))
    (a : Fin ι'.nnested) (c : Fin (ι'.auxNctors a))
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
    (hblk : (T.env.get (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf))
    (hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
      (E₀.get η₀).block.map (.step .refl)) :
    ∀ f : Fin (ι'.auxCtors a c).ctorNrecFields, substFamAxM T.toFamMap
      (let I' := ((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block
       let aux := I'.auxSorts a
       let I_a := ((T.env).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
         I_a aux.head (I'.auxLevels a ls)
         (I'.auxParams (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) a ls ps)
         (Fin.append (I'.auxParams (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) a ls ps)
           fun g => fds (g.cast (aux.ctorArity_eq c).1))) =
      (let I' := ((E₀.snoc (.inductive I)).get (.there η₀)).block
       let aux := I'.auxSorts a
       let I_a := ((E₀.snoc (.inductive I)).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
         I_a aux.head (I'.auxLevels a ls)
         (I'.auxParams (.there η₀) a ls (fun p => substFamAxM T.toFamMap (ps p)))
         (Fin.append (I'.auxParams (.there η₀) a ls (fun p => substFamAxM T.toFamMap (ps p)))
           fun g => substFamAxM T.toFamMap (fds (g.cast (aux.ctorArity_eq c).1)))) := by
  intro f
  have hauxP := substFamAxM_auxIotaParams T η₀ a ls ps
  let aux0 := (E₀.get η₀).block.auxSorts a
  let I_a0 := (E₀.get aux0.head).block
  let c'0 := c.cast aux0.nctors_eq.symm
  let r0 := (I_a0.ctors aux0.sort c'0).recursive (f.cast (aux0.ctorArity_eq c).2.symm)
  have hauxHead := famAxEnvAux_get_base E₀ I.params T.indices I.level kf (Nat.le_refl _) aux0.head
  have hblkA : ((T.env).get
      (aux0.head.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
      I_a0.map (famAxPrefix ζ₀ ι.nlevels kf) := by
    rw [hauxHead]; dsimp [I_a0]; cases E₀.get aux0.head; rfl
  have hblkA1 : ((E₀.snoc (.inductive I)).get (.there aux0.head)).block =
      I_a0.map (.step .refl) := by
    dsimp [I_a0]
    change ((E₀.get aux0.head).map (.step .refl)).block = _
    cases E₀.get aux0.head; rfl
  dsimp only
  generalize hB1 : ((T.env).get
    (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block = B1
  generalize hB2 : ((E₀.snoc (.inductive I)).get (.there η₀)).block = B2
  rw [hblk] at hB1; rw [hblk1] at hB2; subst hB1; subst hB2
  have hblkA' : ((T.env).get
      (((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf)).auxSorts a).head).block =
      I_a0.map (famAxPrefix ζ₀ ι.nlevels kf) := hblkA
  have hblkA1' : ((E₀.snoc (.inductive I)).get
      (((E₀.get η₀).block.map (.step .refl)).auxSorts a).head).block =
      I_a0.map (.step .refl) := hblkA1
  rw [hblkA', hblkA1', Inductive.auxLevels_map, Inductive.auxLevels_map]
  have h1 : (r0.instantiatedType I_a0 aux0.head ((E₀.get η₀).block.auxLevels a ls)
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).map
      (famAxPrefix ζ₀ ι.nlevels kf) =
      (r0.map (famAxPrefix ζ₀ ι.nlevels kf)).instantiatedType
        (I_a0.map (famAxPrefix ζ₀ ι.nlevels kf))
        (aux0.head.map (famAxPrefix ζ₀ ι.nlevels kf))
        ((E₀.get η₀).block.auxLevels a ls)
        (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v) := by
    have hm := RecField.instantiatedType_map r0 I_a0
      (famAxPrefix ζ₀ ι.nlevels kf) aux0.head
      ((E₀.get η₀).block.auxLevels a ls) (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
    have hpsM : (fun (i : Fin aux0.containerSig.nparams) => Expr.map (famAxPrefix ζ₀ ι.nlevels kf)
        (Expr.var (ζ := ζ₀) (ℓ := ℓ) (n := aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) ⟨i.val, by omega⟩)) =
        (fun (p : Fin aux0.containerSig.nparams) => Expr.var ⟨p.val, by omega⟩) := rfl
    have hsubM : Subst.map (famAxPrefix ζ₀ ι.nlevels kf)
        (fun v : Fin (aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) =>
          Expr.var (ζ := ζ₀) (ℓ := ℓ) v) =
        (fun v => Expr.var v) := rfl
    rw [hpsM, hsubM] at hm
    exact hm
  let pS : ζ₀ ⟶ (ζ₀.snoc (.inductive ι)) := Sigs.Prefix.step .refl
  have h2 : (r0.instantiatedType I_a0 aux0.head ((E₀.get η₀).block.auxLevels a ls)
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).map pS =
      (r0.map pS).instantiatedType
        (I_a0.map pS) (.there aux0.head)
        ((E₀.get η₀).block.auxLevels a ls)
        (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v) := by
    have hm := RecField.instantiatedType_map r0 I_a0
      pS aux0.head
      ((E₀.get η₀).block.auxLevels a ls) (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
    have hpsM : (fun (i : Fin aux0.containerSig.nparams) => Expr.map pS
        (Expr.var (ζ := ζ₀) (ℓ := ℓ) (n := aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) ⟨i.val, by omega⟩)) =
        (fun (p : Fin aux0.containerSig.nparams) => Expr.var ⟨p.val, by omega⟩) := rfl
    have hsubM : Subst.map pS
        (fun v : Fin (aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) =>
          Expr.var (ζ := ζ₀) (ℓ := ℓ) v) =
        (fun v => Expr.var v) := rfl
    rw [hpsM, hsubM] at hm
    exact hm
  let aps1 : Fin aux0.containerSig.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n :=
    ((E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf)).auxParams
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) a ls ps
  let aps2 : Fin aux0.containerSig.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
    ((E₀.get η₀).block.map pS).auxParams (.there η₀) a ls
      (fun p => substFamAxM T.toFamMap (ps p))
  let afd1 : Fin (aux0.containerSig.ctors aux0.sort c'0).nfields →
      Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n :=
    fun g => fds (g.cast (aux0.ctorArity_eq c).1)
  let afd2 : Fin (aux0.containerSig.ctors aux0.sort c'0).nfields →
      Expr (ζ₀.snoc (.inductive ι)) ℓ n :=
    fun g => substFamAxM T.toFamMap (fds (g.cast (aux0.ctorArity_eq c).1))
  have hsub1 : (r0.map (famAxPrefix ζ₀ ι.nlevels kf)).instantiatedType
        (I_a0.map (famAxPrefix ζ₀ ι.nlevels kf))
        (aux0.head.map (famAxPrefix ζ₀ ι.nlevels kf))
        ((E₀.get η₀).block.auxLevels a ls) aps1 (Fin.append aps1 afd1) =
      ((r0.map (famAxPrefix ζ₀ ι.nlevels kf)).instantiatedType
        (I_a0.map (famAxPrefix ζ₀ ι.nlevels kf))
        (aux0.head.map (famAxPrefix ζ₀ ι.nlevels kf))
        ((E₀.get η₀).block.auxLevels a ls)
        (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append aps1 afd1) := by
    rw [RecField.instantiatedType_subst]; congr 1; funext p
    exact (Fin.append_left aps1 afd1 p).symm
  have hsub2 : (r0.map pS).instantiatedType
        (I_a0.map pS) (.there aux0.head)
        ((E₀.get η₀).block.auxLevels a ls) aps2 (Fin.append aps2 afd2) =
      ((r0.map pS).instantiatedType
        (I_a0.map pS) (.there aux0.head)
        ((E₀.get η₀).block.auxLevels a ls)
        (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append aps2 afd2) := by
    rw [RecField.instantiatedType_subst]; congr 1; funext p
    exact (Fin.append_left aps2 afd2 p).symm
  change substFamAxM T.toFamMap ((r0.map (famAxPrefix ζ₀ ι.nlevels kf)).instantiatedType
      (I_a0.map (famAxPrefix ζ₀ ι.nlevels kf))
      (aux0.head.map (famAxPrefix ζ₀ ι.nlevels kf))
      ((E₀.get η₀).block.auxLevels a ls) aps1 (Fin.append aps1 afd1)) =
    (r0.map pS).instantiatedType (I_a0.map pS) (.there aux0.head)
      ((E₀.get η₀).block.auxLevels a ls) aps2 (Fin.append aps2 afd2)
  rw [hsub1, ← h1, ← substFamAxM_subst, substFamAxM_of_prefix, h2, hsub2]
  congr 1; funext v
  cases v using Fin.addCases with
  | left q => rw [Fin.append_left]; exact (hauxP q).trans (Fin.append_left _ _ q).symm
  | right g => rw [Fin.append_right]; exact (Fin.append_right aps2 afd2 g).symm

private theorem translate_auxIota {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {kf : Nat} (T : FamTarget E₀ I kf)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ι.nlevels kf) ℓ 0 n}
    {ι' : IndSig} {η : Head (famAxSigs ζ₀ ι.nlevels kf) (.inductive ι')}
    {a : Fin ι'.nnested} {c : Fin (ι'.auxNctors a)}
    {ls : Fin ι'.nlevels → Level ℓ} {u : Level ℓ}
    {ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    {ms : ι'.SortIdx → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    {mins : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    {fds : Fin (ι'.auxCtors a c).ctorNfields → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    {recFds : Fin (ι'.auxCtors a c).ctorNrecFields → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    (hal : (T.env.get η).block.RecAllowed ls u)
    (ihps : ∀ p, T.Translates Γ (ps p) (ps p) ((T.env.get η).block.paramType ls ps p))
    (ihms : ∀ t, T.Translates Γ (ms t) (ms t) (T.env.allMotiveType η ls ps u t))
    (ihmins : ∀ t c₁, T.Translates Γ (mins t c₁) (mins t c₁) (T.env.allCaseFnType η ls ps ms t c₁))
    (ihf : ∀ f, T.Translates Γ (fds f) (fds f)
      (let B := (T.env.get η).block
       let aux := B.auxSorts a
       let A := (T.env.get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((A.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{B.auxLevels a ls}.subst
         (Fin.append (B.auxParams η a ls ps) fun previous : Fin f.val =>
           fds (previous.castLE f.isLt.le))))
    (ihr : ∀ f, T.Translates Γ (recFds f) (recFds f)
      (let B := (T.env.get η).block
       let aux := B.auxSorts a
       let A := (T.env.get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((A.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
         A aux.head (B.auxLevels a ls) (B.auxParams η a ls ps)
         (Fin.append (B.auxParams η a ls ps) fun g => fds (g.cast (aux.ctorArity_eq c).1))))
    (iht : T.Translates Γ (T.env.auxIotaType η ls ps ms a c fds recFds)
      (T.env.auxIotaType η ls ps ms a c fds recFds) (.sort u))
    (ihl : T.Translates Γ (T.env.auxIotaLhs η ls u ps ms mins a c fds recFds)
      (T.env.auxIotaLhs η ls u ps ms mins a c fds recFds)
      (T.env.auxIotaType η ls ps ms a c fds recFds))
    (ihra : T.Translates Γ ((T.env.get η).block.auxIotaRhs η ls u ps ms mins a c fds recFds)
      ((T.env.get η).block.auxIotaRhs η ls u ps ms mins a c fds recFds)
      (T.env.auxIotaType η ls ps ms a c fds recFds)) :
    T.Translates Γ (T.env.auxIotaLhs η ls u ps ms mins a c fds recFds)
      ((T.env.get η).block.auxIotaRhs η ls u ps ms mins a c fds recFds)
      (T.env.auxIotaType η ls ps ms a c fds recFds) := by
  unfold FamTarget.Translates at iht ihl ihra ⊢
  obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
  let hpreF := famAxEnvPrefix E₀ I.params T.indices I.level kf (Nat.le_refl _)
  have hpreFsigs : hpreF.sigs = famAxPrefix ζ₀ ι.nlevels kf :=
    famAxEnvPrefix_sigs E₀ I.params T.indices I.level kf (Nat.le_refl _)
  have hget := famAxEnvAux_get_base E₀ I.params T.indices I.level kf (Nat.le_refl _) η₀
  have hblk : ((T.env).get
      (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
      (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf) := by
    rw [hget]; cases E₀.get η₀; rfl
  have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
      (E₀.get η₀).block.map (.step .refl) := by
    change ((E₀.get η₀).map (.step .refl)).block = _
    cases E₀.get η₀; rfl
  have hal' : ((E₀.snoc (.inductive I)).get (.there η₀)).block.RecAllowed ls u := by
    rw [hblk1, Inductive.recAllowed_map]; rw [hblk, Inductive.recAllowed_map] at hal; exact hal
  have hpt := substFamAxM_paramType T.toFamMap η₀ ls ps
  have hmot := substFamAxM_allMotiveType T.toFamMap η₀ ls ps u
  have hcase := substFamAxM_allCaseFnType T.toFamMap η₀ ls ps ms
  -- Translate the variable templates through the two prefixes, then substitute the arguments.
  let fields := (ι'.auxCtors a c).ctorNfields
  let recursive := (ι'.auxCtors a c).ctorNrecFields
  let psV {ζ : Sigs} := iotaParamVar (ζ := ζ) (ℓ := ℓ) ι' fields recursive
  let msV {ζ : Sigs} := iotaMotiveVar (ζ := ζ) (ℓ := ℓ) ι' fields recursive
  let minsV {ζ : Sigs} := iotaCaseVar (ζ := ζ) (ℓ := ℓ) ι' fields recursive
  let fdsV {ζ : Sigs} := iotaFieldVar (ζ := ζ) (ℓ := ℓ) ι' fields recursive
  let recFdsV {ζ : Sigs} := iotaRecFieldVar (ζ := ζ) (ℓ := ℓ) ι' fields recursive
  let subAux := iotaArgsSubst ι' ps ms mins fds recFds
  have hpsS : (fun p => (psV p).subst subAux) = ps :=
    iotaParamVar_subst ι' ps ms mins fds recFds
  have hmsS : (fun t => (msV t).subst subAux) = ms :=
    iotaMotiveVar_subst ι' ps ms mins fds recFds
  have hminsS : (fun t c₁ => (minsV t c₁).subst subAux) = mins :=
    iotaCaseVar_subst ι' ps ms mins fds recFds
  have hfdsS : (fun f => (fdsV f).subst subAux) = fds :=
    iotaFieldVar_subst ι' ps ms mins fds recFds
  have hrecFdsS : (fun r => (recFdsV r).subst subAux) = recFds :=
    iotaRecFieldVar_subst ι' ps ms mins fds recFds
  have hpsS' : (fun p => (psV p).subst (fun v => substFamAxM T.toFamMap (subAux v))) =
      fun p => substFamAxM T.toFamMap (ps p) := by
    funext p; have h := congrFun hpsS p; simp only [psV, iotaParamVar, Expr.subst_var] at h ⊢; rw [h]
  have hmsS' : (fun w => (msV w).subst (fun v => substFamAxM T.toFamMap (subAux v))) =
      fun w => substFamAxM T.toFamMap (ms w) := by
    funext w; have h := congrFun hmsS w; cases w <;> (simp only [msV, iotaMotiveVar, Expr.subst_var] at h ⊢; rw [h])
  have hminsS' : (fun t c₁ => (minsV t c₁).subst (fun v => substFamAxM T.toFamMap (subAux v))) =
      fun t c₁ => substFamAxM T.toFamMap (mins t c₁) := by
    funext t c₁; have h := congrFun (congrFun hminsS t) c₁; cases t <;> (simp only [minsV, iotaCaseVar, Expr.subst_var] at h ⊢; rw [h])
  have hfdsS' : (fun f => (fdsV f).subst (fun v => substFamAxM T.toFamMap (subAux v))) =
      fun f => substFamAxM T.toFamMap (fds f) := by
    funext f; have h := congrFun hfdsS f; simp only [fdsV, iotaFieldVar, Expr.subst_var] at h ⊢; rw [h]
  have hrecFdsS' : (fun r => (recFdsV r).subst (fun v => substFamAxM T.toFamMap (subAux v))) =
      fun r => substFamAxM T.toFamMap (recFds r) := by
    funext r; have h := congrFun hrecFdsS r; simp only [recFdsV, iotaRecFieldVar, Expr.subst_var] at h ⊢; rw [h]
  have hpsM1 : (fun p => (psV (ζ := ζ₀) p).map (famAxPrefix ζ₀ ι.nlevels kf)) = psV := rfl
  have hpsM2 : (fun p => (psV (ζ := ζ₀) p).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = psV := rfl
  have hmsM1 : (fun w => (msV (ζ := ζ₀) w).map (famAxPrefix ζ₀ ι.nlevels kf)) = msV := by
    funext w; cases w <;> rfl
  have hmsM2 : (fun w => (msV (ζ := ζ₀) w).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = msV := by
    funext w; cases w <;> rfl
  have hminsM1 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map (famAxPrefix ζ₀ ι.nlevels kf)) = minsV := by
    funext t c₁; cases t <;> rfl
  have hminsM2 : (fun t c₁ => (minsV (ζ := ζ₀) t c₁).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = minsV := by
    funext t c₁; cases t <;> rfl
  have hfdsM1 : (fun f => (fdsV (ζ := ζ₀) f).map (famAxPrefix ζ₀ ι.nlevels kf)) = fdsV := rfl
  have hfdsM2 : (fun f => (fdsV (ζ := ζ₀) f).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = fdsV := rfl
  have hrecFdsM1 : (fun r => (recFdsV (ζ := ζ₀) r).map (famAxPrefix ζ₀ ι.nlevels kf)) = recFdsV := rfl
  have hrecFdsM2 : (fun r => (recFdsV (ζ := ζ₀) r).map (Sigs.Prefix.step (sig := .inductive ι) .refl)) = recFdsV := rfl
  have hauxOrd := substFamAxM_auxIotaOrdinary T η₀ a c ls ps fds hblk hblk1
  have hauxRec := substFamAxM_auxIotaRecursive T η₀ a c ls ps fds hblk hblk1
  let hpre2 : E₀.as ⟶ (E₀.snoc (.inductive I)).as := Env.Prefix.step .refl
  have hpre2sigs : hpre2.sigs = Sigs.Prefix.step (sig := .inductive ι) .refl := rfl
  have hauxT : substFamAxM T.toFamMap
      ((T.env).auxIotaType
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps ms a c fds recFds) =
      (E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls
        (fun p => substFamAxM T.toFamMap (ps p)) (fun w => substFamAxM T.toFamMap (ms w)) a c
        (fun f => substFamAxM T.toFamMap (fds f)) (fun r => substFamAxM T.toFamMap (recFds r)) := by
    have h1 : (E₀.auxIotaType η₀ ls psV msV a c fdsV recFdsV).map
        (famAxPrefix ζ₀ ι.nlevels kf) =
        (T.env).auxIotaType
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls psV msV a c fdsV recFdsV := by
      have hm := Env.auxIotaType_map η₀ ls psV msV hpreF a c fdsV recFdsV
      rw [hpreFsigs, hpsM1, hmsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : (E₀.auxIotaType η₀ ls psV msV a c fdsV recFdsV).map (.step .refl) =
        (E₀.snoc (.inductive I)).auxIotaType (.there η₀) ls psV msV a c fdsV recFdsV := by
      have hm := Env.auxIotaType_map η₀ ls psV msV hpre2 a c fdsV recFdsV
      rw [hpre2sigs, hpsM2, hmsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hfdsS, ← hrecFdsS, ← Env.auxIotaType_subst, ← h1,
      ← substFamAxM_subst, substFamAxM_of_prefix, h2, Env.auxIotaType_subst,
      hpsS', hmsS', hfdsS', hrecFdsS']
  have hauxL : substFamAxM T.toFamMap
      ((T.env).auxIotaLhs
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls u ps ms mins a c fds recFds) =
      (E₀.snoc (.inductive I)).auxIotaLhs (.there η₀) ls u
        (fun p => substFamAxM T.toFamMap (ps p)) (fun w => substFamAxM T.toFamMap (ms w))
        (fun t c₁ => substFamAxM T.toFamMap (mins t c₁)) a c
        (fun f => substFamAxM T.toFamMap (fds f)) (fun r => substFamAxM T.toFamMap (recFds r)) := by
    have h1 : (E₀.auxIotaLhs η₀ ls u psV msV minsV a c fdsV recFdsV).map
        (famAxPrefix ζ₀ ι.nlevels kf) =
        (T.env).auxIotaLhs
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls u psV msV minsV a c fdsV recFdsV := by
      have hm := Env.auxIotaLhs_map η₀ ls u psV msV minsV hpreF a c fdsV recFdsV
      rw [hpreFsigs, hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : (E₀.auxIotaLhs η₀ ls u psV msV minsV a c fdsV recFdsV).map (.step .refl) =
        (E₀.snoc (.inductive I)).auxIotaLhs (.there η₀) ls u psV msV minsV a c fdsV recFdsV := by
      have hm := Env.auxIotaLhs_map η₀ ls u psV msV minsV hpre2 a c fdsV recFdsV
      rw [hpre2sigs, hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Env.auxIotaLhs_subst, ← h1,
      ← substFamAxM_subst, substFamAxM_of_prefix, h2, Env.auxIotaLhs_subst,
      hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  have hauxR : substFamAxM T.toFamMap
      (((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.auxIotaRhs
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls u ps ms mins a c fds recFds) =
      ((E₀.snoc (.inductive I)).get (.there η₀)).block.auxIotaRhs (.there η₀) ls u
        (fun p => substFamAxM T.toFamMap (ps p)) (fun w => substFamAxM T.toFamMap (ms w))
        (fun t c₁ => substFamAxM T.toFamMap (mins t c₁)) a c
        (fun f => substFamAxM T.toFamMap (fds f)) (fun r => substFamAxM T.toFamMap (recFds r)) := by
    have h1 : ((E₀.get η₀).block.auxIotaRhs η₀ ls u psV msV minsV a c fdsV recFdsV).map
        (famAxPrefix ζ₀ ι.nlevels kf) =
        ((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.auxIotaRhs
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls u psV msV minsV a c fdsV recFdsV := by
      rw [hblk]
      have hm := Inductive.auxIotaRhs_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels kf)
        η₀ ls u psV msV minsV a c fdsV recFdsV
      rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    have h2 : ((E₀.get η₀).block.auxIotaRhs η₀ ls u psV msV minsV a c fdsV recFdsV).map (.step .refl) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.auxIotaRhs (.there η₀) ls u
          psV msV minsV a c fdsV recFdsV := by
      rw [hblk1]
      have hm := Inductive.auxIotaRhs_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl)
        η₀ ls u psV msV minsV a c fdsV recFdsV
      rw [hpsM2, hmsM2, hminsM2, hfdsM2, hrecFdsM2] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.auxIotaRhs_subst, ← h1,
      ← substFamAxM_subst, substFamAxM_of_prefix, h2, Inductive.auxIotaRhs_subst,
      hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  rw [hauxT] at iht ihl ihra ⊢
  rw [hauxL] at ihl ⊢
  rw [hauxR] at ihra ⊢
  exact DefeqR.auxIota hal' (fun p => hpt p ▸ ihps p) (fun t => hmot t ▸ ihms t)
    (fun t c₁ => hcase t c₁ ▸ ihmins t c₁) (fun f => hauxOrd f ▸ ihf f)
    (fun f => hauxRec f ▸ ihr f) iht ihl ihra trivial

/-- **Main Bridge (`famAx_to_noRec`):** every `Defeq` derivation in the family-only axiom world
`T.env` translates directly into `DefeqNoRec E₀ I` under
`substFamAxM T.toFamMap`, requiring ONLY `TeleWF` of `I.params` and `I.indices` (not `InductiveBlockWF`). -/
theorem famAxTarget_to_noRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {kf : Nat} (T : FamTarget E₀ I kf)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ι.nlevels kf) ℓ 0 n}
    {e₁ e₂ t : Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    (h : T.env[Γ] ⊢ e₁ ≡ e₂ : t) :
    DefeqNoRec E₀ I (substFamAxCtxM T.toFamMap Γ)
      (substFamAxM T.toFamMap e₁) (substFamAxM T.toFamMap e₂) (substFamAxM T.toFamMap t) := by
  induction h with
  | @var n Γ v l _ ih =>
    rw [← substFamAxCtxM_get T.toFamMap Γ v] at ih ⊢
    exact .var ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | sortDF => exact .sortDF
  | @constDF n nl kind Γ η ls l _ _ iht =>
    cases hc : classifyFamAxHead ζ₀ ι.nlevels kf η with
    | base η₀ =>
      have hget := famAxEnvAux_get_base E₀ I.params T.indices I.level kf (Nat.le_refl _) η₀
      have hct : ((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).constType =
          (E₀.get η₀).constType.map (famAxPrefix ζ₀ ι.nlevels kf) := by
        rw [hget]; cases E₀.get η₀ <;> rfl
      have hct1 : ((E₀.snoc (.inductive I)).get (.there η₀)).constType =
          (E₀.get η₀).constType.map (.step .refl) := by
        change ((E₀.get η₀).map (.step .refl)).constType = _
        cases E₀.get η₀ <;> rfl
      have htyEq : substFamAxM T.toFamMap (((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).constType{ls}.wkClosed (n := n)) =
          ((E₀.snoc (.inductive I)).get (.there η₀)).constType{ls}.wkClosed (n := n) := by
        rw [hct, hct1, Expr.wkClosed_eq_rename, ← substFamAxM_rename, ← substFamAxM_instL,
          substFamAxM_of_prefix, Expr.wkClosed_eq_rename]
      simp only [substFamAxM_const, hc]
      rw [htyEq] at iht ⊢
      exact DefeqR.constDF iht trivial
    | fam s =>
      have hct := famAxEnvAux_get_fam E₀ I.params T.indices I.level kf (Nat.le_refl _) s
      have htyEq : substFamAxM T.toFamMap (((T.env).get
          (famAxHeadOf ζ₀ ι.nlevels kf s)).constType{ls}.wkClosed (n := n)) =
          (((I.params ++ T.indices s).pi (.sort I.level)).map (.step .refl)){ls}.wkClosed (n := n) := by
        rw [hct, Expr.wkClosed_eq_rename, ← substFamAxM_rename, ← substFamAxM_instL,
          substFamAxM_of_prefix, Expr.wkClosed_eq_rename]
        rfl
      simp only [substFamAxM_const, hc]
      rw [htyEq]
      exact T.term_noRec_typed s (substFamAxCtxM T.toFamMap Γ) ls
  | @indDF n Γ ι' η s ls ps₁ ps₂ is₁ is₂ _ _ _ ihps ihis =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hget := famAxEnvAux_get_base E₀ I.params T.indices I.level kf (Nat.le_refl _) η₀
    have hblk : ((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
        (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
        (E₀.get η₀).block.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).block = _
      cases E₀.get η₀; rfl
    have hpt := substFamAxM_paramType T.toFamMap η₀ ls ps₁
    have hit : ∀ i, substFamAxM T.toFamMap (((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.indexType ls s ps₁ is₁ i) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.indexType ls s
          (fun q => substFamAxM T.toFamMap (ps₁ q)) (fun j => substFamAxM T.toFamMap (is₁ j)) i := fun i => by
      rw [hblk, hblk1]
      unfold Inductive.indexType
      simp only [Inductive.map, Ctx.proj_eq_entry, ctx_entry_map, ← substFamAxM_subst,
        ← substFamAxM_instL, substFamAxM_of_prefix]
      congr 1; funext v
      cases v using Fin.addCases with
      | left q => simp [Fin.append_left]
      | right j => simp [Fin.append_right]
    simp only [substFamAxM_sort, substFamAxM_ind,
      unstepFamAxHead_base]
    have hlv : ((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.level =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.level := by
      rw [hblk, hblk1]; rfl
    rw [hlv]
    exact DefeqR.indDF (fun p => hpt p ▸ ihps p) (fun i => hit i ▸ ihis i) trivial
  | @ctorDF n Γ ι' η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ fLv rLv _ _ _ _ _ _ _ ihps ihf ihr ihft ihrt iht =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hget := famAxEnvAux_get_base E₀ I.params T.indices I.level kf (Nat.le_refl _) η₀
    have hblk : ((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
        (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
        (E₀.get η₀).block.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).block = _
      cases E₀.get η₀; rfl
    have hpt := substFamAxM_paramType T.toFamMap η₀ ls ps₁
    have hord : ∀ f, substFamAxM T.toFamMap
        (((((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) =
        ((((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).ordinary f).type{ls}.subst
          (Fin.append (fun q => substFamAxM T.toFamMap (ps₁ q)) fun previous : Fin f.val =>
            substFamAxM T.toFamMap (fds₁ (previous.castLE f.isLt.le))) := fun f => by
      rw [hblk, hblk1]
      simp only [Inductive.map, Ctor.map, Field.map, ← substFamAxM_subst, ← substFamAxM_instL, substFamAxM_of_prefix]
      congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
    have hrecT := substFamAxM_recField_instantiatedType T.toFamMap η₀ s c ls ps₁ fds₁
    have hofe : ∀ (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
        (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n) f,
        substFamAxM T.toFamMap
        ((((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).ordinaryFieldExpr ls ps fds f) =
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).ordinaryFieldExpr ls
          (fun q => substFamAxM T.toFamMap (ps q)) (fun g => substFamAxM T.toFamMap (fds g)) f := fun ps fds f => by
      rw [hblk, hblk1]
      simp only [Ctor.ordinaryFieldExpr, Inductive.map, Ctor.map, Field.map,
        ← substFamAxM_subst, ← substFamAxM_instL, substFamAxM_of_prefix]
      congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
    have hrfe : ∀ (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
        (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n) f,
        substFamAxM T.toFamMap
        ((((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).recursiveFieldExpr
          ((T.env).get
            (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps fds f) =
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).recursiveFieldExpr
          ((E₀.snoc (.inductive I)).get (.there η₀)).block (.there η₀) ls
          (fun q => substFamAxM T.toFamMap (ps q)) (fun g => substFamAxM T.toFamMap (fds g)) f := fun ps fds f =>
      substFamAxM_recField_instantiatedType T.toFamMap η₀ s c ls ps fds f
    have hti : ∀ (ps : Fin ι'.nparams → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
        (fds : Fin (ι'.ctors s c).nfields → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n) i,
        substFamAxM T.toFamMap
        ((((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).targetIndex ls ps fds i) =
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).targetIndex ls
          (fun q => substFamAxM T.toFamMap (ps q)) (fun g => substFamAxM T.toFamMap (fds g)) i := fun ps fds i => by
      rw [hblk, hblk1]
      simp only [Ctor.targetIndex, Inductive.map, Ctor.map,
        ← substFamAxM_subst, ← substFamAxM_instL, substFamAxM_of_prefix]
      congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
    simp only [substFamAxM_sort, substFamAxM_ind,
      substFamAxM_ctor, unstepFamAxHead_base] at iht ⊢
    have hlv : ((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.level =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.level := by rw [hblk, hblk1]; rfl
    have hti1 : (fun i => substFamAxM T.toFamMap
        ((((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).targetIndex ls ps₁ fds₁ i)) =
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).targetIndex ls
          (fun q => substFamAxM T.toFamMap (ps₁ q)) (fun g => substFamAxM T.toFamMap (fds₁ g)) := funext (hti ps₁ fds₁)
    have hti2 : (fun i => substFamAxM T.toFamMap
        ((((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.ctors s c).targetIndex ls ps₂ fds₂ i)) =
        (((E₀.snoc (.inductive I)).get (.there η₀)).block.ctors s c).targetIndex ls
          (fun q => substFamAxM T.toFamMap (ps₂ q)) (fun g => substFamAxM T.toFamMap (fds₂ g)) := funext (hti ps₂ fds₂)
    rw [hti1]
    exact DefeqR.ctorDF
      (fun p => hpt p ▸ ihps p)
      (fun f => hord f ▸ ihf f)
      (fun f => hrecT f ▸ ihr f)
      (fun f => by simpa only [substFamAxM_var, substFamAxM_sort, substFamAxM_const, substFamAxM_ind,
      substFamAxM_ctor, substFamAxM_recr, substFamAxM_quot, substFamAxM_quotMk,
      substFamAxM_quotLift, substFamAxM_quotInd, substFamAxM_app, substFamAxM_lam,
      substFamAxM_forallE, substFamAxM_letE, hofe] using ihft f)
      (fun f => by simpa only [substFamAxM_var, substFamAxM_sort, substFamAxM_const, substFamAxM_ind,
      substFamAxM_ctor, substFamAxM_recr, substFamAxM_quot, substFamAxM_quotMk,
      substFamAxM_quotLift, substFamAxM_quotInd, substFamAxM_app, substFamAxM_lam,
      substFamAxM_forallE, substFamAxM_letE, hrfe] using ihrt f)
      (by rwa [hti1, hti2, hlv] at iht)
      trivial
  | @recrDF n Γ ι' η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal _ _ _ _ _ _ _
      ihps ihms ihmins ihis ihmaj ihres =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hget := famAxEnvAux_get_base E₀ I.params T.indices I.level kf (Nat.le_refl _) η₀
    have hblk : ((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
        (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
        (E₀.get η₀).block.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).block = _
      cases E₀.get η₀; rfl
    have hal' : ((E₀.snoc (.inductive I)).get (.there η₀)).block.RecAllowed ls l := by
      rw [hblk1, Inductive.recAllowed_map]
      rw [hblk, Inductive.recAllowed_map] at hal
      exact hal
    have hpt := substFamAxM_paramType T.toFamMap η₀ ls ps₁
    have hmot := substFamAxM_allMotiveType T.toFamMap η₀ ls ps₁ l
    have hcase := substFamAxM_allCaseFnType T.toFamMap η₀ ls ps₁ ms₁
    have hidx := substFamAxM_allIndexType T.toFamMap η₀ ls s ps₁ is₁
    have hsortT : substFamAxM T.toFamMap
        (((T.env).get
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.sortType
          (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) s ls ps₁ is₁) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).block.sortType (.there η₀) s ls
          (fun q => substFamAxM T.toFamMap (ps₁ q)) (fun j => substFamAxM T.toFamMap (is₁ j)) := by
      cases s with
      | inl s₀ => simp [Inductive.sortType, substFamAxM_ind,
      unstepFamAxHead_base]
      | inr a₀ =>
        let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ (ι'.nparams + ι'.auxNindices a₀) :=
          fun p => .var ⟨p.val, by omega⟩
        let isV {ζ : Sigs} : Fin (ι'.auxNindices a₀) → Expr ζ ℓ (ι'.nparams + ι'.auxNindices a₀) :=
          fun j => .var ⟨ι'.nparams + j.val, by omega⟩
        have h1 : ((E₀.get η₀).block.sortType η₀ (.inr a₀) ls psV isV).map
            (famAxPrefix ζ₀ ι.nlevels kf) =
            ((T.env).get
              (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.sortType
              (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) (.inr a₀) ls psV isV := by
          rw [hblk]
          exact Inductive.sortType_map (E₀.get η₀).block (famAxPrefix ζ₀ ι.nlevels kf) ls psV
            η₀ (.inr a₀) isV
        have h2 : ((E₀.get η₀).block.sortType η₀ (.inr a₀) ls psV isV).map (.step .refl) =
            ((E₀.snoc (.inductive I)).get (.there η₀)).block.sortType (.there η₀) (.inr a₀) ls psV isV := by
          rw [hblk1]
          exact Inductive.sortType_map (E₀.get η₀).block (Sigs.Prefix.step (sig := .inductive ι) .refl)
            ls psV η₀ (.inr a₀) isV
        have hsubL : ((T.env).get
              (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.sortType
              (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) (.inr a₀) ls ps₁ is₁ =
            (((T.env).get
              (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block.sortType
              (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) (.inr a₀) ls psV isV).subst
              (Fin.append ps₁ is₁) := by
          rw [Inductive.sortType_subst]; congr 1
          · funext p; exact (Fin.append_left ps₁ is₁ p).symm
          · funext j; exact (Fin.append_right ps₁ is₁ j).symm
        have hsubR : ((E₀.snoc (.inductive I)).get (.there η₀)).block.sortType (.there η₀) (.inr a₀) ls
              (fun q => substFamAxM T.toFamMap (ps₁ q)) (fun j => substFamAxM T.toFamMap (is₁ j)) =
            (((E₀.snoc (.inductive I)).get (.there η₀)).block.sortType (.there η₀) (.inr a₀) ls psV isV).subst
              (fun v => substFamAxM T.toFamMap (Fin.append ps₁ is₁ v)) := by
          rw [Inductive.sortType_subst]; congr 1
          · funext p; exact (congrArg (substFamAxM T.toFamMap) (Fin.append_left ps₁ is₁ p)).symm
          · funext j; exact (congrArg (substFamAxM T.toFamMap) (Fin.append_right ps₁ is₁ j)).symm
        rw [hsubL, ← h1, ← substFamAxM_subst, substFamAxM_of_prefix, h2, hsubR]
    have hmres : ∀ (ms : Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
        (is : Fin (ι'.allNindices s) → Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n)
        (maj : Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n),
        substFamAxM T.toFamMap (Inductive.motiveResult ms is maj) =
        Inductive.motiveResult (substFamAxM T.toFamMap ms) (fun j => substFamAxM T.toFamMap (is j))
          (substFamAxM T.toFamMap maj) := fun ms is maj => by
      unfold Inductive.motiveResult
      simp only [substFamAxM_app, substFamAxM_apps]
    simp only [substFamAxM_sort, substFamAxM_recr, unstepFamAxHead_base, hmres] at ihres ⊢
    exact DefeqR.recrDF hal'
      (fun p => hpt p ▸ ihps p)
      (fun t => hmot t ▸ ihms t)
      (fun t c => hcase t c ▸ ihmins t c)
      (fun i => hidx i ▸ ihis i)
      (hsortT ▸ ihmaj)
      ihres trivial
  | appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    simp only [← substFamAxM_inst] at ihres ⊢
    exact .appDF iht iht' ihf iha ihres
  | lamDF _ _ _ _ _ iht iht' iht₂' ihe₁ ihe₂ =>
    exact .lamDF iht iht' iht₂' ihe₁ ihe₂
  | forallEDF _ _ _ iht ih₁ ih₂ =>
    exact .forallEDF iht ih₁ ih₂
  | defeqDF _ _ iht ihe =>
    exact .defeqDF iht ihe
  | beta _ _ _ _ _ _ iht iht' ihe' ihe ihte ihee =>
    simp only [← substFamAxM_inst] at ihte ihee ⊢
    exact .beta iht iht' ihe' ihe ihte ihee
  | zeta _ _ _ _ iht ihv ihr ihe =>
    simp only [← substFamAxM_inst] at ihe ⊢
    exact .zeta iht ihv ihr ihe
  | eta _ _ _ _ _ iht iht' ihtw ihew ihe =>
    simp only [substFamAxM_var, substFamAxM_sort, substFamAxM_app, substFamAxM_lam,
      substFamAxM_forallE, substFamAxM_wk, substFamAxM_wkFrom] at ihtw ihew ⊢
    exact .eta iht iht' ihtw ihew ihe
  | @etaStruct n Γ ι' η s c ls ps is maj hs _ _ _ _ ihps ihmaj ihreb =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hget := famAxEnvAux_get_base E₀ I.params T.indices I.level kf (Nat.le_refl _) η₀
    have hblk : ((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).block =
        (E₀.get η₀).block.map (famAxPrefix ζ₀ ι.nlevels kf) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hblk1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block =
        (E₀.get η₀).block.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).block = _
      cases E₀.get η₀; rfl
    have hs0 : (E₀.get η₀).block.IsStructure s c := by
      rw [hblk] at hs
      exact ⟨hs.ctor_unique, hs.no_nested, hs.no_indices, hs.no_recursive, hs.projectable⟩
    have hs1 : ((E₀.snoc (.inductive I)).get (.there η₀)).block.IsStructure s c := by
      rw [hblk1]; exact hs0.map (.step .refl)
    have hpt := substFamAxM_paramType T.toFamMap η₀ ls ps
    have hreb : substFamAxM T.toFamMap
        (hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps maj) =
        hs1.rebuildTerm (.there η₀) ls (fun q => substFamAxM T.toFamMap (ps q)) (substFamAxM T.toFamMap maj) := by
      let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ (ι'.nparams + 1) := fun p => .var ⟨p.val, by omega⟩
      let majV {ζ : Sigs} : Expr ζ ℓ (ι'.nparams + 1) := .var (Fin.last ι'.nparams)
      have h1 : (hs0.rebuildTerm η₀ ls psV majV).map (famAxPrefix ζ₀ ι.nlevels kf) =
          hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls psV majV := by
        simp [hblk, psV, majV]
      have h2 : (hs0.rebuildTerm η₀ ls psV majV).map (.step .refl) =
          hs1.rebuildTerm (.there η₀) ls psV majV := by
        simp [hblk1, psV, majV]; rfl
      have hsub1 : hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls ps maj =
          (hs.rebuildTerm (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) ls psV majV).subst
            (Subst.extend ps maj) := by
        rw [Inductive.IsStructure.rebuildTerm_subst]
        congr 1
        · funext p; exact (Subst.extend_castSucc ps maj p).symm
        · simp [majV, Subst.extend_last]
      have hsub2 : hs1.rebuildTerm (.there η₀) ls (fun q => substFamAxM T.toFamMap (ps q)) (substFamAxM T.toFamMap maj) =
          (hs1.rebuildTerm (.there η₀) ls psV majV).subst
            (fun v => substFamAxM T.toFamMap (Subst.extend ps maj v)) := by
        rw [Inductive.IsStructure.rebuildTerm_subst]
        congr 1
        · funext p; exact (congrArg (substFamAxM T.toFamMap) (Subst.extend_castSucc ps maj p)).symm
        · simp [majV, Subst.extend_last]
      rw [hsub1, ← h1, ← substFamAxM_subst, substFamAxM_of_prefix, h2, hsub2]
    simp only [substFamAxM_ind,
      unstepFamAxHead_base] at ihmaj ihreb ⊢
    rw [hreb] at ihreb ⊢
    exact DefeqR.etaStruct hs1 (fun p => hpt p ▸ ihps p) ihmaj ihreb trivial
  | proofIrrel _ _ _ ihp ih1 ih2 =>
    exact .proofIrrel ihp ih1 ih2
  | @iota n Γ ι' η s c ls u ps ms mins fds recFds hal _ _ _ _ _ _ _ _ _
      ihps ihms ihmins ihf ihr iht ihl ihra =>
    exact translate_iota T hal ihps ihms ihmins ihf ihr iht ihl ihra
  | @auxIota n Γ ι' η a c ls u ps ms mins fds recFds hal _ _ _ _ _ _ _ _ _
      ihps ihms ihmins ihf ihr iht ihl ihra =>
    exact translate_auxIota T hal ihps ihms ihmins ihf ihr iht ihl ihra
  | @delta n nl Γ η ls l _ _ _ iht ihv =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hget := famAxEnvAux_get_base E₀ I.params T.indices I.level kf (Nat.le_refl _) η₀
    have hct : ((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).constType =
        (E₀.get η₀).constType.map (famAxPrefix ζ₀ ι.nlevels kf) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hval : ((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).defValue =
        (E₀.get η₀).defValue.map (famAxPrefix ζ₀ ι.nlevels kf) := by
      rw [hget]; cases E₀.get η₀; rfl
    have hct1 : ((E₀.snoc (.inductive I)).get (.there η₀)).constType =
        (E₀.get η₀).constType.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).constType = _; cases E₀.get η₀; rfl
    have hval1 : ((E₀.snoc (.inductive I)).get (.there η₀)).defValue =
        (E₀.get η₀).defValue.map (.step .refl) := by
      change ((E₀.get η₀).map (.step .refl)).defValue = _; cases E₀.get η₀; rfl
    have htyEq : substFamAxM T.toFamMap (((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).constType{ls}.wkClosed (n := n)) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).constType{ls}.wkClosed (n := n) := by
      rw [hct, hct1, Expr.wkClosed_eq_rename, ← substFamAxM_rename, ← substFamAxM_instL,
        substFamAxM_of_prefix, Expr.wkClosed_eq_rename]
    have hvEq : substFamAxM T.toFamMap (((T.env).get
        (η₀.map (famAxPrefix ζ₀ ι.nlevels kf))).defValue{ls}.wkClosed (n := n)) =
        ((E₀.snoc (.inductive I)).get (.there η₀)).defValue{ls}.wkClosed (n := n) := by
      rw [hval, hval1, Expr.wkClosed_eq_rename, ← substFamAxM_rename, ← substFamAxM_instL,
        substFamAxM_of_prefix, Expr.wkClosed_eq_rename]
    simp only [substFamAxM_const, classifyFamAxHead_base]
    rw [htyEq] at iht ihv ⊢
    rw [hvEq] at ihv ⊢
    exact DefeqR.delta iht ihv trivial
  | @quotDF n Γ η l α₁ α₂ r₁ r₂ _ _ _ ihα ihr =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    simp only [substFamAxM_sort, substFamAxM_quot, unstepFamAxHead_base]
    exact DefeqR.quotDF ihα (substFamAxM_quotRelType T.toFamMap α₁ ▸ ihr) trivial
  | @quotMkDF n Γ η l α₁ α₂ r₁ r₂ a₁ a₂ _ _ _ _ ihα ihr iha =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    simp only [substFamAxM_quot, substFamAxM_quotMk,
      unstepFamAxHead_base]
    exact DefeqR.quotMkDF ihα (substFamAxM_quotRelType T.toFamMap α₁ ▸ ihr) iha trivial
  | @quotLiftDF n Γ η l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ _ _ _ _ _ _ _
      ihα ihr ihβ ihf ihh iha =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    simp only [substFamAxM_quot, substFamAxM_quotLift, substFamAxM_forallE, unstepFamAxHead_base, substFamAxM_wk] at ihf iha ⊢
    exact DefeqR.quotLiftDF ihα (substFamAxM_quotRelType T.toFamMap α₁ ▸ ihr) ihβ ihf
      (substFamAxM_quotCompatType T.toFamMap η₀ l₂ α₁ r₁ β₁ f₁ ▸ ihh) iha trivial
  | @quotIndDF n Γ η l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ _ _ _ _ _ _ _
      ihα ihr ihβ ihf iha ihres =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    have hmot : substFamAxM T.toFamMap (Quot.motiveType (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) l α₁ r₁) =
        Quot.motiveType (.there η₀) l (substFamAxM T.toFamMap α₁) (substFamAxM T.toFamMap r₁) := by
      simp [Quot.motiveType, substFamAxM_sort, substFamAxM_quot, substFamAxM_forallE, unstepFamAxHead_base]
    have hmin : substFamAxM T.toFamMap (Quot.minorType (η₀.map (famAxPrefix ζ₀ ι.nlevels kf)) l α₁ r₁ β₁) =
        Quot.minorType (.there η₀) l (substFamAxM T.toFamMap α₁) (substFamAxM T.toFamMap r₁) (substFamAxM T.toFamMap β₁) := by
      simp [Quot.minorType, substFamAxM_var, substFamAxM_quotMk,
      substFamAxM_app, substFamAxM_forallE, unstepFamAxHead_base]
    simp only [substFamAxM_sort, substFamAxM_quot, substFamAxM_quotInd, substFamAxM_app, unstepFamAxHead_base] at iha ihres ⊢
    exact DefeqR.quotIndDF ihα (substFamAxM_quotRelType T.toFamMap α₁ ▸ ihr) (hmot ▸ ihβ) (hmin ▸ ihf)
      iha ihres trivial
  | @quotIota n Γ η l₁ l₂ α r β f h a _ _ _ _ _ _ _ _ _
      ihα ihr ihβ ihf ihh iha ihl ihra =>
    obtain ⟨η₀, rfl⟩ := unstepFamAxHead (by intro h; cases h) η
    simp only [substFamAxM_quotMk,
      substFamAxM_quotLift, substFamAxM_app, substFamAxM_forallE, unstepFamAxHead_base, substFamAxM_wk] at ihf ihl ihra ⊢
    exact DefeqR.quotIota ihα (substFamAxM_quotRelType T.toFamMap α ▸ ihr) ihβ ihf
      (substFamAxM_quotCompatType T.toFamMap η₀ l₂ α r β f ▸ ihh) iha ihl ihra trivial

/-- `TypeEq` transport from `famAxEnv` into `TypeEqNoRec E₀ I`. -/
theorem famAxTarget_to_typeEqNoRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {kf : Nat} (T : FamTarget E₀ I kf)
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ι.nlevels kf) ℓ 0 n}
    {t₁ t₂ : Expr (famAxSigs ζ₀ ι.nlevels kf) ℓ n}
    (h : T.env[Γ] ⊢ t₁ ≡ t₂ typ) :
    TypeEqNoRec E₀ I (substFamAxCtxM T.toFamMap Γ)
      (substFamAxM T.toFamMap t₁) (substFamAxM T.toFamMap t₂) := by
  induction h with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u, famAxTarget_to_noRec T hd⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact .tail ih ⟨u, famAxTarget_to_noRec T hd⟩

/-- `TeleWF` transport from `famAxEnv` into `TeleWFNoRec E₀ I`. -/
theorem famAxTarget_to_teleWFNoRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {kf : Nat} (T : FamTarget E₀ I kf)
    {ℓ a b : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx (famAxSigs ζ₀ ι.nlevels kf) ℓ 0 a}
    {Δ : Ctx (famAxSigs ζ₀ ι.nlevels kf) ℓ a b}
    (h : TeleWF T.env P Γ Δ) :
    TeleWFNoRec E₀ I P (substFamAxCtxM T.toFamMap Γ) (substFamAxCtxM T.toFamMap Δ) := by
  induction h with
  | nil =>
    simp only [substFamAxCtxM]
    exact Tele.Forall.nil
  | snoc _ ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    change TeleWFNoRec E₀ I P (substFamAxCtxM T.toFamMap Γ) ((substFamAxCtxM T.toFamMap _).snoc _)
    refine .snoc ih ⟨u, hPu, ?_⟩
    have h1 := famAxTarget_to_noRec T hty
    rw [substFamAxCtxM_append] at h1
    exact h1

/-- Primary (`k = ι.nsorts`) typed family target (`World 2`). -/
def famTargetPrimary {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) I.params (I.indices s)) :
    FamTarget E₀ I ι.nsorts where
  toFamMap := famMapPrimary E₀ I
  term_noRec_typed := fun s {_ _} Γ ls => famIndTerm_noRec_typed hp hi Γ s ls

/-- Backwards-compatible primary (`k = ι.nsorts`) `Defeq → DefeqNoRec` bridge. -/
theorem famAx_to_noRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    {ℓ n : Nat} {Γ : Ctx (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ 0 n}
    {e₁ e₂ t : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ℓ n}
    (h : (famAxEnv E₀ I.params I.indices I.level)[Γ] ⊢ e₁ ≡ e₂ : t) :
    DefeqNoRec E₀ I (substFamAxCtx E₀ I Γ)
      (substFamAx E₀ I e₁) (substFamAx E₀ I e₂) (substFamAx E₀ I t) :=
  famAxTarget_to_noRec (famTargetPrimary hp hi) h

/-! ### 5. β-Saturation of `famIndTerm` and `CtxEquivNoRec` / `TeleEquivNoRec` Transport -/

/-- General β-saturation of a closed telescope λ-abstraction `(Δ.lam body).wkClosed.apps xs`
in `DefeqR E K` (holds for `DefeqNoRec` without `EnvWF` or inversion). -/
theorem ctx_lam_wkClosed_apps_beta_R {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ 0 k) (body ret : Expr ζ ℓ k) {uRet : Level ℓ}
      (xs : Fin k → Expr ζ ℓ n),
      TeleWFR E K (fun _ => True) .nil Δ →
      DefeqR E K Δ ret ret (.sort uRet) →
      DefeqR E K Δ body body ret →
      SubstWFR E K Δ Γ xs →
      DefeqR E K Γ (((Δ.lam body).wkClosed (n := n)).apps xs) (body.subst xs) (ret.subst xs)
  | 0, .nil, body, ret, _, xs, _, _, hBody, hxs => by
    have hsub := hBody.substitution hxs
    have hwk : body.wkClosed (n := n) = body.subst xs := by
      rw [← Expr.subst_closed (σ := xs)]
    simpa [Ctx.lam, Expr.apps_zero, hwk] using hsub
  | m + 1, .snoc Δ' A, body, ret, uRet, xs, hΔ, hRet, hBody, hxs => by
    cases hΔ with
    | snoc hΔ' hA =>
      obtain ⟨uA, _, hATy⟩ := hA
      have hATy : DefeqR E K Δ' A A (.sort uA) := by simpa using hATy
      let xs' : Subst ζ ℓ m n := fun i => xs i.castSucc
      let a : Expr ζ ℓ n := xs (Fin.last m)
      have hxsEq : xs = Subst.extend xs' a := by
        funext v
        cases v using Fin.lastCases with
        | last => simp [Subst.extend, a]
        | cast i => simp [Subst.extend, xs']
      have hxsExt : SubstWFR E K (Δ'.snoc A) Γ (Subst.extend xs' a) := hxsEq ▸ hxs
      have hxs' : SubstWFR E K Δ' Γ xs' := fun v => by
        have hv := hxsExt v.castSucc
        rw [Ctx.get_snoc _ _ _ (Nat.ne_of_lt v.isLt), Expr.wk_subst_extend] at hv
        simpa [Subst.extend] using hv
      have ha : DefeqR E K Γ a a (A.subst xs') := by
        have hv := hxsExt (Fin.last m)
        rw [Ctx.get_last, Expr.wk_subst_extend] at hv
        simpa [Subst.extend] using hv
      have hAppL : DefeqR E K Γ
          (((Δ'.lam (Expr.lam A body)).wkClosed (n := n)).apps xs')
          ((Expr.lam A body).subst xs')
          ((Expr.forallE A ret).subst xs') :=
        ctx_lam_wkClosed_apps_beta_R Δ' (Expr.lam A body) (Expr.forallE A ret) xs'
          hΔ' (.forallEDF hATy hRet hRet) (.lamDF hATy hRet hRet hBody hBody) hxs'
      have hATy' : DefeqR E K Γ (A.subst xs') (A.subst xs') (.sort uA) :=
        hATy.substitution hxs'
      have hLift : SubstWFR E K (Δ'.snoc A) (Γ.snoc (A.subst xs')) xs'.lift :=
        hxs'.lift ⟨uA, hATy⟩
      have hRet' : DefeqR E K (Γ.snoc (A.subst xs')) (ret.subst xs'.lift) (ret.subst xs'.lift) (.sort uRet) :=
        hRet.substitution hLift
      have hBody' : DefeqR E K (Γ.snoc (A.subst xs')) (body.subst xs'.lift) (body.subst xs'.lift) (ret.subst xs'.lift) :=
        hBody.substitution hLift
      have hInstEq : ∀ e : Expr ζ ℓ (m + 1), (e.subst xs'.lift).inst a = e.subst xs := fun e => by
        rw [Expr.inst, Expr.subst_subst, hxsEq]
        congr 1; funext v
        cases v using Fin.lastCases with
        | last => simp [Subst.comp, Subst.lift_last, Subst.extend_last, Expr.subst_var]
        | cast i =>
          simp only [Subst.comp, Subst.lift, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
          rw [Expr.wk_subst_extend, Expr.subst_id]
          simp [Subst.extend]
      have hRetSub : DefeqR E K Γ (ret.subst xs) (ret.subst xs) (.sort uRet) :=
        hRet.substitution hxs
      have hBodySub : DefeqR E K Γ (body.subst xs) (body.subst xs) (ret.subst xs) :=
        hBody.substitution hxs
      have hStep1 : DefeqR E K Γ
          ((((Δ'.lam (Expr.lam A body)).wkClosed (n := n)).apps xs').app a)
          ((Expr.lam (A.subst xs') (body.subst xs'.lift)).app a)
          ((ret.subst xs'.lift).inst a) :=
        DefeqR.appDF hATy' hRet' hAppL ha (by rw [hInstEq]; exact hRetSub)
      have hStep2 : DefeqR E K Γ
          ((Expr.lam (A.subst xs') (body.subst xs'.lift)).app a)
          ((body.subst xs'.lift).inst a)
          ((ret.subst xs'.lift).inst a) :=
        DefeqR.beta hATy' hRet' hBody' ha
          (by rw [hInstEq]; exact hRetSub)
          (by rw [hInstEq, hInstEq]; exact hBodySub)
      have hComb := hStep1.trans hStep2
      rw [hInstEq body, hInstEq ret] at hComb
      have hAppsSnoc : (((Δ'.snoc A).lam body).wkClosed (n := n)).apps xs =
          (((Δ'.lam (Expr.lam A body)).wkClosed (n := n)).apps xs').app a := by
        simp only [Ctx.lam, Tele.foldr, Expr.apps, Fin.foldl_succ_last, xs', a]
      rwa [hAppsSnoc]

/-- **β-saturation of `famIndTerm` in `DefeqNoRec`:** applying the family-axiom translation
`(famIndTerm E₀ I s ls).wkClosed` to well-typed parameters `ps` and indices `is` β-reduces
definitionally to the bare inductive type former `.ind .here s ls ps is` at `.sort I.level{ls}`,
using only `TeleWF` of `I.params` and `I.indices` (no `InductiveBlockWF` needed). -/
theorem famIndTerm_apps_defeqNoRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (s : Fin ι.nsorts) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (hps : ∀ p, DefeqNoRec E₀ I Γ (ps p) (ps p)
      (((E₀.snoc (.inductive I)).get .here).block.paramType ls ps p))
    (his : ∀ i, DefeqNoRec E₀ I Γ (is i) (is i)
      (((E₀.snoc (.inductive I)).get .here).block.indexType ls s ps is i)) :
    DefeqNoRec E₀ I Γ
      (((famIndTerm E₀ I s ls).wkClosed (n := n)).apps (Fin.append ps is))
      (.ind .here s ls ps is)
      (.sort I.level{ls}) := by
  let pStep : ζ₀ ⟶ ζ₀.snoc (.inductive ι) := .step .refl
  have harg0 : TeleWF E₀ (fun _ => True) .nil (I.params ++ I.indices s) :=
    hp.append (by simpa using hi s)
  have harg : TeleWF E₀ (fun _ => True) .nil ((I.params ++ I.indices s){ls}) := by
    simpa using harg0.instLevel (Q := fun _ => True) ls (fun _ => trivial)
  have hargNoRec : TeleWFNoRec E₀ I (fun _ => True) .nil
      (((I.params ++ I.indices s){ls}).map pStep) := by
    simpa [Ctx.map] using teleWF_map_noRec (I := I) harg
  have htele : (((E₀.snoc (.inductive I)).get .here).block.argTele s){ls} =
      ((I.params ++ I.indices s){ls}).map pStep := by
    change ((I.map pStep).argTele s){ls} = _
    simp [Inductive.argTele, Inductive.map, Ctx.map_append, Ctx.map_instL]
  have hgetVar := ctxWF_noRec_var hargNoRec
  have hpsV : ∀ p : Fin ι.nparams,
      DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
        (.var ⟨p.val, by omega⟩) (.var ⟨p.val, by omega⟩)
        (((E₀.snoc (.inductive I)).get .here).block.paramType ls
          (fun q => .var ⟨q.val, by omega⟩) p) := fun p => by
    have hv := hgetVar ⟨p.val, by omega⟩
    have hget : (((I.params ++ I.indices s){ls}).map pStep).get ⟨p.val, by omega⟩ =
        ((E₀.snoc (.inductive I)).get .here).block.paramType ls
          (fun q => .var ⟨q.val, by omega⟩) p := by
      rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL,
        Ctx.entry_append_left I.params (I.indices s) (Nat.zero_le _) p.isLt (by omega)]
      unfold Inductive.paramType
      change (((I.params.entry (Nat.zero_le _) p.isLt){ls}).map pStep).subst _ =
        (((I.params.map pStep).entry (Nat.zero_le _) p.isLt){ls}).subst _
      rw [← Ctx.entry_map, Expr.map_instL]; rfl
    rwa [hget] at hv
  have hisV : ∀ i : Fin (ι.nindices s),
      DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
        (.var ⟨ι.nparams + i.val, by omega⟩) (.var ⟨ι.nparams + i.val, by omega⟩)
        (((E₀.snoc (.inductive I)).get .here).block.indexType ls s
          (fun q => .var ⟨q.val, by omega⟩)
          (fun j => .var ⟨ι.nparams + j.val, by omega⟩) i) := fun i => by
    have hv := hgetVar ⟨ι.nparams + i.val, by omega⟩
    have hget : (((I.params ++ I.indices s){ls}).map pStep).get ⟨ι.nparams + i.val, by omega⟩ =
        ((E₀.snoc (.inductive I)).get .here).block.indexType ls s
          (fun q => .var ⟨q.val, by omega⟩)
          (fun j => .var ⟨ι.nparams + j.val, by omega⟩) i := by
      rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL]
      dsimp only
      rw [Ctx.entry_append_right I.params (I.indices s) (Nat.zero_le _) (by omega) (by omega)]
      unfold Inductive.indexType
      rw [Ctx.proj_eq_entry]
      change ((((I.indices s).entry (by omega) (by omega)){ls}).map pStep).subst _ =
        ((((I.indices s).map pStep).entry (by omega) (by omega)){ls}).subst _
      rw [← Ctx.entry_map, Expr.map_instL]
      congr 1; funext v
      cases v using Fin.addCases with
      | left q => simp [Fin.append_left]
      | right j => simp [Fin.append_right]
    rwa [hget] at hv
  have hind : DefeqNoRec E₀ I (((I.params ++ I.indices s){ls}).map pStep)
      (.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩))
      (.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩))
      (.sort I.level{ls}) :=
    DefeqR.indDF (E := E₀.snoc (.inductive I)) (K := .noRec) hpsV hisV rfl
  have hxs : SubstWFR (E₀.snoc (.inductive I)) .noRec
      (((I.params ++ I.indices s){ls}).map pStep) Γ (Fin.append ps is) := fun v => by
    cases v using Fin.addCases with
    | left p =>
      have hp' := hps p
      have hty : ((((I.params ++ I.indices s){ls}).map pStep).get (Fin.castAdd (ι.nindices s) p)).subst
          (Fin.append ps is) = ((E₀.snoc (.inductive I)).get .here).block.paramType ls ps p := by
        rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL,
          Ctx.entry_append_left I.params (I.indices s) (Nat.zero_le _) p.isLt (by omega),
          Expr.subst_subst]
        unfold Inductive.paramType
        change (((I.params.entry (Nat.zero_le _) p.isLt){ls}).map pStep).subst _ =
          (((I.params.map pStep).entry (Nat.zero_le _) p.isLt){ls}).subst _
        rw [← Ctx.entry_map, Expr.map_instL]
        congr 1; funext q
        simp only [Subst.comp, Expr.subst_var]
        exact Fin.append_left ps is (q.castLE p.isLt.le)
      rw [Fin.append_left, hty]
      exact hp'
    | right i =>
      have hi' := his i
      have hty : ((((I.params ++ I.indices s){ls}).map pStep).get (Fin.natAdd ι.nparams i)).subst
          (Fin.append ps is) = ((E₀.snoc (.inductive I)).get .here).block.indexType ls s ps is i := by
        rw [ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL, Expr.subst_subst]
        have heq := Ctx.entry_append_right I.params (I.indices s) (Nat.zero_le _)
          (Nat.le_add_right ι.nparams i.val) (Nat.add_lt_add_left i.isLt ι.nparams)
        change ((((I.params ++ I.indices s).entry (Nat.zero_le _)
            (Nat.add_lt_add_left i.isLt ι.nparams)){ls}).map pStep).subst _ = _
        rw [heq]
        unfold Inductive.indexType
        rw [Ctx.proj_eq_entry]
        change ((((I.indices s).entry (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt ι.nparams)){ls}).map pStep).subst _ =
          ((((I.indices s).map pStep).entry (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt ι.nparams)){ls}).subst _
        rw [← Ctx.entry_map, Expr.map_instL]
        congr 1; funext v
        cases v using Fin.addCases with
        | left q =>
          simp only [Subst.comp, Expr.subst_var, Fin.append_left]
          exact Fin.append_left ps is q
        | right j =>
          simp only [Subst.comp, Expr.subst_var, Fin.append_right]
          exact Fin.append_right ps is (j.castLE i.isLt.le)
      rw [Fin.append_right, hty]
      exact hi'
  have hbeta := ctx_lam_wkClosed_apps_beta_R
    (Δ := ((I.params ++ I.indices s){ls}).map pStep)
    (body := .ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩))
    (ret := .sort I.level{ls})
    (xs := Fin.append ps is)
    hargNoRec .sortDF hind hxs
  have hsubBody :
      (Expr.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩)).subst
        (Fin.append ps is) = .ind .here s ls ps is := by
    simp only [Expr.subst_ind, Expr.subst_var]
    congr 1
    · funext p; exact Fin.append_left ps is p
    · funext i; exact Fin.append_right ps is i
  have hterm : famIndTerm E₀ I s ls =
      (((I.params ++ I.indices s){ls}).map pStep).lam
        (.ind .here s ls (fun p => .var ⟨p.val, by omega⟩) (fun i => .var ⟨ι.nparams + i.val, by omega⟩)) := by
    simp [famIndTerm, HeadSpec.term, indHeadSpec, htele]
  rw [hterm]
  rw [hsubBody] at hbeta
  exact hbeta

/-- Retyping a `DefeqNoRec` judgment along a `TypeEqNoRec` chain. -/
theorem typeEqNoRec_retype {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) (he : DefeqNoRec E₀ I Γ e₁ e₂ A) :
    DefeqNoRec E₀ I Γ e₁ e₂ B := by
  induction hAB with
  | single d =>
    obtain ⟨_, hd⟩ := d
    exact DefeqR.defeqDF hd he
  | tail _ d ih =>
    obtain ⟨_, hd⟩ := d
    exact DefeqR.defeqDF hd ih

/-- Symmetry of `TypeEqNoRec`. -/
theorem typeEqNoRec_symm {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) : TypeEqNoRec E₀ I Γ B A := by
  induction hAB with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u, hd.symm⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact Relation.TransGen.trans (.single ⟨u, hd.symm⟩) ih

/-- Transitivity of `TypeEqNoRec`. -/
theorem typeEqNoRec_trans {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A B C : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) (hBC : TypeEqNoRec E₀ I Γ B C) :
    TypeEqNoRec E₀ I Γ A C :=
  Relation.TransGen.trans hAB hBC

/-- Weakening of `TypeEqNoRec` by one binder. -/
theorem typeEqNoRec_wk {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (t : Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) : TypeEqNoRec E₀ I (Γ.snoc t) A.wk B.wk := by
  induction hAB with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u, by simpa [Expr.wk] using hd.wk t⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact .tail ih ⟨u, by simpa [Expr.wk] using hd.wk t⟩

/-- Substitution along `SubstWFR` for `TypeEqNoRec`. -/
theorem typeEqNoRec_substitution {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat}
    {Γ₁ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 m}
    {σ : Subst (ζ₀.snoc (.inductive ι)) ℓ n m}
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hσ : SubstWFR (E₀.snoc (.inductive I)) .noRec Γ₁ Γ₂ σ)
    (hAB : TypeEqNoRec E₀ I Γ₁ A B) :
    TypeEqNoRec E₀ I Γ₂ (A.subst σ) (B.subst σ) := by
  induction hAB with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u, by simpa only [Expr.subst_sort] using hd.substitution hσ⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact .tail ih ⟨u, by simpa only [Expr.subst_sort] using hd.substitution hσ⟩

/-- Right endpoint of `TypeEqNoRec` is a well-formed type in `DefeqNoRec`. -/
theorem typeEqNoRec_right_isType {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) :
    ∃ u, DefeqNoRec E₀ I Γ B B (.sort u) := by
  cases hAB with
  | single d => obtain ⟨u, hd⟩ := d; exact ⟨u, hd.right⟩
  | tail _ d => obtain ⟨u, hd⟩ := d; exact ⟨u, hd.right⟩

/-- Binder-by-binder `TypeEqNoRec` equivalence between two well-formed contexts of the same length. -/
inductive CtxEquivNoRec {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ : Nat} :
    {n : Nat} → Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n → Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n → Prop where
  | nil : CtxEquivNoRec E₀ I .nil .nil
  | snoc {n : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
      {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n} :
      CtxEquivNoRec E₀ I Γ₁ Γ₂ →
      TypeEqNoRec E₀ I Γ₁ A B →
      CtxEquivNoRec E₀ I (Γ₁.snoc A) (Γ₂.snoc B)

/-- Reflexivity of `CtxEquivNoRec` on any `TeleWFNoRec`-well-formed context. -/
theorem CtxEquivNoRec.of_teleWF {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {P : Level ℓ → Prop} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (h : TeleWFNoRec E₀ I P .nil Γ) : CtxEquivNoRec E₀ I Γ Γ := by
  induction h with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, _, hty⟩ := ht
    exact .snoc ih (.single ⟨u, by simpa using hty⟩)

/-- Extending a `CtxEquivNoRec` with a well-formed identical telescope suffix. -/
theorem CtxEquivNoRec.append_wf {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {P : Level ℓ → Prop}
    {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (h : CtxEquivNoRec E₀ I Γ₁ Γ₂) (hΔ : TeleWFNoRec E₀ I P Γ₁ Δ) :
    CtxEquivNoRec E₀ I (Γ₁ ++ Δ) (Γ₂ ++ Δ) := by
  induction hΔ with
  | nil => exact h
  | snoc _ ht ih =>
    obtain ⟨u, _, hty⟩ := ht
    exact .snoc ih (.single ⟨u, hty⟩)

/-- Any `CtxEquivNoRec E₀ I Γ₁ Γ₂` makes `Subst.id` well-typed from `Γ₁` into `Γ₂` in `DefeqNoRec`. -/
theorem CtxEquivNoRec.substId {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (h : CtxEquivNoRec E₀ I Γ₁ Γ₂) :
    SubstWFR (E₀.snoc (.inductive I)) .noRec Γ₁ Γ₂ Subst.id := by
  induction h with
  | nil => intro v; exact v.elim0
  | @snoc m Γ₁ Γ₂ A B _ hAB ih =>
    intro v
    cases v using Fin.lastCases with
    | last =>
      have hAB₂ : TypeEqNoRec E₀ I Γ₂ A B := by
        simpa [Expr.subst_id] using typeEqNoRec_substitution ih hAB
      obtain ⟨u, hB⟩ := typeEqNoRec_right_isType hAB₂
      have hBwk : DefeqNoRec E₀ I (Γ₂.snoc B) B.wk B.wk (.sort u) := by
        simpa [Expr.wk] using hB.wk B
      have hvar : DefeqNoRec E₀ I (Γ₂.snoc B) (.var (Fin.last m)) (.var (Fin.last m)) B.wk := by
        simpa [Ctx.get_last] using
          (DefeqR.var (E := E₀.snoc (.inductive I)) (K := .noRec) (Γ := Γ₂.snoc B) (v := Fin.last m)
            (by simpa [Ctx.get_last] using hBwk))
      have hBAwk : TypeEqNoRec E₀ I (Γ₂.snoc B) B.wk A.wk :=
        typeEqNoRec_wk B (typeEqNoRec_symm hAB₂)
      have hres := typeEqNoRec_retype hBAwk hvar
      rw [Ctx.get_last, Expr.subst_id]
      exact hres
    | cast i =>
      have hi := ih i
      rw [Expr.subst_id] at hi
      have hwk : DefeqNoRec E₀ I (Γ₂.snoc B) (.var i.castSucc) (.var i.castSucc) (Γ₁.get i).wk := by
        simpa [Subst.id, Expr.wk] using hi.wk B
      rw [Ctx.get_snoc Γ₁ A i.castSucc (Nat.ne_of_lt i.isLt), Expr.subst_id]
      exact hwk

/-- Context-conversion transport for `DefeqNoRec`. -/
theorem defeqNoRec_ctxEquiv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {e₁ e₂ T : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hCtx : CtxEquivNoRec E₀ I Γ₁ Γ₂) (hd : DefeqNoRec E₀ I Γ₁ e₁ e₂ T) :
    DefeqNoRec E₀ I Γ₂ e₁ e₂ T := by
  simpa [Expr.subst_id] using hd.substitution hCtx.substId

/-- Context-conversion transport for `TypeEqNoRec`. -/
theorem typeEqNoRec_ctxEquiv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hCtx : CtxEquivNoRec E₀ I Γ₁ Γ₂) (ht : TypeEqNoRec E₀ I Γ₁ A B) :
    TypeEqNoRec E₀ I Γ₂ A B := by
  simpa [Expr.subst_id] using typeEqNoRec_substitution hCtx.substId ht

/-- Context-conversion transport for `TeleWFNoRec`. -/
theorem teleWFNoRec_ctxEquiv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {P : Level ℓ → Prop}
    {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (hCtx : CtxEquivNoRec E₀ I Γ₁ Γ₂) (hΔ : TeleWFNoRec E₀ I P Γ₁ Δ) :
    TeleWFNoRec E₀ I P Γ₂ Δ := by
  induction hΔ with
  | nil => exact .nil
  | snoc hΔ' ht ih =>
    obtain ⟨u, hPu, hty⟩ := ht
    exact .snoc ih ⟨u, hPu, defeqNoRec_ctxEquiv (hCtx.append_wf hΔ') hty⟩

/-- Binder-by-binder `TypeEqNoRec` equivalence between two telescopes over `Γ`. -/
inductive TeleEquivNoRec {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) {ℓ n : Nat}
    (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n) :
    {m : Nat} → Ctx (ζ₀.snoc (.inductive ι)) ℓ n m → Ctx (ζ₀.snoc (.inductive ι)) ℓ n m → Prop where
  | nil : TeleEquivNoRec E₀ I Γ .nil .nil
  | snoc {m : Nat} {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
      {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ m} :
      TeleEquivNoRec E₀ I Γ Δ₁ Δ₂ →
      TypeEqNoRec E₀ I (Γ ++ Δ₁) A B →
      TeleEquivNoRec E₀ I Γ (Δ₁.snoc A) (Δ₂.snoc B)

/-- Reflexivity of `TeleEquivNoRec` on any `TeleWFNoRec`-well-formed telescope. -/
theorem TeleEquivNoRec.of_teleWF {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (hΔ : TeleWFNoRec E₀ I P Γ Δ) : TeleEquivNoRec E₀ I Γ Δ Δ := by
  induction hΔ with
  | nil => exact .nil
  | snoc _ ht ih =>
    obtain ⟨u, _, hty⟩ := ht
    exact .snoc ih (.single ⟨u, hty⟩)

/-- Appending a `TeleEquivNoRec` to a `CtxEquivNoRec` produces a `CtxEquivNoRec`. -/
theorem TeleEquivNoRec.toCtxEquiv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (hΓ : CtxEquivNoRec E₀ I Γ₁ Γ₂) (hΔ : TeleEquivNoRec E₀ I Γ₁ Δ₁ Δ₂) :
    CtxEquivNoRec E₀ I (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂) := by
  induction hΔ with
  | nil => exact hΓ
  | snoc _ hAB ih => exact .snoc ih hAB

/-- Transport `TeleWFNoRec E₀ I (fun _ => True)` across equivalent base contexts and telescopes. -/
theorem teleWFNoRec_of_teleEquiv {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {Γ₁ Γ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (hΓ : CtxEquivNoRec E₀ I Γ₁ Γ₂) (hΔ : TeleEquivNoRec E₀ I Γ₁ Δ₁ Δ₂)
    (hWF : TeleWFNoRec E₀ I (fun _ => True) Γ₁ Δ₁) :
    TeleWFNoRec E₀ I (fun _ => True) Γ₂ Δ₂ := by
  induction hΔ with
  | nil => exact .nil
  | snoc hΔ' hAB ih =>
    cases hWF with
    | snoc hWF' _ =>
      obtain ⟨u, hB⟩ := typeEqNoRec_right_isType hAB
      exact .snoc (ih hWF') ⟨u, trivial, defeqNoRec_ctxEquiv (hΔ'.toCtxEquiv hΓ) hB⟩

/-! ### 6. Extended (`nsorts + nnested`) Family Target (`World 1`) & `TypeEqNoRec` Pi Congruence -/

/-- Universe instantiation for `TypeEqNoRec`. -/
theorem typeEqNoRec_instL {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ₁ ℓ₂ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ₁ 0 n}
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ₁ n} (ls : Param ℓ₁ → Level ℓ₂)
    (hAB : TypeEqNoRec E₀ I Γ A B) :
    TypeEqNoRec E₀ I Γ{ls} A{ls} B{ls} := by
  induction hAB with
  | single d =>
    obtain ⟨u, hd⟩ := d
    exact .single ⟨u{ls}, by simpa [Expr.inst_sort] using hd.instLevel ls⟩
  | tail _ d ih =>
    obtain ⟨u, hd⟩ := d
    exact .tail ih ⟨u{ls}, by simpa [Expr.inst_sort] using hd.instLevel ls⟩

/-- Left endpoint of `TypeEqNoRec` is a well-formed type in `DefeqNoRec`. -/
theorem typeEqNoRec_left_isType {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A B : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    (hAB : TypeEqNoRec E₀ I Γ A B) :
    ∃ u, DefeqNoRec E₀ I Γ A A (.sort u) :=
  typeEqNoRec_right_isType (typeEqNoRec_symm hAB)

/-- One-binder `Π`-congruence in `TypeEqNoRec` (domain + codomain). -/
theorem typeEqNoRec_forallE {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {A₁ A₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ n}
    {B₁ B₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)}
    (hA : TypeEqNoRec E₀ I Γ A₁ A₂) (hB : TypeEqNoRec E₀ I (Γ.snoc A₁) B₁ B₂) :
    TypeEqNoRec E₀ I Γ (.forallE A₁ B₁) (.forallE A₂ B₂) := by
  have hDom : ∀ {X Y : Expr (ζ₀.snoc (.inductive ι)) ℓ n},
      TypeEqNoRec E₀ I Γ X Y →
      (∃ u, DefeqNoRec E₀ I (Γ.snoc X) B₁ B₁ (.sort u)) →
      TypeEqNoRec E₀ I Γ (.forallE X B₁) (.forallE Y B₁) := by
    intro X Y hXY hBX
    induction hXY with
    | single d =>
      obtain ⟨uX, hd⟩ := d
      obtain ⟨uB, hB1⟩ := hBX
      have hB2 := DefeqR.snocConv hd hB1
      exact .single ⟨Level.imax uX uB, DefeqR.forallEDF hd hB1 hB2⟩
    | @tail M N hXM d ih =>
      obtain ⟨uM, hd⟩ := d
      obtain ⟨uB, hB1⟩ := hBX
      have hBM : DefeqNoRec E₀ I (Γ.snoc M) B₁ B₁ (.sort uB) := by
        clear ih hd
        induction hXM with
        | single d0 => obtain ⟨_, hd0⟩ := d0; exact DefeqR.snocConv hd0 hB1
        | tail _ d0 ih0 => obtain ⟨_, hd0⟩ := d0; exact DefeqR.snocConv hd0 ih0
      have hBN := DefeqR.snocConv hd hBM
      exact .tail ih ⟨Level.imax uM uB, DefeqR.forallEDF hd hBM hBN⟩
  have hCod : ∀ {P Q : Expr (ζ₀.snoc (.inductive ι)) ℓ (n + 1)},
      TypeEqNoRec E₀ I (Γ.snoc A₂) P Q →
      TypeEqNoRec E₀ I Γ (.forallE A₂ P) (.forallE A₂ Q) := by
    intro P Q hPQ
    obtain ⟨uA, hA2⟩ := typeEqNoRec_right_isType hA
    induction hPQ with
    | single d =>
      obtain ⟨uB, hd⟩ := d
      exact .single ⟨Level.imax uA uB, DefeqR.forallEDF hA2 hd hd⟩
    | tail _ d ih =>
      obtain ⟨uB, hd⟩ := d
      exact .tail ih ⟨Level.imax uA uB, DefeqR.forallEDF hA2 hd hd⟩
  have hstep1 : ∀ {X Y : Expr (ζ₀.snoc (.inductive ι)) ℓ n} {u : Level ℓ},
      DefeqNoRec E₀ I Γ X Y (.sort u) →
      ∀ {C₁ C₂}, TypeEqNoRec E₀ I (Γ.snoc X) C₁ C₂ →
      TypeEqNoRec E₀ I (Γ.snoc Y) C₁ C₂ := by
    intro X Y u hXY C₁ C₂ hC
    induction hC with
    | single d => obtain ⟨w, hd⟩ := d; exact .single ⟨w, DefeqR.snocConv hXY hd⟩
    | tail _ d ih => obtain ⟨w, hd⟩ := d; exact .tail ih ⟨w, DefeqR.snocConv hXY hd⟩
  have hB_in_A2 : TypeEqNoRec E₀ I (Γ.snoc A₂) B₁ B₂ := by
    clear hCod hDom
    induction hA with
    | single d => obtain ⟨u, hd⟩ := d; exact hstep1 hd hB
    | tail _ d ih => obtain ⟨u, hd⟩ := d; exact hstep1 hd ih
  exact typeEqNoRec_trans (hDom hA (typeEqNoRec_left_isType hB)) (hCod hB_in_A2)

/-- Multi-binder telescope `Π`-congruence in `TypeEqNoRec`: equivalent telescopes `Δ₁ ≈ Δ₂` and
equivalent bodies `b₁ ≈ b₂` yield `TypeEqNoRec E₀ I Γ (Δ₁.pi b₁) (Δ₂.pi b₂)`. -/
theorem typeEqNoRec_pi_congr {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {ℓ n m : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    {Δ₁ Δ₂ : Ctx (ζ₀.snoc (.inductive ι)) ℓ n m}
    (hΔ : TeleEquivNoRec E₀ I Γ Δ₁ Δ₂) :
    ∀ {b₁ b₂ : Expr (ζ₀.snoc (.inductive ι)) ℓ m},
      TypeEqNoRec E₀ I (Γ ++ Δ₁) b₁ b₂ →
      TypeEqNoRec E₀ I Γ (Δ₁.pi b₁) (Δ₂.pi b₂) := by
  induction hΔ with
  | nil => intro _ _ hb; exact hb
  | snoc _ hAB ih =>
    intro b₁ b₂ hb
    exact ih (typeEqNoRec_forallE hAB hb)

/-- Closed η-expanded term for an auxiliary nested sort `a : Fin ι.nnested` over an `E₀`-typed
index telescope `auxIndices a`, translating World-1 auxiliary axioms to `sortType .here (.inr a)`. -/
def famAuxTerm {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (auxIndices : (a : Fin ι.nnested) → Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.auxNindices a))
    {ℓ : Nat} (a : Fin ι.nnested) (ls : Fin ι.nlevels → Level ℓ) :
    Expr (ζ₀.snoc (.inductive ι)) ℓ 0 :=
  (((I.params ++ auxIndices a){ls}).map (.step .refl)).lam
    (((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) ls
      (fun p => .var ⟨p.val, by omega⟩)
      (fun i => .var ⟨ι.nparams + i.val, by dsimp [IndSig.allNindices]; omega⟩))

theorem famAuxTerm_instL {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (auxIndices : (a : Fin ι.nnested) → Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.auxNindices a))
    {ℓ₁ ℓ₂ : Nat} (a : Fin ι.nnested) (ls : Fin ι.nlevels → Level ℓ₁)
    (ls' : Param ℓ₁ → Level ℓ₂) :
    (famAuxTerm E₀ I auxIndices a ls){ls'} = famAuxTerm E₀ I auxIndices a (fun j => (ls j){ls'}) := by
  unfold famAuxTerm
  rw [Ctx.lam_instL, Inductive.sortType_instL]
  simp only [Ctx.map_instL, Ctx.instL_instL]
  rfl

theorem auxParams_here_var {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    {ℓ n : Nat} (a : Fin ι.nnested) (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (q : Fin (I.auxSorts a).containerSig.nparams) :
    ((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls ps q =
      (((I.auxSorts a).params q){ls}).subst ps := by
  change ((((I.auxSorts a).params q).mapHead
      ((Sigs.Prefix.step (sig := .inductive ι) .refl).toHeadRen.liftSelf _)).instSelf .here){ls}.subst ps = _
  have h := Expr.instSelf_prefix_liftSelf (pre₀ := Sigs.Prefix.refl) ((I.auxSorts a).params q)
  have h1 : (((I.auxSorts a).params q).mapHead
      ((Sigs.Prefix.step (sig := .inductive ι) .refl).toHeadRen.liftSelf _)).instSelf .here =
      (I.auxSorts a).params q :=
    h.trans ((Expr.functor _ _).map_id_apply _ ((I.auxSorts a).params q))
  rw [h1]

/-- `famAuxTerm E₀ I auxIndices a ls` is well-typed in `DefeqNoRec E₀ I` using ONLY Stage-0
`TeleWF` of `I.params` and `auxIndices a`, World-2 `AuxSortWF.params` (`hauxParams`), container
index alignment (`hauxIdxEq`), and container level equality (`hlevelEq`) — zero circularity. -/
theorem famAuxTerm_noRec_typed {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (auxIndices : (a : Fin ι.nnested) → Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.auxNindices a))
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (a : Fin ι.nnested)
    (hauxIdx : TeleWF E₀ (fun _ => True) I.params (auxIndices a))
    (hauxParams : ∀ q : Fin (I.auxSorts a).containerSig.nparams,
      DefeqNoRec E₀ I (I.params.map (.step .refl))
        ((I.auxSorts a).params q) ((I.auxSorts a).params q)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
          (I.auxSorts a).levels (I.auxSorts a).params q))
    (hauxIdxEq : ∀ i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort),
      TypeEqNoRec E₀ I ((I.params ++ auxIndices a).map (.step .refl))
        (((I.params ++ auxIndices a).map (.step .refl)).get
          ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (I.auxSorts a).levels (I.auxSorts a).sort
          (fun q => ((I.auxSorts a).params q).subst (fun p => .var ⟨p.val, by omega⟩))
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i))
    (hlevelEq : (E₀.get (I.auxSorts a).head).block.level{(I.auxSorts a).levels} = I.level)
    {ℓ n : Nat} (Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n)
    (ls : Fin ι.nlevels → Level ℓ) :
    DefeqNoRec E₀ I Γ (famAuxTerm E₀ I auxIndices a ls).wkClosed
      (famAuxTerm E₀ I auxIndices a ls).wkClosed
      (((I.params ++ auxIndices a).pi (.sort I.level)).map (.step .refl)){ls}.wkClosed := by
  let pStep : ζ₀ ⟶ ζ₀.snoc (.inductive ι) := .step .refl
  have harg0 : TeleWF E₀ (fun _ => True) .nil (I.params ++ auxIndices a) :=
    hp.append (by simpa using hauxIdx)
  have harg : TeleWF E₀ (fun _ => True) .nil ((I.params ++ auxIndices a){ls}) := by
    simpa using harg0.instLevel (Q := fun _ => True) ls (fun _ => trivial)
  have hargNoRec : TeleWFNoRec E₀ I (fun _ => True) .nil
      (((I.params ++ auxIndices a){ls}).map pStep) := by
    simpa [Ctx.map] using teleWF_map_noRec (I := I) harg
  have hgetVar := ctxWF_noRec_var hargNoRec
  let Δ := ((I.params ++ auxIndices a){ls}).map pStep
  let subP : Subst (ζ₀.snoc (.inductive ι)) ℓ ι.nparams (ι.nparams + ι.auxNindices a) :=
    fun p => .var ⟨p.val, by omega⟩
  have hsubP : SubstWFR (E₀.snoc (.inductive I)) .noRec
      ((I.params.map pStep){ls}) Δ subP := fun p => by
    have hv := hgetVar ⟨p.val, by omega⟩
    have hty : (((I.params.map pStep){ls}).get p).subst subP = Δ.get ⟨p.val, by omega⟩ := by
      rw [ctx_get_eq_entry_subst, ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL,
        ← Ctx.entry_instL, ← Ctx.entry_map,
        Ctx.entry_append_left I.params (auxIndices a) (Nat.zero_le _) p.isLt (by omega),
        Expr.subst_subst]
      rw [Expr.map_instL]
      rfl
    rw [hty]; exact hv
  have hpsA : ∀ q : Fin (I.auxSorts a).containerSig.nparams,
      DefeqNoRec E₀ I Δ
        (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP q)
        (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP q)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
          (((E₀.snoc (.inductive I)).get .here).block.auxLevels a ls)
          (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP) q) := fun q => by
    have hq0 := (hauxParams q).instLevel ls
    have hq1 := hq0.substitution hsubP
    rw [auxParams_here_var]
    have hptEq :
        ((((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
          (I.auxSorts a).levels (I.auxSorts a).params q){ls}).subst subP =
        ((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
          (((E₀.snoc (.inductive I)).get .here).block.auxLevels a ls)
          (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP) q := by
      rw [Inductive.paramType_instL, Inductive.paramType_subst]
      congr 1
      funext r
      exact (auxParams_here_var E₀ I a ls subP r).symm
    rwa [hptEq] at hq1
  have hisA : ∀ i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort),
      DefeqNoRec E₀ I Δ
        (.var ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩)
        (.var ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (((E₀.snoc (.inductive I)).get .here).block.auxLevels a ls) (I.auxSorts a).sort
          (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP)
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i) := fun i => by
    have hv := hgetVar ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩
    have heq := typeEqNoRec_instL ls (hauxIdxEq i)
    have hΔEq : ((I.params ++ auxIndices a).map pStep){ls} = Δ := by
      simp [Δ, Ctx.map_instL]
    rw [hΔEq] at heq
    have hgetEq : (((I.params ++ auxIndices a).map pStep).get
        ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩){ls} =
        Δ.get ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩ := by
      rw [← hΔEq, Ctx.get_instL]
    rw [hgetEq] at heq
    have hitEq :
        ((((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (I.auxSorts a).levels (I.auxSorts a).sort
          (fun q => ((I.auxSorts a).params q).subst (fun p => .var ⟨p.val, by omega⟩))
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i)){ls} =
        ((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (((E₀.snoc (.inductive I)).get .here).block.auxLevels a ls) (I.auxSorts a).sort
          (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP)
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i := by
      rw [Inductive.indexType_instL]
      congr 1
      funext q
      change (((I.auxSorts a).params q).subst (fun p => .var ⟨p.val, by omega⟩)){ls} = _
      rw [auxParams_here_var, Expr.instL_subst]
      rfl
    rw [hitEq] at heq
    exact typeEqNoRec_retype heq hv
  have hind : DefeqNoRec E₀ I Δ
      (((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) ls subP
        (fun i => .var ⟨ι.nparams + i.val, by dsimp [IndSig.allNindices]; omega⟩))
      (((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) ls subP
        (fun i => .var ⟨ι.nparams + i.val, by dsimp [IndSig.allNindices]; omega⟩))
      (.sort I.level{ls}) := by
    have hraw := DefeqR.indDF (E := E₀.snoc (.inductive I)) (K := .noRec)
      (η := .there (I.auxSorts a).head) (s := (I.auxSorts a).sort)
      (ls := fun k => ((I.auxSorts a).levels k){ls}) hpsA hisA trivial
    have hlv : (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.level){
        fun k => ((I.auxSorts a).levels k){ls}} = I.level{ls} := by
      have hblkL : ((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.level =
          (E₀.get (I.auxSorts a).head).block.level := by
        change ((E₀.get (I.auxSorts a).head).map (.step .refl)).block.level = _
        cases E₀.get (I.auxSorts a).head; rfl
      rw [hblkL, ← Level.inst_inst, hlevelEq]
    rw [hlv] at hraw
    exact hraw
  have hclosed : DefeqNoRec E₀ I .nil (famAuxTerm E₀ I auxIndices a ls)
      (famAuxTerm E₀ I auxIndices a ls) (Δ.pi (.sort I.level{ls})) := by
    exact ctx_lam_typed_R (Γ := .nil) (Δ := Δ) hargNoRec .sortDF (by simpa [Δ] using hind)
  have hpiEq : Δ.pi (.sort I.level{ls}) =
      (((I.params ++ auxIndices a).pi (.sort I.level)).map pStep){ls} := by
    simp only [Δ]
    rw [Ctx.map_pi, Ctx.pi_instL]
    simp [Ctx.map_instL]
  rw [← hpiEq]
  exact hclosed.wkClosed (Γ := Γ)

/-- **β-saturation of `famAuxTerm` in `DefeqNoRec`:** applying `(famAuxTerm E₀ I auxIndices a ls).wkClosed`
to well-typed parameters `ps` and auxiliary indices `is` β-reduces definitionally to
`((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) ls ps is` at `.sort I.level{ls}`. -/
theorem famAuxTerm_apps_defeqNoRec {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (auxIndices : (a : Fin ι.nnested) → Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.auxNindices a))
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (a : Fin ι.nnested)
    (hauxIdx : TeleWF E₀ (fun _ => True) I.params (auxIndices a))
    (hauxParams : ∀ q : Fin (I.auxSorts a).containerSig.nparams,
      DefeqNoRec E₀ I (I.params.map (.step .refl))
        ((I.auxSorts a).params q) ((I.auxSorts a).params q)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
          (I.auxSorts a).levels (I.auxSorts a).params q))
    (hauxIdxEq : ∀ i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort),
      TypeEqNoRec E₀ I ((I.params ++ auxIndices a).map (.step .refl))
        (((I.params ++ auxIndices a).map (.step .refl)).get
          ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (I.auxSorts a).levels (I.auxSorts a).sort
          (fun q => ((I.auxSorts a).params q).subst (fun p => .var ⟨p.val, by omega⟩))
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i))
    (hlevelEq : (E₀.get (I.auxSorts a).head).block.level{(I.auxSorts a).levels} = I.level)
    {ℓ n : Nat} {Γ : Ctx (ζ₀.snoc (.inductive ι)) ℓ 0 n}
    (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (is : Fin (ι.auxNindices a) → Expr (ζ₀.snoc (.inductive ι)) ℓ n)
    (hxs : SubstWFR (E₀.snoc (.inductive I)) .noRec
      (((I.params ++ auxIndices a){ls}).map (.step .refl)) Γ (Fin.append ps is)) :
    DefeqNoRec E₀ I Γ
      (((famAuxTerm E₀ I auxIndices a ls).wkClosed (n := n)).apps (Fin.append ps is))
      (((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) ls ps is)
      (.sort I.level{ls}) := by
  let pStep : ζ₀ ⟶ ζ₀.snoc (.inductive ι) := .step .refl
  have harg0 : TeleWF E₀ (fun _ => True) .nil (I.params ++ auxIndices a) :=
    hp.append (by simpa using hauxIdx)
  have harg : TeleWF E₀ (fun _ => True) .nil ((I.params ++ auxIndices a){ls}) := by
    simpa using harg0.instLevel (Q := fun _ => True) ls (fun _ => trivial)
  have hargNoRec : TeleWFNoRec E₀ I (fun _ => True) .nil
      (((I.params ++ auxIndices a){ls}).map pStep) := by
    simpa [Ctx.map] using teleWF_map_noRec (I := I) harg
  let Δ := ((I.params ++ auxIndices a){ls}).map pStep
  let subP : Subst (ζ₀.snoc (.inductive ι)) ℓ ι.nparams (ι.nparams + ι.auxNindices a) :=
    fun p => .var ⟨p.val, by omega⟩
  have hgetVar := ctxWF_noRec_var hargNoRec
  have hsubP : SubstWFR (E₀.snoc (.inductive I)) .noRec
      ((I.params.map pStep){ls}) Δ subP := fun p => by
    have hv := hgetVar ⟨p.val, by omega⟩
    have hty : (((I.params.map pStep){ls}).get p).subst subP = Δ.get ⟨p.val, by omega⟩ := by
      rw [ctx_get_eq_entry_subst, ctx_get_eq_entry_subst, ← Ctx.entry_map, ← Ctx.entry_instL,
        ← Ctx.entry_instL, ← Ctx.entry_map,
        Ctx.entry_append_left I.params (auxIndices a) (Nat.zero_le _) p.isLt (by omega),
        Expr.subst_subst, Expr.map_instL]
      rfl
    rw [hty]; exact hv
  have hpsA : ∀ q : Fin (I.auxSorts a).containerSig.nparams,
      DefeqNoRec E₀ I Δ
        (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP q)
        (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP q)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
          (((E₀.snoc (.inductive I)).get .here).block.auxLevels a ls)
          (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP) q) := fun q => by
    have hq1 := ((hauxParams q).instLevel ls).substitution hsubP
    rw [auxParams_here_var]
    have hptEq :
        ((((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
          (I.auxSorts a).levels (I.auxSorts a).params q){ls}).subst subP =
        ((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
          (((E₀.snoc (.inductive I)).get .here).block.auxLevels a ls)
          (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP) q := by
      rw [Inductive.paramType_instL, Inductive.paramType_subst]
      congr 1; funext r; exact (auxParams_here_var E₀ I a ls subP r).symm
    rwa [hptEq] at hq1
  have hisA : ∀ i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort),
      DefeqNoRec E₀ I Δ
        (.var ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩)
        (.var ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (((E₀.snoc (.inductive I)).get .here).block.auxLevels a ls) (I.auxSorts a).sort
          (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP)
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i) := fun i => by
    have hv := hgetVar ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩
    have heq := typeEqNoRec_instL ls (hauxIdxEq i)
    have hΔEq : ((I.params ++ auxIndices a).map pStep){ls} = Δ := by simp [Δ, Ctx.map_instL]
    rw [hΔEq] at heq
    have hgetEq : (((I.params ++ auxIndices a).map pStep).get
        ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩){ls} =
        Δ.get ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩ := by
      rw [← hΔEq, Ctx.get_instL]
    rw [hgetEq] at heq
    have hitEq :
        ((((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (I.auxSorts a).levels (I.auxSorts a).sort
          (fun q => ((I.auxSorts a).params q).subst (fun p => .var ⟨p.val, by omega⟩))
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i)){ls} =
        ((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (((E₀.snoc (.inductive I)).get .here).block.auxLevels a ls) (I.auxSorts a).sort
          (((E₀.snoc (.inductive I)).get .here).block.auxParams .here a ls subP)
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i := by
      rw [Inductive.indexType_instL]
      congr 1; funext q
      change (((I.auxSorts a).params q).subst (fun p => .var ⟨p.val, by omega⟩)){ls} = _
      rw [auxParams_here_var, Expr.instL_subst]; rfl
    rw [hitEq] at heq
    exact typeEqNoRec_retype heq hv
  have hind : DefeqNoRec E₀ I Δ
      (((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) ls subP
        (fun i => .var ⟨ι.nparams + i.val, by dsimp [IndSig.allNindices]; omega⟩))
      (((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) ls subP
        (fun i => .var ⟨ι.nparams + i.val, by dsimp [IndSig.allNindices]; omega⟩))
      (.sort I.level{ls}) := by
    have hraw := DefeqR.indDF (E := E₀.snoc (.inductive I)) (K := .noRec)
      (η := .there (I.auxSorts a).head) (s := (I.auxSorts a).sort)
      (ls := fun k => ((I.auxSorts a).levels k){ls}) hpsA hisA trivial
    have hlv : (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.level){
        fun k => ((I.auxSorts a).levels k){ls}} = I.level{ls} := by
      have hblkL : ((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.level =
          (E₀.get (I.auxSorts a).head).block.level := by
        change ((E₀.get (I.auxSorts a).head).map (.step .refl)).block.level = _
        cases E₀.get (I.auxSorts a).head; rfl
      rw [hblkL, ← Level.inst_inst, hlevelEq]
    rw [hlv] at hraw
    exact hraw
  have hbeta := ctx_lam_wkClosed_apps_beta_R (Δ := Δ)
    (body := ((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) ls subP
      (fun i => .var ⟨ι.nparams + i.val, by dsimp [IndSig.allNindices]; omega⟩))
    (ret := .sort I.level{ls}) (xs := Fin.append ps is) hargNoRec .sortDF hind hxs
  have hsubBody :
      ((((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) ls subP
        (fun i => .var ⟨ι.nparams + i.val, by dsimp [IndSig.allNindices]; omega⟩))).subst (Fin.append ps is) =
      ((E₀.snoc (.inductive I)).get .here).block.sortType .here (.inr a) ls ps is := by
    rw [Inductive.sortType_subst]
    congr 1
    · funext p; exact Fin.append_left ps is p
    · funext i; exact Fin.append_right ps is i
  rw [hsubBody] at hbeta
  exact hbeta

/-- Extended (`k = ι.nsorts + ι.nnested`) structural map combining primary sorts (`0 .. nsorts - 1`)
and auxiliary nested sorts (`nsorts .. nsorts + nnested - 1`) for World 1 (`generate_auxiliary`). -/
def famMapExtended {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι)
    (auxIndices : (a : Fin ι.nnested) → Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.auxNindices a)) :
    FamMap E₀ I (ι.nsorts + ι.nnested) where
  nindices := Fin.append ι.nindices ι.auxNindices
  indices := fun j =>
    j.addCases
      (fun s => (I.indices s).castEnd (by rw [Fin.append_left]))
      (fun a => (auxIndices a).castEnd (by rw [Fin.append_right]))
  term := fun j {_} ls =>
    j.addCases (fun s => famIndTerm E₀ I s ls) (fun a => famAuxTerm E₀ I auxIndices a ls)
  term_instL := fun j {_ _} ls ls' => by
    cases j using Fin.addCases with
    | left s => simpa using famIndTerm_instL E₀ I s ls ls'
    | right a => simpa using famAuxTerm_instL E₀ I auxIndices a ls ls'

private theorem tele_castEnd_pi {ζ : Sigs} {ℓ a b b' : Nat} (h : b = b')
    (Δ : Ctx ζ ℓ 0 a) (T : Ctx ζ ℓ a b) (u : Level ℓ) :
    (Δ ++ T.castEnd h).pi (.sort (n := b') u) = (Δ ++ T).pi (.sort (n := b) u) := by
  subst h; rfl

/-- Extended (`k = ι.nsorts + ι.nnested`) typed family target (`World 1`), built non-circularly
from Stage-0 `hp`/`hi`/`hauxIdx` + World-2 `hauxParams` + `hauxIdxEq` + `hlevelEq`. -/
def famTargetExtended {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (auxIndices : (a : Fin ι.nnested) → Ctx ζ₀ ι.nlevels ι.nparams (ι.nparams + ι.auxNindices a))
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    (hauxIdx : ∀ a, TeleWF E₀ (fun _ => True) I.params (auxIndices a))
    (hauxParams : ∀ a (q : Fin (I.auxSorts a).containerSig.nparams),
      DefeqNoRec E₀ I (I.params.map (.step .refl))
        ((I.auxSorts a).params q) ((I.auxSorts a).params q)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.paramType
          (I.auxSorts a).levels (I.auxSorts a).params q))
    (hauxIdxEq : ∀ a (i : Fin ((I.auxSorts a).containerSig.nindices (I.auxSorts a).sort)),
      TypeEqNoRec E₀ I ((I.params ++ auxIndices a).map (.step .refl))
        (((I.params ++ auxIndices a).map (.step .refl)).get
          ⟨ι.nparams + (i.cast (I.auxSorts a).nindices_eq).val, by omega⟩)
        (((E₀.snoc (.inductive I)).get (.there (I.auxSorts a).head)).block.indexType
          (I.auxSorts a).levels (I.auxSorts a).sort
          (fun q => ((I.auxSorts a).params q).subst (fun p => .var ⟨p.val, by omega⟩))
          (fun j => .var ⟨ι.nparams + (j.cast (I.auxSorts a).nindices_eq).val, by omega⟩) i))
    (hlevelEq : ∀ a, (E₀.get (I.auxSorts a).head).block.level{(I.auxSorts a).levels} = I.level) :
    FamTarget E₀ I (ι.nsorts + ι.nnested) where
  toFamMap := famMapExtended E₀ I auxIndices
  term_noRec_typed := fun j {_ _} Γ ls => by
    cases j using Fin.addCases with
    | left s =>
      have hpi : (I.params ++ (famMapExtended E₀ I auxIndices).indices (Fin.castAdd ι.nnested s)).pi (.sort I.level) =
          (I.params ++ I.indices s).pi (.sort I.level) := by
        have h1 : (famMapExtended E₀ I auxIndices).indices (Fin.castAdd ι.nnested s) =
            (I.indices s).castEnd (by dsimp [famMapExtended]; rw [Fin.append_left]) := by
          dsimp [famMapExtended]; exact Fin.addCases_left s
        rw [h1]; exact tele_castEnd_pi _ _ _ _
      have ht : (famMapExtended E₀ I auxIndices).term (Fin.castAdd ι.nnested s) ls = famIndTerm E₀ I s ls := by
        dsimp [famMapExtended]; exact Fin.addCases_left s
      rw [ht, hpi]
      exact famIndTerm_noRec_typed hp hi Γ s ls
    | right a =>
      have hpi : (I.params ++ (famMapExtended E₀ I auxIndices).indices (Fin.natAdd ι.nsorts a)).pi (.sort I.level) =
          (I.params ++ auxIndices a).pi (.sort I.level) := by
        have h1 : (famMapExtended E₀ I auxIndices).indices (Fin.natAdd ι.nsorts a) =
            (auxIndices a).castEnd (by dsimp [famMapExtended]; rw [Fin.append_right]) := by
          dsimp [famMapExtended]; exact Fin.addCases_right a
        rw [h1]; exact tele_castEnd_pi _ _ _ _
      have ht : (famMapExtended E₀ I auxIndices).term (Fin.natAdd ι.nsorts a) ls = famAuxTerm E₀ I auxIndices a ls := by
        dsimp [famMapExtended]; exact Fin.addCases_right a
      rw [ht, hpi]
      exact famAuxTerm_noRec_typed auxIndices hp a (hauxIdx a) (hauxParams a) (hauxIdxEq a) (hlevelEq a) Γ ls

end Layered.Check
