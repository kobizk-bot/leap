import Model.ProofParts
import Layered.Check.AddTyped
import Layered.Check.CtorRecFields
import Layered.Check.CtorWorld
import Layered.Check.InductiveBridge
import Layered.Check.ParseSoundness
import Layered.Check.ValidateAllDeps
import Layered.Check.RecursorRowBind
import Layered.Check.ShapeRead
import Layered.Check.GenerateInnerOk
import Layered.Check.MetaStore
import Layered.Check.DeclareFrames
import Layered.Check.InductiveObligations
import Layered.Check.LitCerts
import Layered.Check.InductiveFront
import Layered.Check.StageTransport
import SessionTheory.ListLemmas

/-!
# End-to-End Non-Nested Inductive Soundness (`InductiveEndToEnd`)

Connects the certificates of `generate_inner` and the installed rows to Metalean inductive-block
admission, `Entry.SetSupported`, a `WorldAgreesC` extension, and `DeclStreamStep`.

1. **Canonical Gadgets Bridge (§1, wired to `inductive.Gadgets.find`):**
   - `denoteCoord_level_arity_unique`, `unary_gadget_exprDenotes`, `binary_gadget_exprDenotes`,
     `gadgetsSound_of_gadgetsOK` and `gadgetsSound_of_gadgetsInv`
     proving `GadgetsSound` directly from `Unannotate.gadgets_find_ok` / `GadgetsInv` +
     `WorldAgreesC` + `unary_gadget_beta` / `binary_gadget_beta`.
2. **Universe, Type-Former, Elimination-into-`Prop`, K-Like, Admission & `SetSupported` Bridges (§2):**
   - `former_binders_distinct_of_pairwise`: turns `FormerCert`'s strictly-increasing `VarOK` list
     into `FormerCertClean`'s full pairwise binder distinctness.
   - `level_eq_zero_of_terms_level_eq`: `universe.Terms.level_eq t res 0#u32 = Result.ok true` +
     `LvlEval` + `LvlDenotes` → `∀ ν, lv.eval ν = 0`.
   - `one_le_of_terms_positive`: `term.Terms.positive t res = Result.ok true` + `LvlEval` +
     `LvlDenotes` → `Level.one ≤ lv`.
   - `kLike_of_generate_inner`: discharges `rowReadsAsC_new_recursor`'s `hkProp` directly from
     `generate_inner_ok`'s K-like biconditional.
   - `recAllowed_of_generate_phase3`: discharges `I.RecAllowed ls l` across all elimination
     branches (`b = true` Prop elimination, `Terms.positive`, 0-constructor empty family, and
     single-constructor `b = false` + `FieldsFixedOrProp` subsingleton).
   - `formers_of_selected_walks` reads each selected Phase 1 telescope in the masked world,
     unifies the parameter contexts and retains the local map and domain reading of each index.
     `formers_of_generate_inner` chooses those walks from the clean certificates and projects
     gadget soundness, the unified telescopes, the result level and the former typings.
   - `ordinary_block_admit_and_setSupported`: packages `inductiveBlockWF_ordinary` +
     `envWF_snoc_inductive_of_famAx` + `setSmall_of_ordinary` + `setSupported_of_ordinary`.
   - `nat_block_admit_and_setSupported` and `bool_block_admit_and_setSupported`: closed-form
     `InductiveBlockWF` + `EnvWF` + `Entry.SetSupported` witnesses for the canonical `Nat` and
     `Bool` blocks (bypassing the generic Stage-1 `InductiveBridge` derivation when admitting
     those two builtins).
3. **Constructor-Telescope & Primary Recursor ι-Rule Bridges (§3):**
   - `ctorCert_to_ctorTele_and_pos`: feeds Phase 2's `CtorCert` directly through
     `ctorTele_to_fields` and `posWalk_to_recField`.
   - `rowReadsAsC_new_recursor_primary_iota`: composes `rowReadsAsC_new_recursor` with
     `publicRule_iota_sound_primary` so each computation rule only needs
     `rhs₀.wkClosed.apps (fun v => .var v) ≡ B.iotaRhs`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes UnivDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell arenaLen
    publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex
    recrHeadSpecWithPerm termCell)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv ctxEquiv_toLeft ctxEquiv_symm typeEq_ctxEquiv_toLeft)

namespace Layered.Check

/-! ### 1. Canonical Gadgets Bridge (`Gadgets.find` / `GadgetsOK` → `GadgetsSound`) -/

/-- `listToFinFun` succeeds only when the input list has exact length `n`. -/
private theorem listToFinFun_some_length {α : Type} {xs : List α} {n : Nat} {f : Fin n → α}
    (h : Leap.EndStatement.listToFinFun xs n = some f) : xs.length = n := by
  unfold Leap.EndStatement.listToFinFun at h
  split at h
  · assumption
  · cases h

/-- `quotHeadSpec` succeeds only at the fixed universe arity of each `KQuotKind`. -/
private theorem quotHeadSpec_some_length {ζ : Sigs} {E : Env ζ} {η : Head ζ .quot}
    {qk : KQuotKind} {ℓ : Nat} {ls : List (Level ℓ)} {H : HeadSpec ζ ℓ}
    (h : quotHeadSpec E η qk ls = some H) :
    ls.length = match qk with | .type => 1 | .mk => 1 | .lift => 2 | .ind => 1 := by
  cases qk <;> cases ls with
  | nil => simp [quotHeadSpec] at h
  | cons u rest =>
    cases rest with
    | nil => simp [quotHeadSpec] at h ⊢
    | cons v rest' =>
      cases rest' with
      | nil => simp [quotHeadSpec] at h ⊢
      | cons _ _ => simp [quotHeadSpec] at h

/-- Any `RoleCoord` accepts universe argument lists of a single fixed arity: if `denoteCoord`
succeeds at both `ls₁` and `ls₂`, then `ls₁.length = ls₂.length`. -/
theorem denoteCoord_level_arity_unique {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {rc : RoleCoord (ζ := ζ)} {ℓ₁ ℓ₂ : Nat}
    {ls₁ : List (Level ℓ₁)} {ls₂ : List (Level ℓ₂)}
    {t₁ : Expr ζ ℓ₁ 0} {t₂ : Expr ζ ℓ₂ 0}
    (h₁ : denoteCoord E B rc ls₁ = some t₁)
    (h₂ : denoteCoord E B rc ls₂ = some t₂) :
    ls₁.length = ls₂.length := by
  cases rc with
  | const _ nl η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨f₁, hf₁, _⟩ := h₁
    obtain ⟨f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | ind η s =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨f₁, hf₁, _⟩ := h₁
    obtain ⟨f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | ctor η s c =>
    simp only [denoteCoord, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h₁ h₂
    obtain ⟨_, _, f₁, hf₁, _⟩ := h₁
    obtain ⟨_, _, f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | recr η s =>
    simp only [denoteCoord, Option.bind_eq_bind, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨d₁, hd₁, h₁⟩ := h₁
    obtain ⟨d₂, hd₂, h₂⟩ := h₂
    rw [hd₁] at hd₂
    cases Option.some.inj hd₂
    cases hop : d₁.onlyProp with
    | true =>
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h₁ h₂
      obtain ⟨f₁, hf₁, _⟩ := h₁
      obtain ⟨f₂, hf₂, _⟩ := h₂
      exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
    | false =>
      simp only [hop, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
      cases ls₁ with
      | nil => cases h₁
      | cons _ r₁ =>
        cases ls₂ with
        | nil => cases h₂
        | cons _ r₂ =>
          simp only [Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h₁ h₂
          obtain ⟨f₁, hf₁, _⟩ := h₁
          obtain ⟨f₂, hf₂, _⟩ := h₂
          simp [listToFinFun_some_length hf₁, listToFinFun_some_length hf₂]
  | quotTy η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm
  | quotMk η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm
  | quotLift η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm
  | quotInd η =>
    simp only [denoteCoord, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨H₁, hH₁, _⟩ := h₁
    obtain ⟨H₂, hH₂, _⟩ := h₂
    exact (quotHeadSpec_some_length hH₁).trans (quotHeadSpec_some_length hH₂).symm

/-- Inverting `UnivDenotes` on a single-parameter `Param p` level yields `.param ⟨0, _⟩`. -/
private theorem univDenotes_singleton_param {levels : Nat → Option level_ast.Univ}
    {p l : U32} {hnd : ([p] : List U32).Nodup} {u : Level ([p] : List U32).length}
    (hl : levels l.val = some (.Param p))
    (hu : UnivDenotes levels ([p] : List U32) hnd l u) :
    u = .param ⟨0, Nat.zero_lt_one⟩ := by
  obtain ⟨r, hr, rfl⟩ := hu
  cases hr with
  | zero h0 => rw [hl] at h0; cases h0
  | succ h0 _ => rw [hl] at h0; cases h0
  | max h0 _ _ => rw [hl] at h0; cases h0
  | imax h0 _ _ => rw [hl] at h0; cases h0
  | @param _ _ i h0 _ =>
    rw [hl] at h0
    have hlt : i.val < 1 := i.isLt
    have hi0 : i.val = 0 := by omega
    have hiEq : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hi0
    subst hiEq
    rfl

/-- Structural inversion of `ExprDenotes` on a canonical unary gadget value
`fun (α : Sort p) => α` (`GadgetOK` with `binary = false`). -/
theorem unary_gadget_exprDenotes {L : LogicalWorld} {p value sort body l : U32}
    {hnd : ([p] : List U32).Nodup} {v₀ : Expr L.ζ ([p] : List U32).length 0}
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Bound 0#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ([p] : List U32) hnd .nil (fun _ => none) value v₀) :
    v₀ = .lam (.sort (.param ⟨0, Nat.zero_lt_one⟩)) (.var ⟨0, Nat.zero_lt_one⟩) := by
  cases hDen with
  | lam h1 hS hB =>
    rw [hVal] at h1; cases h1
    cases hS with
    | sort h2 hU =>
      rw [hSort] at h2; cases h2
      have hu := univDenotes_singleton_param hLvl hU
      subst hu
      cases hB with
      | bound _ h3 =>
        rw [hBody] at h3; cases h3
        rfl
      | free h3 _ | sort h3 _ | const h3 _ _ _ _ | app h3 _ _ | lam h3 _ _ | pi h3 _ _
        | letE h3 _ _ _ | natLit h3 _ | strLit h3 _ | proj h3 _ _ _ _ _ _ _ =>
        rw [hBody] at h3; cases h3
    | bound _ h2 | free h2 _ | const h2 _ _ _ _ | app h2 _ _ | lam h2 _ _ | pi h2 _ _
      | letE h2 _ _ _ | natLit h2 _ | strLit h2 _ | proj h2 _ _ _ _ _ _ _ =>
      rw [hSort] at h2; cases h2
  | bound _ h1 | free h1 _ | sort h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _
    | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ =>
    rw [hVal] at h1; cases h1

/-- Structural inversion of `ExprDenotes` on a canonical binary gadget value
`fun (α : Sort p) (_ : B) => α` (`GadgetOK` with `binary = true`). -/
theorem binary_gadget_exprDenotes {L : LogicalWorld} {p value sort body a b l : U32}
    {hnd : ([p] : List U32).Nodup} {v₀ : Expr L.ζ ([p] : List U32).length 0}
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Lam a b))
    (hRet : L.nodes b.val = some (.Bound 1#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ([p] : List U32) hnd .nil (fun _ => none) value v₀) :
    ∃ B : Expr L.ζ ([p] : List U32).length 1,
      v₀ = .lam (.sort (.param ⟨0, Nat.zero_lt_one⟩)) (.lam B (.var ⟨0, by decide⟩)) := by
  cases hDen with
  | lam h1 hS hB =>
    rw [hVal] at h1; cases h1
    cases hS with
    | sort h2 hU =>
      rw [hSort] at h2; cases h2
      have hu := univDenotes_singleton_param hLvl hU
      subst hu
      cases hB with
      | lam h3 _ hR =>
        rw [hBody] at h3; cases h3
        cases hR with
        | bound _ h4 =>
          rw [hRet] at h4; cases h4
          exact ⟨_, rfl⟩
        | free h4 _ | sort h4 _ | const h4 _ _ _ _ | app h4 _ _ | lam h4 _ _ | pi h4 _ _
          | letE h4 _ _ _ | natLit h4 _ | strLit h4 _ | proj h4 _ _ _ _ _ _ _ =>
          rw [hRet] at h4; cases h4
      | bound _ h3 | free h3 _ | sort h3 _ | const h3 _ _ _ _ | app h3 _ _ | pi h3 _ _
        | letE h3 _ _ _ | natLit h3 _ | strLit h3 _ | proj h3 _ _ _ _ _ _ _ =>
        rw [hBody] at h3; cases h3
    | bound _ h2 | free h2 _ | const h2 _ _ _ _ | app h2 _ _ | lam h2 _ _ | pi h2 _ _
      | letE h2 _ _ _ | natLit h2 _ | strLit h2 _ | proj h2 _ _ _ _ _ _ _ =>
      rw [hSort] at h2; cases h2
  | bound _ h1 | free h1 _ | sort h1 _ | const h1 _ _ _ _ | app h1 _ _ | pi h1 _ _
    | letE h1 _ _ _ | natLit h1 _ | strLit h1 _ | proj h1 _ _ _ _ _ _ _ =>
    rw [hVal] at h1; cases h1

/-- Helper: instantiate a unary gadget body `v₀` at universe arguments `ls` when `ps = [p]`. -/
private theorem unary_gadget_inst {L : LogicalWorld} {ps : List U32} {p value sort body l : U32}
    {hnd : ps.Nodup} {v₀ : Expr L.ζ ps.length 0}
    (hps : ps = [p])
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Bound 0#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd .nil (fun _ => none) value v₀)
    {ℓ : Nat} {ls : List (Level ℓ)} (hlsLen : ls.length = ps.length) :
    v₀{fun i : Param ps.length => ls[i.val]'(by have := i.isLt; omega)} =
      Expr.lam (.sort (ls[0]'(by rw [hlsLen, hps]; exact Nat.zero_lt_one)))
        (.var ⟨0, Nat.zero_lt_one⟩) := by
  subst hps
  have hv0 := unary_gadget_exprDenotes (L := L) (p := p) (hnd := hnd)
    hVal hSort hLvl hBody hDen
  rw [hv0]
  rfl

/-- Helper: instantiate a binary gadget body `v₀` at universe arguments `ls` when `ps = [p]`. -/
private theorem binary_gadget_inst {L : LogicalWorld} {ps : List U32} {p value sort body a b l : U32}
    {hnd : ps.Nodup} {v₀ : Expr L.ζ ps.length 0}
    (hps : ps = [p])
    (hVal : L.nodes value.val = some (.Lam sort body))
    (hSort : L.nodes sort.val = some (.«Sort» l))
    (hLvl : L.srcLevels l.val = some (.Param p))
    (hBody : L.nodes body.val = some (.Lam a b))
    (hRet : L.nodes b.val = some (.Bound 1#u32))
    (hDen : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnd .nil (fun _ => none) value v₀)
    {ℓ : Nat} {ls : List (Level ℓ)} (hlsLen : ls.length = ps.length) :
    ∃ B : Expr L.ζ ℓ 1,
      v₀{fun i : Param ps.length => ls[i.val]'(by have := i.isLt; omega)} =
        Expr.lam (.sort (ls[0]'(by rw [hlsLen, hps]; exact Nat.zero_lt_one)))
          (.lam B (.var ⟨0, by decide⟩)) := by
  subst hps
  obtain ⟨B0, hv0⟩ := binary_gadget_exprDenotes (L := L) (p := p) (hnd := hnd)
    hVal hSort hLvl hBody hRet hDen
  refine ⟨B0{fun i : Param ([p] : List U32).length => ls[i.val]'(by have := i.isLt; omega)}, ?_⟩
  rw [hv0]
  rfl

/-- **Direct `Unannotate.GadgetsOK` → `InductiveBridge.GadgetsSound` bridge:**
any `Gadgets` structure satisfying `Unannotate.GadgetsOK` inside an agreeing `LogicalWorld`
satisfies `GadgetsSound`, via `RowReadsAsC` δ-unfolding + `unary_gadget_beta` /
`binary_gadget_beta`. -/
theorem gadgetsSound_of_rows {L : LogicalWorld}
    {t : term.Terms} {rows : U32 → Option env.Decl} {gad : inductive.Gadgets}
    (hDS : ∀ n d value hints occ, rows n = some d → d.kind = .Definition value hints → d.unsafe_ = false →
      d.«partial» = false → L.B.resolve n = some occ → RowReadsAsC L (declInfo d) occ)
    (hOK : GadgetsOK t rows gad)
    (hndm : ∀ e nd, termCell t.scope e = some nd → L.nodes e = some nd)
    (hlvm : ∀ (k : U32) u, arenaCell t.u.levels k.val = some u → L.srcLevels k.val = some u) :
    GadgetsSound L gad.unary.val gad.binary.val := by
  refine ⟨?_, ?_⟩
  · -- Unary gadgets (`outParam`, `semiOutParam`)
    intro n hn occ hres
    obtain ⟨d, value, hints, sort, body, l, p, hrow, hkind, huns, hpart, hps,
      hvalC, hsortC, hlvlC, hbodyC, -⟩ := hOK.1 n hn
    have hSafe : (declInfo d).Safe := ⟨huns, hpart⟩
    obtain ⟨rc, hnd', ty₀, u, hco, _, _, _, hdtTy, hdef, _, _, _, _⟩ :=
      hDS n d value hints occ hrow hkind huns hpart hres
    have hdk : (declInfo d).kind = .Definition value hints := by simp [declInfo, hkind]
    have hdps : (declInfo d).params = [p] := by simp [declInfo, hps]
    obtain ⟨v₀, hvD, _, hvTy, hdelta⟩ := hdef value hints hdk hSafe
    have hlen1 : (declInfo d).params.length = 1 := by simp [hdps]
    obtain ⟨tRef, htRef, _⟩ := hdtTy ([Level.zero] : List (Level 0)) (by simp [hlen1])
    refine ⟨rc, hco, ?_⟩
    intro ℓ m Γ ls t₀ A uApp hΓ hdt happ
    have hlsLen : ls.length = (declInfo d).params.length := by
      have h1 := denoteCoord_level_arity_unique hdt htRef
      simp only [List.length_singleton] at h1
      omega
    have hDelta := hdelta ls hlsLen t₀ hdt
    have hvEq := unary_gadget_inst hdps (hndm _ _ hvalC) (hndm _ _ hsortC)
      (hlvm l _ hlvlC) (hndm _ _ (hbodyC rfl)) hvD hlsLen
    rw [hvEq] at hDelta
    have hsort0 : L.E[.nil] ⊢ .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hsort1 : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hvar0 : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .var ⟨0, Nat.zero_lt_one⟩ : .sort (ls[0]'(by omega)) := by
      have h := Defeq.var (E := L.E) (Γ := (.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega))))
        (v := ⟨0, Nat.zero_lt_one⟩) (by simpa [Metalean.Ctx.get, Expr.wk_sort] using hsort1)
      simpa [Metalean.Ctx.get, Expr.wk_sort] using h
    have hLamTy : L.E[.nil] ⊢ .lam (.sort (ls[0]'(by omega))) (.var ⟨0, Nat.zero_lt_one⟩) :
        .forallE (.sort (ls[0]'(by omega))) (.sort (ls[0]'(by omega))) :=
      .lamDF hsort0 hsort1 hsort1 hvar0 hvar0
    have hTyEq : L.E[.nil] ⊢ ty₀{fun i : Param (declInfo d).params.length => ls[i.val]'(by have := i.isLt; omega)} ≡
        .forallE (.sort (ls[0]'(by omega))) (.sort (ls[0]'(by omega))) typ :=
      Defeq.uniqTy L.hE .nil hDelta.right hLamTy
    exact unary_gadget_beta L.hE hΓ (TypeEq.conv hTyEq hDelta) happ
  · -- Binary gadgets (`optParam`, `autoParam`)
    intro n hn occ hres
    obtain ⟨d, value, hints, sort, body, l, p, hrow, hkind, huns, hpart, hps,
      hvalC, hsortC, hlvlC, -, hbodyC⟩ := hOK.2 n hn
    obtain ⟨a, b, hlamC, hbndC⟩ := hbodyC rfl
    have hSafe : (declInfo d).Safe := ⟨huns, hpart⟩
    obtain ⟨rc, hnd', ty₀, u, hco, _, _, _, hdtTy, hdef, _, _, _, _⟩ :=
      hDS n d value hints occ hrow hkind huns hpart hres
    have hdk : (declInfo d).kind = .Definition value hints := by simp [declInfo, hkind]
    have hdps : (declInfo d).params = [p] := by simp [declInfo, hps]
    obtain ⟨v₀, hvD, _, hvTy, hdelta⟩ := hdef value hints hdk hSafe
    have hlen1 : (declInfo d).params.length = 1 := by simp [hdps]
    obtain ⟨tRef, htRef, _⟩ := hdtTy ([Level.zero] : List (Level 0)) (by simp [hlen1])
    refine ⟨rc, hco, ?_⟩
    intro ℓ m Γ ls t₀ A y uApp hΓ hdt happ2
    have hlsLen : ls.length = (declInfo d).params.length := by
      have h1 := denoteCoord_level_arity_unique hdt htRef
      simp only [List.length_singleton] at h1
      omega
    have hDelta := hdelta ls hlsLen t₀ hdt
    obtain ⟨B, hvEq⟩ := binary_gadget_inst hdps (hndm _ _ hvalC) (hndm _ _ hsortC)
      (hlvm l _ hlvlC) (hndm _ _ hlamC) (hndm _ _ hbndC) hvD hlsLen
    rw [hvEq] at hDelta
    have hsort0 : L.E[.nil] ⊢ .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hsort1 : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    have hsort2 : L.E[((.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))).snoc B] ⊢
        .sort (ls[0]'(by omega)) : .sort (.succ (ls[0]'(by omega))) := .sortDF
    obtain ⟨_, hInnerTy, _⟩ := Defeq.lam_inv hDelta.right .nil
    obtain ⟨_, _, hPi2⟩ := Defeq.lam_inv hInnerTy (.snoc .nil ⟨_, hsort0⟩)
    obtain ⟨_, hPi2Ty⟩ := hPi2.right
    obtain ⟨⟨uB, hBsort⟩, _⟩ := Defeq.forallE_inv hPi2Ty
    have hPiB : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .forallE B (.sort (ls[0]'(by omega))) : .sort (uB.imax (.succ (ls[0]'(by omega)))) :=
      .forallEDF hBsort hsort2 hsort2
    have hvar0 : L.E[((.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))).snoc B] ⊢
        .var ⟨0, by decide⟩ : .sort (ls[0]'(by omega)) := by
      have h := Defeq.var (E := L.E)
        (Γ := ((.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))).snoc B)
        (v := ⟨0, by decide⟩)
        (by simpa [Metalean.Ctx.get, Expr.wk_sort] using hsort2)
      simpa [Metalean.Ctx.get, Expr.wk_sort] using h
    have hInnerLam : L.E[(.nil : Metalean.Ctx L.ζ ℓ 0 0).snoc (.sort (ls[0]'(by omega)))] ⊢
        .lam B (.var ⟨0, by decide⟩) : .forallE B (.sort (ls[0]'(by omega))) :=
      .lamDF hBsort hsort2 hsort2 hvar0 hvar0
    have hOuterLam : L.E[.nil] ⊢ .lam (.sort (ls[0]'(by omega))) (.lam B (.var ⟨0, by decide⟩)) :
        .forallE (.sort (ls[0]'(by omega))) (.forallE B (.sort (ls[0]'(by omega)))) :=
      .lamDF hsort0 hPiB hPiB hInnerLam hInnerLam
    have hTyEq : L.E[.nil] ⊢ ty₀{fun i : Param (declInfo d).params.length => ls[i.val]'(by have := i.isLt; omega)} ≡
        .forallE (.sort (ls[0]'(by omega))) (.forallE B (.sort (ls[0]'(by omega)))) typ :=
      Defeq.uniqTy L.hE .nil hDelta.right hOuterLam
    exact binary_gadget_beta L.hE hΓ (TypeEq.conv hTyEq hDelta) happ2

/-- Gadget rows are definitions, so a gadget set canonical over rows that add no definitions to `rows` is canonical
over `rows`. -/
theorem gadgetsOK_restrict {t : term.Terms} {rows rows' : U32 → Option env.Decl} {g : inductive.Gadgets}
    (h : GadgetsOK t rows' g)
    (hback : ∀ n d v hs, rows' n = some d → d.kind = .Definition v hs → rows n = some d) :
    GadgetsOK t rows g := by
  have key : ∀ {binary : Bool} {n : U32}, GadgetOK t rows' binary n → GadgetOK t rows binary n := by
    intro binary n hg
    obtain ⟨d, value, hints, sort, body, l, p, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hg
    exact ⟨d, value, hints, sort, body, l, p, hback _ _ _ _ h1 h2, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨fun n hm => key (h.1 n hm), fun n hm => key (h.2 n hm)⟩

theorem gadgetsSound_of_gadgetsOK {W : World} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    {t : term.Terms} {rows : U32 → Option env.Decl} {gad : inductive.Gadgets}
    (hL : WorldAgreesC W g K L)
    (hOK : GadgetsOK t rows gad)
    (hRowW : ∀ n d occ, rows n = some d → L.B.resolve n = some occ → W.decl n = some (declInfo d))
    (hnd : L.nodes = termCell t.scope)
    (hlv : ∀ k, L.srcLevels k = arenaCell t.u.levels k) :
    GadgetsSound L gad.unary.val gad.binary.val :=
  gadgetsSound_of_rows (fun n d _ _ occ hrow _ _ _ hres =>
    hL.declSound n (declInfo d) occ (hRowW n d occ hrow hres) hres)
    hOK (fun e nd h => by rw [hnd]; exact h) (fun k u h => by rw [hlv]; exact h)

/-- Direct `GadgetsInv` → `GadgetsSound` corollary for `generate_inner_ok`'s cached `ck1.gadgets`
(wiring `GadgetsInv ck1.en.t rows ck1.gadgets` directly into `FormerCert`'s pinned `g`). -/
theorem gadgetsSound_of_gadgetsInv {W : World} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld} {t : term.Terms} {rows : U32 → Option env.Decl}
    {gs : Option inductive.Gadgets} {gad : inductive.Gadgets}
    (hL : WorldAgreesC W g K L)
    (hInv : GadgetsInv t rows gs)
    (hSome : gs = some gad)
    (hRowW : ∀ n d occ, rows n = some d → L.B.resolve n = some occ → W.decl n = some (declInfo d))
    (hnd : L.nodes = termCell t.scope)
    (hlv : ∀ k, L.srcLevels k = arenaCell t.u.levels k) :
    GadgetsSound L gad.unary.val gad.binary.val :=
  gadgetsSound_of_gadgetsOK hL (hInv gad hSome) hRowW hnd hlv

/-! ### 2. Universe, Elimination, K-Like, Admission & `SetSupported` Bridges -/

/-- Turns `FormerCert`'s strictly-increasing `VarOK` list (exported by `TypeFormers.former_pairwise`)
directly into `FormerCertClean`'s full pairwise binder distinctness across both params and indices. -/
theorem former_binders_distinct_of_pairwise {nodes : scope_backend.Storage}
    {locals : alloc.vec.Vec (U32 × Option U32)} {xs : List (U32 × U32)} {qs : List (U32 × RawTerm)}
    (hqs : List.Forall₂ (VarOK nodes locals) (xs.map (·.1)) qs)
    (hpw : ∀ k k' (hk : k < qs.length) (hk' : k' < qs.length), k < k' → (qs[k]'hk).1.val < (qs[k']'hk').1.val) :
    ∀ (k : Nat) (hk : k < xs.length),
      ∃ xi : U32, termCell nodes (xs[k]'hk).1.val = some (.Free xi) ∧
        (∀ (j : Nat) (hj : j < k),
          ∀ xj, termCell nodes (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
            xj ≠ xi) := by
  have hlen : xs.length = qs.length := by
    have := hqs.length_eq
    simpa using this
  intro k hk
  have hk' : k < qs.length := by omega
  have hvk : VarOK nodes locals ((xs.map (·.1))[k]'(by simp [hk])) (qs[k]'hk') :=
    hqs.get (i := k) (by simp [hk]) hk'
  obtain ⟨_, _, hck, _, _⟩ := hvk
  simp only [List.getElem_map] at hck
  refine ⟨(qs[k]'hk').1, hck, fun j hj xj hcj => ?_⟩
  have hj' : j < qs.length := by omega
  have hvj : VarOK nodes locals ((xs.map (·.1))[j]'(by simp; omega)) (qs[j]'hj') :=
    hqs.get (i := j) (by simp; omega) hj'
  obtain ⟨_, _, hcj', _, _⟩ := hvj
  simp only [List.getElem_map] at hcj'
  rw [hcj] at hcj'
  have hxjEq : xj = (qs[j]'hj').1 := expr_ast.Node.Free.inj (Option.some.inj hcj')
  have hlt := hpw j k hj' hk' hj
  intro heq
  rw [hxjEq] at heq
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

private theorem level_eval_cast {n m : Nat} (h : n = m) (l : Level n) (ν : Param n → Nat) :
    (h ▸ l).eval (fun i => ν (i.cast h.symm)) = l.eval ν := by
  subst h; rfl

/-- `universe.Terms.level_eq t res 0#u32 = Result.ok true` certifies that the denoted `Metalean.Level`
evaluates to `0` under every valuation (`∀ ν, lv.eval ν = 0`). -/
theorem level_eq_zero_of_terms_level_eq {t : term.Terms} {res : U32} {ul : Lvl}
    {ps : List U32} (hnd : ps.Nodup) {lv : Level ps.length}
    (hlw : LevelArenaWF t.u.levels)
    (hEv : LvlEval (arenaCell t.u.levels) res ul)
    (hDen : LvlDenotes ps ul lv)
    (hEq : universe.Terms.level_eq t res 0#u32 = Result.ok true) :
    ∀ ν : Param ps.length → Nat, lv.eval ν = 0 := by
  unfold universe.Terms.level_eq term.Universes.level_eq at hEq
  have h0Ev : LvlEval (arenaCell t.u.levels) 0#u32 Lvl.zero := .zero hlw.zeroAt0
  have hu0 : ul = Lvl.zero :=
    verified_universe_equivalent_sound_lvlEval hEv h0Ev hEq
  subst hu0
  intro ν
  obtain ⟨φ, hφ⟩ := exists_u32_valuation hnd ν
  have hev := hDen ν φ hφ
  simpa [Lvl.zero] using hev

/-- `term.Terms.positive t res = Result.ok true` certifies that the denoted `Metalean.Level` is strictly
positive (`Level.one ≤ lv`). -/
theorem one_le_of_terms_positive {t : term.Terms} {res : U32} {ul : Lvl}
    {ps : List U32} (hnd : ps.Nodup) {lv : Level ps.length}
    (hEv : LvlEval (arenaCell t.u.levels) res ul)
    (hDen : LvlDenotes ps ul lv)
    (hPos : term.Terms.positive t res = Result.ok true) :
    Level.one ≤ lv := by
  unfold term.Terms.positive term.Universes.positive at hPos
  have hgt : ul.Positive := definitely_positive_lvlEval hEv hPos
  intro ν
  obtain ⟨φ, hφ⟩ := exists_u32_valuation hnd ν
  have hev := hDen ν φ hφ
  have h1 : 0 < ul φ := hgt φ
  have h2 : 0 < lv.eval ν := by rw [← hev]; exact h1
  simpa [Level.one] using Nat.succ_le_of_lt h2

/-- Discharges `rowReadsAsC_new_recursor`'s K-like obligation directly from `generate_inner_ok`'s
K-like biconditional (`k = true ↔ inds.length = 1 ∧ level_eq res 0 = Result.ok true ∧ ∃ c, ctors = [c] ∧ c.fields = 0`). -/
theorem kLike_of_generate_inner {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    {t : term.Terms} {res : U32} {ul : Lvl} {ps : List U32} (hnd : ps.Nodup)
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {k : Bool}
    (h0 : ι.nnested = 0)
    (hnsorts : ι.nsorts = inds.val.length)
    (hnctors0 : ∀ (h : 0 < ι.nsorts) (c : inductive.Ctor),
      inds.val.length = 1 → ctors.val = [c] →
      ι.nctors ⟨0, h⟩ = 1 ∧
      ∀ hc0 : 0 < ι.nctors ⟨0, h⟩, ι.allCtorArity (.inl ⟨0, h⟩) ⟨0, hc0⟩ = c.fields.val)
    (hEqLen : ι.nlevels = ps.length)
    (hlw : LevelArenaWF t.u.levels)
    (hEv : LvlEval (arenaCell t.u.levels) res ul)
    (hDen : LvlDenotes ps ul (hEqLen ▸ I.level))
    (hkEq : k = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq t res 0#u32 = Result.ok true ∧
      ∃ c, ctors.val = [c] ∧ c.fields = 0#usize) :
    k = true →
      (∀ ν, ((E₀.snoc (.inductive I)).get .here).block.level.eval ν = 0) ∧
      ι.nsorts = 1 ∧ ι.nnested = 0 ∧
      ∃ (h0' : 0 < ι.nsorts), ι.nctors ⟨0, h0'⟩ = 1 ∧
        ∃ (hc0 : 0 < ι.nctors ⟨0, h0'⟩), ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = 0 := by
  intro hkt
  obtain ⟨hind1, hleq, c, hctors1, hfields0⟩ := hkEq.mp hkt
  have hns1 : ι.nsorts = 1 := hnsorts.trans hind1
  have h0' : 0 < ι.nsorts := by omega
  obtain ⟨hnc1, harity⟩ := hnctors0 h0' c hind1 hctors1
  have hc0 : 0 < ι.nctors ⟨0, h0'⟩ := by omega
  have hzero : ∀ ν : Param ps.length → Nat, (hEqLen ▸ I.level).eval ν = 0 :=
    level_eq_zero_of_terms_level_eq hnd hlw hEv hDen hleq
  refine ⟨?_, hns1, h0, h0', hnc1, hc0, ?_⟩
  · intro ν
    change I.level.eval ν = 0
    rw [← level_eval_cast hEqLen I.level ν]
    exact hzero (fun i => ν (i.cast hEqLen.symm))
  · rw [harity hc0, hfields0]; rfl

/-- Discharges `I.RecAllowed ls l` across all elimination branches of `generate_phase3`
(`b = true` Prop elimination, `Terms.positive`, 0-constructor empty family, and single-constructor
`b = false` + `FieldsFixedOrProp` subsingleton). Guarding `hSingleSub` by `b = false` and
`FieldsFixedOrProp` ensures non-Prop single-constructor types (`Prod`, `Subtype`) take the
`Terms.positive` branch and `Prop`-only types (`Exists`) take the `b = true` branch. -/
theorem recAllowed_of_generate_phase3 {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι)
    {W : World} {T : LocalTable} {Δ : Ctx} {en : nbe.Engine}
    {pqs : List (U32 × RawTerm)} {np : Nat}
    {t : term.Terms} {res : U32} {ul : Lvl} {ps : List U32} (hnd : ps.Nodup)
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {b : Bool}
    (h0 : ι.nnested = 0)
    (hEqLen : ι.nlevels = ps.length)
    (hEv : LvlEval (arenaCell t.u.levels) res ul)
    (hDen : LvlDenotes ps ul (hEqLen ▸ I.level))
    (hEmptyCtors : inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0)
    (hSingleSub : ∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
      RawTermDenotes (termCell t.scope) c0.d.ty rc →
      FieldsFixedOrProp W T Δ en rc np pqs →
      (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
      (∀ s c (f : Fin (ι.ctors s c).nfields),
        ((I.ctors s c).ordinary f).level = .zero ∨
          ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
      (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero))
    (hb : b = false → term.Terms.positive t res = Result.ok true ∨
      (inds.val.length = 1 ∧ ctors.val = []) ∨
      (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
        RawTermDenotes (termCell t.scope) c0.d.ty rc ∧
        FieldsFixedOrProp W T Δ en rc np pqs))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (hPropOnly : b = true → l = .zero) :
    I.RecAllowed ls l := by
  cases b with
  | true =>
    rw [hPropOnly rfl]
    exact recAllowed_prop I ls
  | false =>
    rcases hb rfl with hpos | ⟨hind1, hct0⟩ | ⟨hind1, c0, rc, hct1, hrc, hffp⟩
    · have h1 : Level.one ≤ I.level := by
        have h1' := one_le_of_terms_positive hnd hEv hDen hpos
        intro ν
        rw [← level_eval_cast hEqLen I.level ν]
        exact h1' (fun i => ν (i.cast hEqLen.symm))
      exact recAllowed_of_largeElim (largeElim_of_one_le h1) ls l
    · exact recAllowed_of_largeElim
        (largeElim_of_subsingleton (subsingleton_of_zero_ctors h0 (hEmptyCtors hind1 hct0))) ls l
    · obtain ⟨huniq, hord, hrec⟩ := hSingleSub c0 rc rfl hind1 hct1 hrc hffp
      exact recAllowed_of_largeElim
        (largeElim_of_subsingleton (subsingleton_of_checks h0 huniq hord hrec)) ls l

private theorem former_index_prefix {ζ : Sigs} {E : Env ζ} {ℓ p m k : Nat}
    {Γ Γ' : Metalean.Ctx ζ ℓ 0 p} {Δ : Metalean.Ctx ζ ℓ p m}
    (eq : CtxEquiv E Γ Γ') (wf : TeleWF E (fun _ => True) Γ Δ) (lo : p ≤ k) (hi : k < m) :
    CtxEquiv E (splitTele0 (p := k) (q := m - k) ((Γ ++ Δ).castEnd (by omega))).1
      (splitTele0 (p := k) (q := m - k) ((Γ' ++ Δ).castEnd (by omega))).1 ∧
    Metalean.Ctx.entry (Γ ++ Δ) (Nat.zero_le k) hi = Metalean.Ctx.entry (Γ' ++ Δ) (Nat.zero_le k) hi := by
  induction Δ with
  | nil => omega
  | @snoc n Δ A ih =>
    cases wf with
    | snoc pre _ =>
      by_cases last : k = n
      · subst k
        rw [Tele.append_snoc, Tele.append_snoc, splitTele0_snoc_last, splitTele0_snoc_last]
        exact ⟨ctxEquiv_append_right eq pre, by simp [Metalean.Ctx.entry]⟩
      · have hk : k < n := by omega
        rw [Tele.append_snoc, Tele.append_snoc, splitTele0_snoc_lt hk, splitTele0_snoc_lt hk]
        simpa [Metalean.Ctx.entry, last] using ih pre hk

local macro "former_index_reads% " world:term:max nodes:term:max walk:term:max
    np:term:max size:term:max params:term:max indices:term:max : term => `(
  let xs : List (U32 × U32) := $walk
  let m : Nat := $size
  ∀ k, $np ≤ k → ∀ (hk : k < m) (hx : k < xs.length),
    let pre := (splitTele0 (p := k) (q := m - k) (($params ++ $indices).castEnd (by omega))).1
    let A := Metalean.Ctx.entry ($params ++ $indices) (Nat.zero_le k) hk
    ∃ φ : U32 → Option (Var k),
      (∀ j (hj : j < k) i, $nodes (xs[j]'(by omega)).1.val = some (.Free i) → φ i = some ⟨j, hj⟩) ∧
      (∀ i, (∀ j (_ : j < k), $nodes (xs[j]'(by omega)).1.val ≠ some (.Free i)) → φ i = none) ∧
      ExprDenotes ($world).E .all ($world).B ($world).nodes ($world).srcLevels ($world).ps
        ($world).hnodup (varTele pre) φ (xs[k]'hx).2 A ∧
      ExprProjTeleOK ($world).E ($world).B ($world).nodes (xs[k]'hx).2 A)

private theorem former_index_reads {W : World} {T : LocalTable} {ctx : Ctx} {S : U32 → Bool}
    {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node} {xs : List (U32 × U32)}
    {p m : Nat} {Γ Γ' : Metalean.Ctx L.ζ L.ps.length 0 p} {Δ : Metalean.Ctx L.ζ L.ps.length p m}
    (size : m = 0 + xs.length)
    (pref : TelePrefixesMatch (W := W) (T := T) (Δ := ctx) S L nodes 0 .nil
      (fun _ => none) xs ((Γ ++ Δ).castEnd size))
    (wf : TeleWF L.E (fun _ => True) .nil Γ)
    (wi : TeleWF L.E (fun _ => True) Γ Δ) (eq : CtxEquiv L.E Γ Γ') :
    former_index_reads% L nodes xs p m Γ' Δ := by
  subst m
  intro _ _ k lo hi hx
  obtain ⟨φ, _, -, -, -, -, hits, misses, atK⟩ := pref k (Nat.zero_le _) hi.le
  obtain ⟨-, den, proj⟩ := atK hi
  simp only [Tele.castEnd, Tele.nil_append, Nat.sub_zero] at den proj
  obtain ⟨preEq, entryEq⟩ := former_index_prefix eq wi lo hi
  obtain ⟨wfPre, u, -, typed⟩ := teleWF_entry_ok (Δ := Γ ++ Δ) (teleWF_append_iff.mpr ⟨wf, by simpa using wi⟩) k hi
  dsimp only
  rw [← entryEq]
  refine ⟨φ, ?_, ?_, ?_, proj⟩
  · simpa only [Nat.sub_zero, Nat.zero_add] using fun j hj i cell => (hits j hj i cell).1
  · simpa only [Nat.sub_zero, Option.map_none] using misses
  · exact exprDenotes_ctxEquiv_toLeft den (by rw [varTele_letSubst, varTele_letSubst])
      (by rw [varTele_toCtx, varTele_toCtx]; exact ctxEquiv_symm preEq)
      (by rw [varTele_toCtx]; exact wfPre)
      ⟨.sort u, by rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact typed⟩

private theorem former_domain_schema {gate : LitGate} {en : nbe.Engine} {T : LocalTable} {Δ : Ctx}
    {w ef : U32} {xs : List (U32 × U32)}
    (steps : TeleStepsClean (engineWorld en) T Δ (termCell en.t.scope) w xs ef)
    (start : TermHasLit (engineWorld en).node gate w → (gate.nat = true ∧ ∃ n, (engineWorld en).ReservedSafe (engineWorld en).known.nat n) ∨
      (gate.str = true ∧ ∃ i, (engineWorld en).StringTypeSchema i))
    (cells : ∀ k (hk : k < xs.length), ∃ i, termCell en.t.scope (xs[k]'hk).1.val = some (.Free i)) :
    ∀ k (hk : k < xs.length), TermHasLit (engineWorld en).node gate (xs[k]'hk).2 →
      (gate.nat = true ∧ ∃ n, (engineWorld en).ReservedSafe (engineWorld en).known.nat n) ∨
      (gate.str = true ∧ ∃ i, (engineWorld en).StringTypeSchema i) := by
  induction steps with
  | stop => intro k hk; cases hk
  | @pi e a b x e2 e3 ef xs rb rx cell body arg inst step _ ih =>
    intro k hk lit
    cases k with
    | zero => exact start (.piDom cell lit)
    | succ k =>
      refine ih ?_ (fun j hj => cells (j+1) (Nat.succ_lt_succ hj)) k (Nat.lt_of_succ_lt_succ hk) lit
      intro reached
      rcases step with rfl | ⟨cert, -⟩
      · obtain ⟨i, free⟩ := cells 0 (Nat.zero_lt_succ _)
        have eq : rx = .free i := arg.functional (.free free)
        have raw := Layered.Nbe.RawTermDenotes.hasLit (g := gate) inst reached
        exact start (.piBody cell (Layered.Nbe.RawTermDenotes.termHasLit body (RawHasLit.substBlock
          (fun y hy => by simp only [List.mem_singleton] at hy; subst y; rw [eq]; exact id) raw)))
      · obtain ⟨_, _, _, _, _, _, _, _, inf, -⟩ := cert
        exact Derives.inferFullLit (g := gate) inf.derives_current reached

/-- A literal in a selected former domain has the support required by full inference,
including domains exposed by reduction along the telescope. -/
theorem former_binder_lit {gate : LitGate} {en : nbe.Engine} {T : LocalTable} {Δ : Ctx}
    {gs : Option inductive.Gadgets} {params : alloc.vec.Vec U32}
    {ty : U32} {np : Nat} {xs : List (U32 × U32)} {ul : Lvl}
    {l : U32} (cert : FormerCertCleanAt (engineWorld en) T Δ en gs params ty np xs ul l) :
    ∀ k (hk : k < xs.length), TermHasLit (engineWorld en).node gate (xs[k]'hk).2 →
      (gate.nat = true ∧ ∃ n, (engineWorld en).ReservedSafe (engineWorld en).known.nat n) ∨
      (gate.str = true ∧ ∃ i, (engineWorld en).StringTypeSchema i) := by
  have cells := cert.binder_cells
  obtain ⟨_, _, _, _, _, inf, _, first, steps, -⟩ := cert
  refine former_domain_schema steps ?_ (fun k hk => by
    obtain ⟨i, cell, -⟩ := cells k hk
    exact ⟨i, cell⟩)
  rcases first with rfl | ⟨changed, -⟩
  · exact Derives.inferFullLit (g := gate) inf.derives_current
  · obtain ⟨_, _, _, _, _, _, _, _, inf', -⟩ := changed
    exact Derives.inferFullLit (g := gate) inf'.derives_current

private theorem former_binder_schema {en : nbe.Engine} {T : LocalTable} {Δ : Ctx}
    {gs : Option inductive.Gadgets} {params : alloc.vec.Vec U32}
    {ty : U32} {np : Nat} {xs : List (U32 × U32)} {ul : Lvl}
    {l : U32} (cert : FormerCertCleanAt (engineWorld en) T Δ en gs params ty np xs ul l) :
    ∀ k (hk : k < xs.length), TermHasLit (engineWorld en).node strGate (xs[k]'hk).2 →
      ∃ i, (engineWorld en).StringTypeSchema i := by
  intro k hk lit
  rcases former_binder_lit (gate := strGate) cert k hk lit with ⟨eq, -⟩ | ⟨-, schema⟩
  · cases eq
  · exact schema

private theorem former_slot_schema {en : nbe.Engine} {xa : U32 × U32}
    {idx pt : U32} {o : Option U32}
    (domain : TermHasLit (engineWorld en).node strGate xa.2 → ∃ i, (engineWorld en).StringTypeSchema i)
    (fresh : ∃ q, VarOK en.t.scope en.locals xa.1 q ∧
      ∃ (ra : RawTerm) (g : inductive.Gadgets), RawTermDenotes (termCell en.t.scope) xa.2 ra ∧
        Unannotates g.unary.val g.binary.val ra q.2)
    (cell : termCell en.t.scope xa.1.val = some (.Free idx))
    (slot : en.locals.val[idx.val]? = some (pt, o))
    (lit : CTermHasStr (engineWorld en).node pt) : ∃ i, (engineWorld en).StringTypeSchema i := by
  obtain ⟨q, ⟨ty, val, hc, hl, hr⟩, ra, g, ha, hu⟩ := fresh
  rw [cell] at hc
  have eq : q.1 = idx := by cases hc; rfl
  rw [eq, slot] at hl
  cases hl
  exact domain (Layered.Nbe.RawTermDenotes.termHasLit ha
    (hu.lit.1 (Layered.Nbe.RawTermDenotes.hasLit hr lit.termHasLit)))

private theorem former_fresh_binder {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx}
    {g₁ : GenContextC} {L₁ : LogicalWorld} {S : U32 → Bool}
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en)
    (hSubW : WorldSubClosed (maskWorld (engineWorld ck1.en) S) (engineWorld ck1.en) S)
    (hKn : KnownClean (engineWorld ck1.en) S)
    (hStr : (∃ i, (engineWorld ck1.en).StringTypeSchema i) → StringKnownClean (engineWorld ck1.en) S)
    (hkm : GenKnownMatch (engineWorld ck1.en) g₁)
    (hL₁ : WorldAgreesC (maskWorld (engineWorld ck1.en) S) g₁ (fun c => S c = false) L₁)
    (hRes : ∀ c occ, L₁.B.resolve c = some occ → S c = false)
    (hLnd : L₁.nodes = termCell ck1.en.t.scope)
    (hGadSound : ∀ g, ck1.gadgets = some g → GadgetsSound L₁ g.unary.val g.binary.val) :
    ∀ {xa : U32 × U32} {xi : U32},
      (TermHasLit (engineWorld ck1.en).node strGate xa.2 → ∃ i, (engineWorld ck1.en).StringTypeSchema i) →
      termCell ck1.en.t.scope xa.1.val = some (.Free xi) →
      (∃ q, VarOK ck1.en.t.scope ck1.en.locals xa.1 q ∧
        ∃ ra g ty, ck1.gadgets = some g ∧
          RawTermDenotes (termCell ck1.en.t.scope) xa.2 ra ∧
          Unannotates g.unary.val g.binary.val ra q.2 ∧
          ck1.en.locals.val[q.1.val]? = some (ty, none)) →
      (∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) →
      ∀ {m : Nat} (Γk : Metalean.Ctx L₁.ζ L₁.ps.length 0 m) (ρk : VarMap L₁.ζ L₁.ps.length m)
        (φk : U32 → Option (Var m)) (Ak : Expr L₁.ζ L₁.ps.length m) (uk : Level L₁.ps.length),
        L₁.E[Γk] ⊢ ok →
        RigidDomBelow ρk.rigid 0 →
        LocalsPartialOK (engineWorld ck1.en) L₁ Γk ρk (G1.locals Δ1.context) →
        FreeMapAgrees ρk.loc φk Subst.id →
        (∀ lid l, G1.locals Δ1.context lid = some l → (ρk.loc l.index).isSome →
          CleanVal (engineWorld ck1.en) S (fun idx => (ρk.loc idx).isSome) l.ty ∧
          (∀ eVal, l.value = some eVal →
            CleanTerm (engineWorld ck1.en) S (fun idx => (ρk.loc idx).isSome) eVal)) →
        (∀ i, Avoids (engineWorld ck1.en) xa.2 i) →
        ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele Γk) φk xa.2 Ak →
        ExprProjTeleOK L₁.E L₁.B L₁.nodes xa.2 Ak →
        (L₁.E[Γk] ⊢ Ak : .sort uk) →
        ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val →
          l.ty.Below 0 ∧ l.value = none ∧
          CleanVal (engineWorld ck1.en) S (fun idx => (ρk.loc idx).isSome) l.ty ∧
          ∃ T_slot, RepC (engineWorld ck1.en) L₁ Γk ρk l.ty T_slot ∧ (L₁.E[Γk] ⊢ Ak ≡ T_slot typ) := by
    intro xa xi domain hci hPol hLocB m Γk ρk φk Ak uk hΓk hβk hPartk hFreek hCleanTk havAk hDenAk hPtAk hTyAk
      lid l hgl hidx
    obtain ⟨hb0, hvalNone⟩ := hLocB lid l hgl hidx
    obtain ⟨q, ⟨ty0, val0, hcq, hloc0, hty0Raw⟩, ra, g, ty, hgs, hra, hUn, hlocq⟩ := hPol
    have hq1 : q.1 = xi := by rw [hci] at hcq; cases hcq; rfl
    subst hq1
    have hty0Eq : ty0 = ty ∧ val0 = none := by
      rw [hloc0] at hlocq; simpa using hlocq
    obtain ⟨rfl, rfl⟩ := hty0Eq
    obtain ⟨tyExpr, hgetE, hev⟩ := hinv1.extra.openLocals lid l hgl
    rw [hidx, hvalNone, hlocq] at hgetE
    have htyExprEq : tyExpr = ty0 := by simpa using hgetE.symm
    subst htyExprEq
    have hEval : Replays (engineWorld ck1.en) G1.locals Δ1 (.eval CEnv.empty tyExpr l.ty) :=
      Evidence.replays hev rfl
    obtain ⟨A_slot, hDenSlot, hPtSlot, hEqSlot⟩ :=
      unannotates_defeq (hGadSound g hgs) hΓk (sub := Subst.id) hUn
        (by rw [hLnd]; exact hra) (by rw [hLnd]; exact hty0Raw)
        hDenAk hPtAk (by simpa [Expr.subst_id] using hTyAk)
    have hEqSlot' : L₁.E[Γk] ⊢ Ak ≡ A_slot : .sort uk := by simpa [Expr.subst_id] using hEqSlot
    have hmbRa : ra.maxBound ≤ 0 := maxBound_le_of_avoids (fun _ => rfl) hra (fun i _ => havAk i)
    have hmbQ : q.2.maxBound ≤ 0 := Nat.le_trans (unannotates_maxBound_le hUn) hmbRa
    have havTy : ∀ i, Avoids (engineWorld ck1.en) tyExpr i :=
      fun i => avoids_of_maxBound (fun _ => rfl) hty0Raw hmbQ (Nat.zero_le i)
    obtain ⟨hCleanTy, T_slot, hRepSlot, hEqT⟩ :=
      binderLocal_of_open_eval S hSubW hKn (fun lit => hStr (former_slot_schema (en := ck1.en)
        domain ⟨q, ⟨tyExpr, none, hcq, hloc0, hty0Raw⟩, ra, g, hra, hUn⟩ hci hloc0 lit)) hkm L₁ (fun u => by rw [hLnd]; rfl)
        hΓk hβk hPartk hFreek hCleanTk hEval hL₁ hRes
        havTy hDenSlot hPtSlot hEqSlot'.right (TypeEq.ofDefEq hEqSlot')
    exact ⟨hb0, hvalNone, hCleanTy, T_slot, hRepSlot, hEqT⟩

/-- Read the selected former telescopes in the masked world, retaining the local map
and domain denotation for each index over the unified parameter context. -/
theorem formers_of_selected_walks
    {rows : U32 → Option env.Decl}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {ul : Lvl}
    {params : alloc.vec.Vec U32} {inds : alloc.vec.Vec inductive.Ind} {i0 : inductive.Ind}
    {g₁ : GenContextC} (L₁ : LogicalWorld)
    (hi0 : inds.val[0]? = some i0)
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en)
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld (engineWorld ck1.en) S) (engineWorld ck1.en) S)
    (hKn : KnownClean (engineWorld ck1.en) S)
    (hStr : (∃ i, (engineWorld ck1.en).StringTypeSchema i) → StringKnownClean (engineWorld ck1.en) S)
    (hkm : GenKnownMatch (engineWorld ck1.en) g₁)
    (huns : Δ1.unsafe_ = false)
    (hL₁ : WorldAgreesC (maskWorld (engineWorld ck1.en) S) g₁ (fun c => S c = false) L₁)
    (hRes : ∀ c occ, L₁.B.resolve c = some occ → S c = false)
    (hLnd : L₁.nodes = termCell ck1.en.t.scope)
    (hLps : L₁.ps = Δ1.params) (hLu : L₁.unsafe_ = false)
    (hLsrc : ∀ u : U32, L₁.srcLevels u.val = arenaCell ck1.en.t.u.levels u.val)
    (hLsrcNat : ∀ k : Nat, L₁.srcLevels k = arenaCell ck1.en.t.u.levels k)
    (hRowW : ∀ n row, rows n = some row → (engineWorld ck1.en).decl n = some (declInfo row))
    (hgI1 : GadgetsInv ck1.en.t rows ck1.gadgets)
    (selected : Fin inds.val.length → List (U32 × U32))
    (sortLevel : Fin inds.val.length → U32)
    (hClean : ∀ (s : Fin inds.val.length),
      let xs := selected s
      xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
        FormerCertCleanAt (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
          (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul (sortLevel s) ∧
        (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
          ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
        ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
          (decide (s.val = 0)) i0.params.val k (xs[k]'hk))
    (hNoFree : ∀ (s : Fin inds.val.length),
      ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i)
    (hNames : ∀ (s : Fin inds.val.length) c,
      CTermNames (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty c → S c = false) :
    (∀ g, ck1.gadgets = some g → GadgetsSound L₁ g.unary.val g.binary.val) ∧
    ∃ (Δ_params₀ : Metalean.Ctx L₁.ζ L₁.ps.length 0 i0.params.val) (lv₀ : Level L₁.ps.length),
      TeleWF L₁.E (fun _ => True) .nil Δ_params₀ ∧
      LvlDenotes L₁.ps ul lv₀ ∧
      (∀ h : 0 < inds.val.length, UnivDenotes L₁.srcLevels L₁.ps L₁.hnodup (sortLevel ⟨0, h⟩) lv₀) ∧
      (∀ (k : Nat) (hk : k < i0.params.val) (y idx : U32), params.val[k]? = some y →
        termCell ck1.en.t.scope y.val = some (.Free idx) →
        ∃ (pt : U32) (φ_k₀ : U32 → Option (Var k)) (lt₀' : Expr L₁.ζ L₁.ps.length k) (lvx₀ : Level L₁.ps.length),
          ck1.en.locals.val[idx.val]? = some (pt, none) ∧
          (∀ j (hj : j < k) y' xj, params.val[j]? = some y' →
            termCell ck1.en.t.scope y'.val = some (.Free xj) → φ_k₀ xj = some ⟨j, hj⟩) ∧
          (∀ fv, (∀ j, j < k → ∀ y', params.val[j]? = some y' →
            termCell ck1.en.t.scope y'.val ≠ some (.Free fv)) → φ_k₀ fv = none) ∧
          (∀ i, Avoids (engineWorld ck1.en) pt i) ∧
          ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele (splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1) φ_k₀ pt lt₀' ∧
          ExprProjTeleOK L₁.E L₁.B L₁.nodes pt lt₀' ∧
          (L₁.E[(splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1] ⊢ lt₀' : .sort lvx₀) ∧
          (L₁.E[(splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1] ⊢ lt₀' ≡ Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk typ)) ∧
      ∀ (s : Fin inds.val.length),
        ∃ (Δ_idx : Metalean.Ctx L₁.ζ L₁.ps.length i0.params.val (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
          (ty' : Expr L₁.ζ L₁.ps.length 0),
          TeleWF L₁.E (fun _ => True) Δ_params₀ Δ_idx ∧
          ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup .nil (fun _ => none)
            (inds.val[s.val]'s.isLt).d.ty ty' ∧
          ExprProjTeleOK L₁.E L₁.B L₁.nodes (inds.val[s.val]'s.isLt).d.ty ty' ∧
          (L₁.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) ∧
          (former_index_reads% L₁ (termCell ck1.en.t.scope) (selected s) i0.params.val
            (i0.params.val + (inds.val[s.val]'s.isLt).indices.val) Δ_params₀ Δ_idx) := by
  have hGadSound : ∀ g, ck1.gadgets = some g → GadgetsSound L₁ g.unary.val g.binary.val :=
    fun g hg => gadgetsSound_of_gadgetsInv hL₁ hgI1 hg (fun n d occ hr hresolve => by
      rw [maskWorld_decl_of_clean (hRes n occ hresolve)]
      exact hRowW n d hr) hLnd hLsrcNat
  have h0lt : 0 < inds.val.length := by
    cases hl : inds.val with
    | nil => rw [hl] at hi0; cases hi0
    | cons _ _ => simp
  -- Process family `s = 0` first to obtain `Δ_params₀`, `lv₀`, and the parameter-local denotation table.
  let xs₀ := selected ⟨0, h0lt⟩
  obtain ⟨hLen₀, hClean₀, hLoc₀, hPol₀⟩ := hClean ⟨0, h0lt⟩
  have room₀ : i0.params.val ≤ xs₀.length := hLen₀.symm ▸ Nat.le_add_right ..
  obtain ⟨Δ_params₀, Δ_idx₀, _, _, lv₀, ty₀', hWFp₀, hWFi₀, _, _, _, _, _, _, _, hBfs₀, hBinders₀, hPref₀, hLvD₀, rawSort, hTyD₀,
    hTyP₀, hTyEq₀⟩ :=
    formerCert_to_teleWF_inv S hSubW hKn hStr hkm huns L₁ hL₁ hRes
      (fun _ => rfl) hLnd hLps hLu hLsrc (fun _ _ => True) trivial hLen₀ hClean₀ 0
      (hNoFree ⟨0, h0lt⟩) (hNames ⟨0, h0lt⟩)
      (fun k hk xi hci _ _ Γk ρk φk Ak uk hΓk _ hβk hPartk hFreek hCleanTk _ _ havAk hDenAk hPtAk hTyAk =>
        ⟨trivial, former_fresh_binder hinv1 hSubW hKn hStr hkm hL₁ hRes hLnd hGadSound (former_binder_schema hClean₀ k hk) hci ((hPol₀ k hk).1 (.inl (by simp))) (hLoc₀ k hk xi hci)
          Γk ρk φk Ak uk hΓk hβk hPartk hFreek hCleanTk havAk hDenAk hPtAk hTyAk⟩)
  -- Per-parameter local denotation table in `Δ_params₀`, extracted once from `s = 0`.
  have hParam0 : ∀ (k : Nat) (hk : k < i0.params.val),
      let Δ_pre₀ : Metalean.Ctx L₁.ζ L₁.ps.length 0 k :=
        (splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1
      ∃ (φ_k₀ : U32 → Option (Var k)),
        (∀ j (hj : j < k) xj, termCell ck1.en.t.scope (xs₀[j]'(by omega)).1.val = some (.Free xj) →
          φ_k₀ xj = some ⟨j, hj⟩) ∧
        (∀ fv, (∀ j (hj : j < k), termCell ck1.en.t.scope (xs₀[j]'(by omega)).1.val ≠ some (.Free fv)) →
          φ_k₀ fv = none) ∧
        (∀ (idx pt : U32) (o : Option U32),
          termCell ck1.en.t.scope (xs₀[k]'(by omega)).1.val = some (.Free idx) →
          ck1.en.locals.val[idx.val]? = some (pt, o) →
          ∃ (lt₀' : Expr L₁.ζ L₁.ps.length k) (lvx₀ : Level L₁.ps.length),
            (∀ i, Avoids (engineWorld ck1.en) pt i) ∧
            ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele Δ_pre₀) φ_k₀ pt lt₀' ∧
            ExprProjTeleOK L₁.E L₁.B L₁.nodes pt lt₀' ∧
            (L₁.E[Δ_pre₀] ⊢ lt₀' : .sort lvx₀) ∧
            (L₁.E[Δ_pre₀] ⊢ lt₀' ≡ Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk typ)) := by
    intro k hk
    obtain ⟨φ_k₀, _, _, _, _, hMap₀, hOut₀, hAv₀, hDen₀, hPt₀⟩ := hBinders₀ k hk
    refine ⟨φ_k₀, fun j hj xj hcj => (hMap₀ j hj xj hcj).1, hOut₀, fun idx pt o hci hloc => ?_⟩
    obtain ⟨q, ⟨ty0, val0, hcq, hloc0, hty0Raw⟩, ra, g, ty, hgs, hra, hUn, hlocq⟩ :=
      (hPol₀ k (by omega)).1 (.inl (by simp))
    have hq1 : q.1 = idx := by rw [hci] at hcq; cases hcq; rfl
    subst hq1
    have hptEq : pt = ty ∧ o = none := by rw [hloc] at hlocq; simpa using hlocq
    obtain ⟨rfl, rfl⟩ := hptEq
    have hty0Eq : ty0 = pt ∧ val0 = none := by rw [hloc0] at hlocq; simpa using hlocq
    obtain ⟨rfl, rfl⟩ := hty0Eq
    obtain ⟨hPreOK, u₀, _, hEntryTy₀⟩ := teleWF_entry_typed hWFp₀ k hk
    obtain ⟨lt₀', hDenPt, hPtPt, hEqPt⟩ :=
      unannotates_defeq (hGadSound g hgs) hPreOK (sub := Subst.id) hUn
        (by rw [hLnd]; exact hra) (by rw [hLnd]; exact hty0Raw)
        hDen₀ hPt₀ (by simpa [Expr.subst_id] using hEntryTy₀)
    have hEqPt' : L₁.E[(splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1] ⊢
        Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk ≡ lt₀' : .sort u₀ := by
      simpa [Expr.subst_id] using hEqPt
    have hmbRa : ra.maxBound ≤ 0 := maxBound_le_of_avoids (fun _ => rfl) hra (fun i _ => hAv₀ i)
    have hmbQ : q.2.maxBound ≤ 0 := Nat.le_trans (unannotates_maxBound_le hUn) hmbRa
    have havPt : ∀ i, Avoids (engineWorld ck1.en) ty0 i :=
      fun i => avoids_of_maxBound (fun _ => rfl) hty0Raw hmbQ (Nat.zero_le i)
    exact ⟨lt₀', u₀, havPt, hDenPt, hPtPt, hEqPt'.right, TypeEq.ofDefEq hEqPt'.symm⟩
  refine ⟨hGadSound, Δ_params₀, lv₀, hWFp₀, hLvD₀, fun _ => rawSort, fun k hk y idx hy hcy => ?_, fun s => ?_⟩
  · have hyk : (xs₀[k]'(by omega)).1 = y := by
      obtain ⟨_, _, h, _⟩ := hBfs₀ k (by omega)
      rw [h hk] at hy
      exact Option.some.inj hy
    obtain ⟨φ_k₀, hMap, hOut, hTab⟩ := hParam0 k hk
    obtain ⟨q, ⟨_, _, hcq, _, _⟩, _, _, ty, _, _, _, hlocq⟩ := (hPol₀ k (by omega)).1 (.inl (by simp))
    have hcq' : termCell ck1.en.t.scope y.val = some (.Free q.1) := by rw [← hyk]; exact hcq
    have hq1 : q.1 = idx := by rw [hcy] at hcq'; cases hcq'; rfl
    subst hq1
    obtain ⟨lt, lvx, hav, hden, hpt, hty, heq⟩ := hTab q.1 ty none (by rw [hyk]; exact hcy) hlocq
    refine ⟨ty, φ_k₀, lt, lvx, hlocq, fun j hj y' xj hy' hc' => hMap j hj xj ?_, fun fv hfv => hOut fv ?_,
      hav, hden, hpt, hty, heq⟩
    · obtain ⟨_, _, h, _⟩ := hBfs₀ j (by omega)
      rw [h (by omega)] at hy'
      cases hy'
      exact hc'
    · intro j hj hc
      obtain ⟨_, _, h, _⟩ := hBfs₀ j (by omega)
      exact hfv j hj _ (h (by omega)) hc
  by_cases hs0 : s.val = 0
  · have hEqS : s = ⟨0, h0lt⟩ := Fin.ext hs0
    subst hEqS
    exact ⟨Δ_idx₀, ty₀', hWFi₀, hTyD₀, hTyP₀, hTyEq₀,
      former_index_reads (by omega) hPref₀ hWFp₀ hWFi₀ (by
        simpa using ctxEquiv_append_right .nil hWFp₀)⟩
  · -- Mutual family `s > 0`: walk its telescope in lockstep `CtxEquiv` with `Δ_params₀`.
    let xs_s := selected s
    obtain ⟨hLen_s, hClean_s, hLoc_s, hPol_s⟩ := hClean s
    have room_s : i0.params.val ≤ xs_s.length := hLen_s.symm ▸ Nat.le_add_right ..
    have hBfs_s : ∀ k (hk : k < xs_s.length),
        BinderFact (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params i0.params.val k (xs_s[k]'hk) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hBfs', _, _⟩ := hClean_s
      exact hBfs'
    have hxsParamEq : ∀ j (hj : j < i0.params.val),
        (xs_s[j]'(by omega)).1 = (xs₀[j]'(by omega)).1 := by
      intro j hj
      obtain ⟨_, _, h1, _⟩ := hBfs_s j (by omega)
      obtain ⟨_, _, h2, _⟩ := hBfs₀ j (by omega)
      have h1' := h1 hj
      have h2' := h2 hj
      rw [h1'] at h2'
      exact Option.some.inj h2'
    let P_ctx : ∀ {m : Nat}, Metalean.Ctx L₁.ζ L₁.ps.length 0 m → (U32 → Option (Var m)) → Prop :=
      fun {m} Γm φm =>
        (∀ (p : Nat) (hp : p ≤ i0.params.val) (hpm : p ≤ m),
          CtxEquiv L₁.E
            (splitTele0 (p := p) (q := m - p) (Γm.castEnd (by omega))).1
            (splitTele0 (p := p) (q := i0.params.val - p) (Δ_params₀.castEnd (by omega))).1) ∧
        (∀ (j : Nat) (hj : j < m) (hjx : j < xs_s.length) (xj : U32),
          termCell ck1.en.t.scope (xs_s[j]'hjx).1.val = some (.Free xj) →
          φm xj = some ⟨j, hj⟩) ∧
        (∀ (fv : U32),
          (∀ (j : Nat) (hj : j < m) (hjx : j < xs_s.length),
            termCell ck1.en.t.scope (xs_s[j]'hjx).1.val ≠ some (.Free fv)) →
          φm fv = none)
    have hP0 : P_ctx .nil (fun _ => none) := by
      refine ⟨fun p hp hpm => ?_, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
      have hp0 : p = 0 := Nat.eq_zero_of_le_zero hpm
      subst hp0
      generalize (splitTele0 (p := 0) (q := 0 - 0) ((.nil : Metalean.Ctx L₁.ζ L₁.ps.length 0 0).castEnd _)).1 = T1
      generalize (splitTele0 (p := 0) (q := i0.params.val - 0) (Δ_params₀.castEnd _)).1 = T2
      cases T1; cases T2; exact .nil
    obtain ⟨Δ_params_s, Δ_idx_s, _, _, lv_s, ty_s', hWFp_s, hWFi_s, ⟨φF', hPF_s⟩,
        _, _, _, _, _, _, _, _, hPref_s, hLvD_s, -, hTyD_s, hTyP_s, hTyEq_s⟩ :=
      formerCert_to_teleWF_inv S hSubW hKn hStr hkm huns L₁ hL₁ hRes
        (fun _ => rfl) hLnd hLps hLu hLsrc P_ctx hP0 hLen_s hClean_s 0
        (hNoFree s) (hNames s)
        (fun k hk xi hci m hm Γk ρk φk Ak uk hΓk hPkCtx hβk hPartk hFreek hCleanTk hPrek hFreshk
            havAk hDenAk hPtAk hTyAk => by
          subst m
          obtain ⟨hPeq, hPmap, hPout⟩ := hPkCtx
          have hPmap1 : ∀ (j : Nat) (hj : j < k + 1) (hjx : j < xs_s.length) (xj : U32),
              termCell ck1.en.t.scope (xs_s[j]'hjx).1.val = some (.Free xj) →
              extendFree φk xi xj = some ⟨j, hj⟩ := by
            intro j hj hjx xj hcj
            by_cases hjk : j = k
            · subst hjk
              rw [hci] at hcj; cases hcj
              simp [extendFree]
            · have hlt : j < k := by omega
              have hne : xj ≠ xi := by
                intro heq; subst heq
                have := hPrek j hlt xj hcj
                rw [hFreshk] at this; simp at this
              simp only [extendFree, hne, ↓reduceIte, liftFree, hPmap j hlt hjx xj hcj]
              rfl
          have hPout1 : ∀ (fv : U32),
              (∀ (j : Nat) (hj : j < k + 1) (hjx : j < xs_s.length),
                termCell ck1.en.t.scope (xs_s[j]'hjx).1.val ≠ some (.Free fv)) →
              extendFree φk xi fv = none := by
            intro fv hnot
            have hne : fv ≠ xi := fun heq => hnot k (Nat.lt_succ_self k) hk (heq ▸ hci)
            have hnot' : ∀ j (hj : j < k) (hjx : j < xs_s.length),
                termCell ck1.en.t.scope (xs_s[j]'hjx).1.val ≠ some (.Free fv) :=
              fun j hj hjx => hnot j (Nat.lt_succ_of_lt hj) hjx
            simp [extendFree, hne, liftFree, hPout fv hnot']
          by_cases hk_lt : k < i0.params.val
          · -- Reused parameter `k < np`: unify with `Δ_params₀[k]` via `ParamCert`.
            have hEqPre : CtxEquiv L₁.E Γk
                (splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1 := by
              have h0 := hPeq k (Nat.le_of_lt hk_lt) (Nat.le_refl k)
              rwa [splitTele0_self Γk] at h0
            obtain ⟨φ_k₀, hMap₀, hOut₀, hPtSpec₀⟩ := hParam0 k hk_lt
            have hφEq : φk = φ_k₀ := by
              funext fv
              by_cases hex : ∃ (j : Nat) (hj : j < k),
                  termCell ck1.en.t.scope (xs_s[j]'(by omega)).1.val = some (.Free fv)
              · obtain ⟨j, hj, hcj⟩ := hex
                have hcj₀ : termCell ck1.en.t.scope (xs₀[j]'(by omega)).1.val = some (.Free fv) := by
                  rw [← hxsParamEq j (Nat.lt_trans hj hk_lt)]; exact hcj
                rw [hPmap j hj (by omega) fv hcj, hMap₀ j hj fv hcj₀]
              · have hnotS : ∀ j (hj : j < k) (hjx : j < xs_s.length),
                    termCell ck1.en.t.scope (xs_s[j]'hjx).1.val ≠ some (.Free fv) :=
                  fun j hj _ hcj => hex ⟨j, hj, hcj⟩
                have hnot0 : ∀ j (hj : j < k),
                    termCell ck1.en.t.scope (xs₀[j]'(by omega)).1.val ≠ some (.Free fv) :=
                  fun j hj hcj => hex ⟨j, hj, by rw [hxsParamEq j (Nat.lt_trans hj hk_lt)]; exact hcj⟩
                rw [hPout fv hnotS, hOut₀ fv hnot0]
            obtain ⟨hPre₀OK, _, _, _⟩ := teleWF_entry_typed hWFp₀ k hk_lt
            have hPtInΓ : ∀ (idx pt : U32) (o : Option U32),
                termCell ck1.en.t.scope (xs_s[k]'hk).1.val = some (.Free idx) →
                ck1.en.locals.val[idx.val]? = some (pt, o) →
                ∃ (lt₀' : Expr L₁.ζ L₁.ps.length k) (lvx₀ : Level L₁.ps.length),
                  (∀ i, Avoids (engineWorld ck1.en) pt i) ∧
                  ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele Γk) φk pt lt₀' ∧
                  ExprProjTeleOK L₁.E L₁.B L₁.nodes pt lt₀' ∧
                  (L₁.E[Γk] ⊢ lt₀' : .sort lvx₀) ∧
                  (L₁.E[Γk] ⊢ lt₀' ≡ Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk_lt typ) := by
              intro idx pt o hci' hloc'
              have hci₀ : termCell ck1.en.t.scope (xs₀[k]'(by omega)).1.val = some (.Free idx) := by
                rw [← hxsParamEq k hk_lt]; exact hci'
              obtain ⟨lt₀', lvx₀, havPt, hDenPt₀, hPtPt₀, hTyPt₀, hEqPt₀⟩ := hPtSpec₀ idx pt o hci₀ hloc'
              have hDenPt : ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele Γk) φk pt lt₀' := by
                rw [hφEq]
                exact exprDenotes_ctxEquiv_toLeft hDenPt₀
                  (by rw [varTele_letSubst, varTele_letSubst])
                  (by rw [varTele_toCtx, varTele_toCtx]; exact hEqPre)
                  (by rw [varTele_toCtx]; exact hPre₀OK)
                  ⟨.sort lvx₀, by rw [varTele_toCtx, varTele_letSubst, Expr.subst_id]; exact hTyPt₀⟩
              exact ⟨lt₀', lvx₀, havPt, hDenPt, hPtPt₀, ctxEquiv_toLeft hEqPre hTyPt₀,
                typeEq_ctxEquiv_toLeft hEqPre hEqPt₀⟩
            have hPC : ParamCert (engineWorld ck1.en) G1.locals Δ1 ck1.en (xs_s[k]'hk).2 (xs_s[k]'hk).1 :=
              (hPol_s k hk).2 ⟨by simp [hs0], hk_lt⟩
            have slotClean : ∀ {idx pt o}, termCell ck1.en.t.scope (xs_s[k]'hk).1.val = some (.Free idx) →
                ck1.en.locals.val[idx.val]? = some (pt, o) → CTermHasStr (engineWorld ck1.en).node pt →
                  StringKnownClean (engineWorld ck1.en) S := by
              intro idx pt o cell slot reached
              rw [hxsParamEq k hk_lt] at cell
              obtain ⟨q, hv, ra, g, _, _, ha, hu, -⟩ := (hPol₀ k (by omega)).1 (.inl (by simp))
              exact hStr (former_slot_schema (en := ck1.en) (xa := xs₀[k]'(Nat.lt_of_lt_of_le hk_lt room₀))
                (former_binder_schema hClean₀ k (by omega)) ⟨q, hv, ra, g, ha, hu⟩ cell slot reached)
            have hAkEntry : L₁.E[Γk] ⊢ Ak ≡ Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk_lt typ := by
              simpa [Expr.subst_id] using
                paramCert_to_typeEq (en := ck1.en) (a := (xs_s[k]'hk).2) (x := (xs_s[k]'hk).1)
                  S hSubW hKn (by
                    rintro (lit | ⟨_, _, _, cell, slot, lit⟩)
                    · exact hStr (former_binder_schema hClean_s k hk lit.termHasLit)
                    · exact slotClean cell slot lit) hkm hPC L₁ hL₁ hRes (fun u => by rw [hLnd]; rfl) 0 Γk ρk
                  (varTele Γk) φk Subst.id
                  hΓk (fun v => ⟨Γk.get v, hΓk.var v⟩) hβk hPartk hCleanTk (fun fv v hfv => hFreek.1 fv v hfv)
                  (fun i _ => havAk i) Ak uk hDenAk hPtAk (by simpa [Expr.subst_id] using hTyAk)
                  (Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk_lt)
                  (fun idx pt o hci' hloc' => by
                    obtain ⟨lt₀', lvx₀, havPt, hDenPt, hPtPt, hTyPt, hEqPt⟩ := hPtInΓ idx pt o hci' hloc'
                    exact ⟨lt₀', lvx₀, fun i _ => havPt i, hDenPt, hPtPt,
                      by simpa [Expr.subst_id] using hTyPt,
                      by simpa [Expr.subst_id] using hEqPt⟩)
            refine ⟨⟨fun p hp hpm => ?_, hPmap1, hPout1⟩, fun lid l hgl hidx => ?_⟩
            · by_cases hpk : p ≤ k
              · by_cases hplt : p < k
                · rw [splitTele0_snoc_lt hplt Γk Ak]
                  exact hPeq p hp hpk
                · have hpeq : p = k := by omega
                  subst hpeq
                  rw [splitTele0_snoc_last Γk Ak]
                  exact hEqPre
              · have hpeq : p = k + 1 := by omega
                subst hpeq
                rw [splitTele0_self (Γk.snoc Ak), splitTele0_succ Δ_params₀ k hk_lt]
                exact .snoc hEqPre hAkEntry
            · obtain ⟨hb0, hvalNone⟩ := hLoc_s k hk xi hci lid l hgl hidx
              obtain ⟨tyExpr, hgetE, hev⟩ := hinv1.extra.openLocals lid l hgl
              rw [hidx, hvalNone] at hgetE
              obtain ⟨lt₀', lvx₀, havPt, hDenPt, hPtPt, hTyPt, hEqPt⟩ := hPtInΓ xi tyExpr none hci hgetE
              have hAkLt : L₁.E[Γk] ⊢ Ak ≡ lt₀' typ := hAkEntry.trans hEqPt.symm
              obtain ⟨hCleanTy, T_slot, hRepSlot, hEqT⟩ :=
                binderLocal_of_open_eval S hSubW hKn (slotClean hci hgetE) hkm L₁ (fun u => by rw [hLnd]; rfl)
                  hΓk hβk hPartk hFreek hCleanTk (Evidence.replays hev rfl) hL₁ hRes
                  havPt hDenPt hPtPt hTyPt hAkLt
              exact ⟨hb0, hvalNone, hCleanTy, T_slot, hRepSlot, hEqT⟩
          · -- Index binder `np ≤ k`: opened fresh, and `p ≤ np ≤ k` preserves `P_ctx`.
            have hge : i0.params.val ≤ k := Nat.le_of_not_lt hk_lt
            refine ⟨⟨fun p hp _ => ?_, hPmap1, hPout1⟩,
              former_fresh_binder hinv1 hSubW hKn hStr hkm hL₁ hRes hLnd hGadSound (former_binder_schema hClean_s k hk) hci ((hPol_s k hk).1 (.inr hge)) (hLoc_s k hk xi hci)
                Γk ρk φk Ak uk hΓk hβk hPartk hFreek hCleanTk havAk hDenAk hPtAk hTyAk⟩
            by_cases hplt : p < k
            · rw [splitTele0_snoc_lt hplt Γk Ak]
              exact hPeq p hp (Nat.le_of_lt hplt)
            · have hpeq : p = k := by omega
              subst hpeq
              rw [splitTele0_snoc_last Γk Ak]
              have h0 := hPeq p hp (Nat.le_refl p)
              rwa [splitTele0_self Γk] at h0)
    have hCtxEq : CtxEquiv L₁.E Δ_params_s Δ_params₀ := by
      have h0 := hPF_s.1 i0.params.val (Nat.le_refl _) (by omega)
      rw [splitTele0_append_left Δ_params_s Δ_idx_s, splitTele0_self Δ_params₀] at h0
      exact h0
    have hWFi_on0 : TeleWF L₁.E (fun _ => True) Δ_params₀ Δ_idx_s :=
      teleWF_ctxEquiv_transport hCtxEq hWFi_s
    have hAppEq : CtxEquiv L₁.E (Δ_params_s ++ Δ_idx_s) (Δ_params₀ ++ Δ_idx_s) :=
      ctxEquiv_append_right hCtxEq hWFi_s
    have hAppOK : L₁.E[Δ_params_s ++ Δ_idx_s] ⊢ ok :=
      teleWF_ctxOK (teleWF_ctxOK_nil hWFp_s) hWFi_s
    have hlvEq : lv_s = lv₀ := Level.ext (lvlDenotes_eval_eq L₁.hnodup hLvD_s hLvD₀)
    have hSortEq : L₁.E[Δ_params_s ++ Δ_idx_s] ⊢ .sort lv_s ≡ .sort lv₀ typ := by
      rw [hlvEq]
      exact TypeEq.ofDefEq .sortDF
    have hPiEq : L₁.E[.nil] ⊢ (Δ_params_s ++ Δ_idx_s).pi (.sort lv_s) ≡ (Δ_params₀ ++ Δ_idx_s).pi (.sort lv₀) typ :=
      ctxEquiv_pi_typeEq L₁.hE hAppOK hAppEq hSortEq
    exact ⟨Δ_idx_s, ty_s', hWFi_on0, hTyD_s, hTyP_s, hTyEq_s.trans hPiEq,
      former_index_reads (by omega) hPref_s hWFp_s hWFi_s hCtxEq⟩

/-- Choose one telescope walk per former from Phase 1's clean certificates and project
`formers_of_selected_walks` to gadget soundness, the unified parameter and index telescopes,
the result level and the type equality of every former. -/
theorem formers_of_generate_inner
    {rows : U32 → Option env.Decl}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {ul : Lvl}
    {params : alloc.vec.Vec U32} {inds : alloc.vec.Vec inductive.Ind} {i0 : inductive.Ind}
    {g₁ : GenContextC} (L₁ : LogicalWorld)
    (hi0 : inds.val[0]? = some i0)
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en)
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld (engineWorld ck1.en) S) (engineWorld ck1.en) S)
    (hKn : KnownClean (engineWorld ck1.en) S) (hStr : StringKnownClean (engineWorld ck1.en) S)
    (hkm : GenKnownMatch (engineWorld ck1.en) g₁)
    (huns : Δ1.unsafe_ = false)
    (hL₁ : WorldAgreesC (engineWorld ck1.en) g₁ (fun c => S c = false) L₁)
    (hRes : ∀ c occ, L₁.B.resolve c = some occ → S c = false)
    (hLnd : L₁.nodes = termCell ck1.en.t.scope)
    (hLps : L₁.ps = Δ1.params) (hLu : L₁.unsafe_ = false)
    (hLsrc : ∀ u : U32, L₁.srcLevels u.val = arenaCell ck1.en.t.u.levels u.val)
    (hLsrcNat : ∀ k : Nat, L₁.srcLevels k = arenaCell ck1.en.t.u.levels k)
    (hRowW : ∀ n row, rows n = some row → (engineWorld ck1.en).decl n = some (declInfo row))
    (hgI1 : GadgetsInv ck1.en.t rows ck1.gadgets)
    (hClean : ∀ (s : Fin inds.val.length),
      ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
        FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
          (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
        (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
          ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
        ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
          (decide (s.val = 0)) i0.params.val k (xs[k]'hk))
    (hNoFree : ∀ (s : Fin inds.val.length),
      ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i)
    (hNames : ∀ (s : Fin inds.val.length) c,
      CTermNames (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty c → S c = false) :
    (∀ g, ck1.gadgets = some g → GadgetsSound L₁ g.unary.val g.binary.val) ∧
    ∃ (Δ_params₀ : Metalean.Ctx L₁.ζ L₁.ps.length 0 i0.params.val) (lv₀ : Level L₁.ps.length),
      TeleWF L₁.E (fun _ => True) .nil Δ_params₀ ∧
      LvlDenotes L₁.ps ul lv₀ ∧
      (∀ (k : Nat) (hk : k < i0.params.val) (y idx : U32), params.val[k]? = some y →
        termCell ck1.en.t.scope y.val = some (.Free idx) →
        ∃ (pt : U32) (φ_k₀ : U32 → Option (Var k)) (lt₀' : Expr L₁.ζ L₁.ps.length k) (lvx₀ : Level L₁.ps.length),
          ck1.en.locals.val[idx.val]? = some (pt, none) ∧
          (∀ j (hj : j < k) y' xj, params.val[j]? = some y' →
            termCell ck1.en.t.scope y'.val = some (.Free xj) → φ_k₀ xj = some ⟨j, hj⟩) ∧
          (∀ fv, (∀ j, j < k → ∀ y', params.val[j]? = some y' →
            termCell ck1.en.t.scope y'.val ≠ some (.Free fv)) → φ_k₀ fv = none) ∧
          (∀ i, Avoids (engineWorld ck1.en) pt i) ∧
          ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup (varTele (splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1) φ_k₀ pt lt₀' ∧
          ExprProjTeleOK L₁.E L₁.B L₁.nodes pt lt₀' ∧
          (L₁.E[(splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1] ⊢ lt₀' : .sort lvx₀) ∧
          (L₁.E[(splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1] ⊢ lt₀' ≡ Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk typ)) ∧
      ∀ (s : Fin inds.val.length),
        ∃ (Δ_idx : Metalean.Ctx L₁.ζ L₁.ps.length i0.params.val (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
          (ty' : Expr L₁.ζ L₁.ps.length 0),
          TeleWF L₁.E (fun _ => True) Δ_params₀ Δ_idx ∧
          ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels L₁.ps L₁.hnodup .nil (fun _ => none)
            (inds.val[s.val]'s.isLt).d.ty ty' ∧
          ExprProjTeleOK L₁.E L₁.B L₁.nodes (inds.val[s.val]'s.isLt).d.ty ty' ∧
          (L₁.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) := by
  choose selected clean using hClean
  choose sortLevel cert using fun s => (clean s).2.1
  obtain ⟨gadgets, Γ, lv, wf, den, -, paramsRead, families⟩ :=
    formers_of_selected_walks L₁ hi0 hinv1 S hSubW hKn (fun _ => hStr) hkm huns (WorldAgreesC.mask hL₁ hRes)
      hRes hLnd hLps hLu hLsrc hLsrcNat hRowW hgI1 selected sortLevel
      (fun s => ⟨(clean s).1, cert s, (clean s).2.2⟩) hNoFree hNames
  refine ⟨gadgets, Γ, lv, wf, den, paramsRead, fun s => ?_⟩
  obtain ⟨Δ, ty, idx, expr, proj, eq, -⟩ := families s
  exact ⟨Δ, ty, idx, expr, proj, eq⟩

theorem ctxProj_map {ζ₁ ζ₂ : Sigs} {ℓ a k : Nat} (pre : ζ₁ ⟶ ζ₂)
    (Δ : Ctx ζ₁ ℓ a (a + k)) (f : Fin k) :
    (Δ.map pre).proj f = (Δ.proj f).map pre := by
  induction f using Fin.lastInduction with
  | last =>
    cases Δ with
    | snoc _ _ => simp [Ctx.proj_last]
  | cast f ih =>
    cases Δ with
    | snoc Δ _ =>
      simp only [Ctx.map, Tele.map_snoc, Ctx.proj_castSucc]
      exact ih Δ

theorem snoc_allIndexType_here_inl {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig}
    (I : Inductive ζ₀ ι) {n : Nat} (s : Fin ι.nsorts)
    (ps : Fin ι.nparams → Expr ζ₀ ι.nlevels n)
    (is : Fin (ι.nindices s) → Expr ζ₀ ι.nlevels n) (i : Fin (ι.nindices s)) :
    (E₀.snoc (.«inductive» I)).allIndexType .here Level.param (.inl s)
      (fun p => (ps p).map (.step .refl)) (fun j => (is j).map (.step .refl)) i =
    (I.indexType Level.param s ps is i).map (.step .refl) := by
  simp only [Env.allIndexType, Env.get, Entry.block, Entry.map, Inductive.map, Inductive.indexType]
  rw [Expr.instL_param, Expr.instL_param, ctxProj_map, Expr.map_subst]
  congr 1
  funext v
  cases v using Fin.addCases with
  | left p => simp [Fin.append_left]
  | right prev => simp [Fin.append_right]

/-- A recursive field's indices that are lifted predecessor terms typed at the target's index types in
`E₀` are typed in the family-axiom environment at the lifted index types. -/
theorem recIdxFam_of_idx {ζ₀ : Sigs} {ι : IndSig} (E₀ : Env ζ₀) (I : Inductive ζ₀ ι) (h0 : ι.nnested = 0)
    {m : Nat} {t : ι.SortIdx} (hm : ι.nparams ≤ m) (Γ : Ctx ζ₀ ι.nlevels 0 m)
    (inds : Fin (ι.allNindices t) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels m)
    (idx₀ : Fin (ι.nindices (ι.primarySort h0 t)) → Expr ζ₀ ι.nlevels m)
    (hEq : ∀ i, inds i = (idx₀ (i.cast (ι.allNindices_eq_nindices h0 t))).map (.step .refl))
    (hWF : I.IdxWF E₀ Γ (ι.primarySort h0 t) Level.param (fun p => .var ⟨p.val, by omega⟩) idx₀)
    (i : Fin (ι.allNindices t)) :
    ∃ (idxFam tyFam : Expr (famAxSigs ζ₀ ι.nlevels ι.nsorts) ι.nlevels m),
      (substFamAx E₀ I idxFam = inds i ∨
        DefeqNoRec E₀ I (Γ.map (Sigs.Prefix.step (sig := .inductive ι) .refl)) (substFamAx E₀ I idxFam) (inds i)
          (substFamAx E₀ I tyFam)) ∧
      (substFamAx E₀ I tyFam = (E₀.snoc (.inductive I)).allIndexType .here Level.param t
          (fun p => .var ⟨p.val, by omega⟩) inds i ∨
        TypeEqNoRec E₀ I (Γ.map (Sigs.Prefix.step (sig := .inductive ι) .refl)) (substFamAx E₀ I tyFam)
          ((E₀.snoc (.inductive I)).allIndexType .here Level.param t (fun p => .var ⟨p.val, by omega⟩) inds i)) ∧
      Defeq (famAxEnv E₀ I.params I.indices I.level) (Γ.map (famAxPrefix ζ₀ ι.nlevels ι.nsorts))
        idxFam idxFam tyFam := by
  cases t with
  | inr a => exact Fin.elim0 (a.cast h0)
  | inl s' =>
    have hEq' : ∀ j, inds j = (idx₀ j).map (.step .refl) := fun j => hEq j
    refine ⟨(idx₀ i).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts),
      (I.indexType Level.param s' (fun p => .var ⟨p.val, by omega⟩) idx₀ i).map (famAxPrefix ζ₀ ι.nlevels ι.nsorts),
      .inl ?_, .inl ?_, ?_⟩
    · rw [substFamAx_of_prefix]; exact (hEq' i).symm
    · rw [substFamAx_of_prefix]
      have hinds : inds = fun j => (idx₀ j).map (.step .refl) := funext hEq'
      rw [hinds]
      exact (snoc_allIndexType_here_inl E₀ I s' (fun p => .var ⟨p.val, by omega⟩) idx₀ i).symm
    · have h := Defeq.map (famAxEnvPrefix E₀ I.params I.indices I.level ι.nsorts (Nat.le_refl _)) (hWF i)
      rw [famAxEnvPrefix_sigs] at h
      exact h

/-- **Non-nested inductive block admission + `SetSupported` bundle:**
given the Stage-0/Stage-1 obligations produced by `formerCert_to_teleWF`,
`ctorTele_to_fields`, `posWalk_to_recField`, and `famAxTarget_whnfCert_to_typeEqNoRec`,
admits `I : Inductive ζ₀ ι` (`ι.nnested = 0`) into `E₀` with `InductiveBlockWF`, `EnvWF`, and
`Entry.SetSupported` (via `inductiveBlockWF_ordinary`, `setSmall_of_ordinary`, and
`setSupported_of_ordinary`). -/
theorem ordinary_block_admit_and_setSupported {ζ₀ : Sigs} {ι : IndSig}
    (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) (I : Inductive ζ₀ ι) (h0 : ι.nnested = 0)
    (hp : TeleWF E₀ (fun _ => True) .nil I.params)
    (hi : ∀ s : Fin ι.nsorts, TeleWF E₀ (fun _ => True) I.params (I.indices s))
    (hord : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      FieldWF E₀ (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega))
        ((I.ctors s c).ordinary f))
    (hordLvl : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nfields),
      I.LevelOK ((I.ctors s c).ordinary f).level)
    (hrecTele : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      TeleWF E₀ I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele)
        ((I.ctors s c).recursive f).tele)
    (hrecIdx : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      ∃ idx₀ : Fin (ι.nindices (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f))) →
          Expr ζ₀ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f),
        (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f)),
          ((I.ctors s c).recursive f).indices i =
            (idx₀ (i.cast (ι.allNindices_eq_nindices h0 _))).map (.step .refl)) ∧
        I.IdxWF E₀ ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele)
          (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f)) Level.param
          (fun p => .var ⟨p.val, by omega⟩) idx₀)
    (htgt : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      I.IdxWF E₀ (I.params ++ (I.ctors s c).ordinaryTele) s Level.param
        (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices) :
    InductiveBlockWF E₀ I ∧
    EnvWF (E₀.snoc (.inductive I)) ∧
    Entry.SetSupported E₀ (.inductive I) := by
  have hrecTeleT : ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields),
      TeleWF E₀ (fun _ => True) (I.params ++ (I.ctors s c).ordinaryTele)
        ((I.ctors s c).recursive f).tele :=
    fun s c f => (hrecTele s c f).mono (fun _ => trivial)
  have hBlock : InductiveBlockWF E₀ I :=
    inductiveBlockWF_ordinary E₀ I h0 hp hi hord hrecTeleT (fun s c f i => by
      obtain ⟨idx₀, hEq, hWF⟩ := hrecIdx s c f
      exact recIdxFam_of_idx E₀ I h0 (by omega) _ _ idx₀ hEq hWF i) htgt
  have hSmall : I.SetSmall E₀ :=
    setSmall_of_ordinary h0 hordLvl hrecTele hrecIdx
  exact ⟨hBlock, envWF_snoc_inductive_of_famAx hE₀ I hBlock, setSupported_of_ordinary hSmall⟩

/-- Direct `Nat` fast-path admission + `SetSupported` witness (bypassing Stage-1 `reservedBuiltins`). -/
theorem nat_block_admit_and_setSupported {ζ₀ : Sigs} (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) :
    InductiveBlockWF E₀ (Metalean.Nat.block (ζ := ζ₀)) ∧
    EnvWF (E₀.snoc (.inductive (Metalean.Nat.block (ζ := ζ₀)))) ∧
    Entry.SetSupported E₀ (.inductive (Metalean.Nat.block (ζ := ζ₀))) :=
  ⟨nat_inductiveBlockWF E₀,
   envWF_snoc_inductive_of_famAx hE₀ _ (nat_inductiveBlockWF E₀),
   setSupported_of_ordinary (nat_setSmall E₀)⟩

/-- Direct `Bool` fast-path admission + `SetSupported` witness (bypassing Stage-1 `reservedBuiltins`). -/
theorem bool_block_admit_and_setSupported {ζ₀ : Sigs} (E₀ : Env ζ₀) (hE₀ : EnvWF E₀) :
    InductiveBlockWF E₀ (Metalean.Bool.block (ζ := ζ₀)) ∧
    EnvWF (E₀.snoc (.inductive (Metalean.Bool.block (ζ := ζ₀)))) ∧
    Entry.SetSupported E₀ (.inductive (Metalean.Bool.block (ζ := ζ₀))) :=
  ⟨bool_inductiveBlockWF E₀,
   envWF_snoc_inductive_of_famAx hE₀ _ (bool_inductiveBlockWF E₀),
   setSupported_of_ordinary (bool_setSmall E₀)⟩

/-! ### 3. Constructor-Telescope & Primary Recursor ι-Rule Bridges -/

/-- What a constructor binder's recorded shape says, read in the constructor's frame `Γk` before the binder: the
shape is the Π over the locals `q0` opened before the binder and the positivity walk's argument locals `qsP`, ending
in the family `raw'` the handle `efP` holds; past `q0` its body reads as a type convertible to the walk's telescope
over the family's reading, which is convertible to the binder's domain `entry`. -/
def ShapeTailFacts {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre)
    (nodes : scope_backend.Storage) (levels : Nat → Option level_ast.Univ) (ps : List U32)
    (hnodup : ps.Nodup) {k : Nat} (Γk : Metalean.Ctx ζ ps.length 0 k) (entry : Expr ζ ps.length k)
    (q0 qsP : List (U32 × RawTerm)) (sh sh' : List (Option (U32 × Usize))) (raw' : RawTerm) (efP : U32)
    (inds : Slice inductive.Ind) (lvls : Slice U32) (np : Nat) : Prop :=
  ∀ (i3 : U32) (n : Usize), sh' = sh ++ [some (i3, n)] →
    n.val = qsP.length ∧ RawTermDenotes (termCell nodes) i3 (bindRaw false (q0 ++ qsP) raw') ∧
    (∃ (i : Nat) (ind : inductive.Ind), inds.val[i]? = some ind ∧
      (RawTerm.spine raw').1 = .const ind.d.name lvls.val ∧
      (RawTerm.spine raw').2.length = np + ind.indices.val) ∧
    ∃ (hk0 : k = 0 + ((q0.map (·.1)).reverse).length) (c' : U32)
      (T : Expr ζ ps.length (0 + ((q0.map (·.1)).reverse).length))
      (Δ_rec : Metalean.Ctx ζ ps.length (0 + ((q0.map (·.1)).reverse).length)
        (0 + ((q0.map (·.1)).reverse).length + qsP.length))
      (φF : U32 → Option (Var (0 + ((q0.map (·.1)).reverse).length + qsP.length)))
      (efR : Expr ζ ps.length (0 + ((q0.map (·.1)).reverse).length + qsP.length)) (uf : Level ps.length),
      RawTermDenotes (termCell nodes) c' (closeStack (bindRaw false qsP raw') ((q0.map (·.1)).reverse) 0) ∧
      ExprDenotes E .all B (termCell nodes) levels ps hnodup (varTele (ctxRecast rfl hk0 Γk)) (fun _ => none) c' T ∧
      ExprProjTeleOK E B (termCell nodes) c' T ∧
      (E[ctxRecast rfl hk0 Γk] ⊢ T ≡ Δ_rec.pi efR typ) ∧
      (E[ctxRecast rfl hk0 Γk] ⊢ exprRecast rfl hk0 entry ≡ Δ_rec.pi efR typ) ∧
      TeleWF E (fun _ => True) (ctxRecast rfl hk0 Γk) Δ_rec ∧
      (∀ (j : Nat) (hj : j < qsP.length),
        φF (qsP[j]'hj).1 = some ⟨0 + ((q0.map (·.1)).reverse).length + j, by omega⟩) ∧
      (∀ fv, (∀ (j : Nat) (hj : j < qsP.length), (qsP[j]'hj).1 ≠ fv) →
        φF fv = liftFreeN qsP.length (extendFreeStack (k := 0) (fun _ => none) ((q0.map (·.1)).reverse)) fv) ∧
      RawTermDenotes (termCell nodes) efP raw' ∧
      ExprDenotes E .all B (termCell nodes) levels ps hnodup (varTele (ctxRecast rfl hk0 Γk ++ Δ_rec)) φF efP efR ∧
      ExprProjTeleOK E B (termCell nodes) efP efR ∧
      (E[ctxRecast rfl hk0 Γk ++ Δ_rec] ⊢ efR : .sort uf)

/-- One constructor binder at or past the parameters: the positivity walk its step records reads as a
recursive-field telescope over the binder's domain, and the shape the step records satisfies `ShapeTailFacts`. -/
private theorem ctorStep_recField {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre}
    {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ck3 : check.Checker} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {ul : Lvl} {np : Usize}
    {ps : List U32} {hnodup : ps.Nodup}
    (hDefSound : ∀ n d value hints occ, rows n = some d → d.kind = .Definition value hints →
      d.unsafe_ = false → d.«partial» = false → B.resolve n = some occ →
      RowReadsAsC (LogicalWorld.mk ζ E hE pre B (termCell ck3.en.t.scope)
        (arenaCell ck3.en.t.u.levels) ps hnodup false false) (declInfo d) occ)
    (hΔu : Δ.unsafe_ = false)
    {m k : Nat} {Δ_c : Metalean.Ctx ζ ps.length 0 m} (hk : k < m)
    (hWF : TeleWF E (fun _ => True) .nil Δ_c)
    {st st' : List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))} {d x : U32}
    (hStep : CtorStep rows W T Δ ck3 np params ul .Positive inds levels st d x st')
    (hDk : ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnodup
      (varTele (splitTele0 (p := k) (q := m - k) (Δ_c.castEnd (by omega))).1) (fun _ => none) d
      (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk))
    (hPk : ExprProjTeleOK E B (termCell ck3.en.t.scope) d (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk))
    (hLenK : st.1.length = k) (hPwK : st.1.Pairwise (fun a b => a.1.val < b.1.val))
    (hge : np.val ≤ k) :
    ∃ (qsP : List (U32 × RawTerm)) (efP : U32) (raw' : RawTerm)
      (Δ_rec : Metalean.Ctx ζ ps.length k (k + qsP.length))
      (φF : U32 → Option (Var (k + qsP.length)))
      (efR' : Expr ζ ps.length (k + qsP.length)) (ufR : Level ps.length),
      TeleWF E (fun _ => True) (splitTele0 (p := k) (q := m - k) (Δ_c.castEnd (by omega))).1 Δ_rec ∧
      RawTermDenotes (termCell ck3.en.t.scope) efP raw' ∧
      ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels)
        ps hnodup (varTele ((splitTele0 (p := k) (q := m - k) (Δ_c.castEnd (by omega))).1 ++ Δ_rec)) φF efP efR' ∧
      ExprProjTeleOK E B (termCell ck3.en.t.scope) efP efR' ∧
      (E[(splitTele0 (p := k) (q := m - k) (Δ_c.castEnd (by omega))).1 ++ Δ_rec] ⊢ efR' : .sort ufR) ∧
      (E[(splitTele0 (p := k) (q := m - k) (Δ_c.castEnd (by omega))).1] ⊢
        Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk ≡ Δ_rec.pi efR' typ) ∧
      ShapeTailFacts E B ck3.en.t.scope (arenaCell ck3.en.t.u.levels) ps hnodup
        (splitTele0 (p := k) (q := m - k) (Δ_c.castEnd (by omega))).1
        (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) st.1 qsP
        st.2.2.val st'.2.2.val raw' efP inds levels params.val.length := by
  obtain ⟨hΓk, u_k, _, hAty⟩ := teleWF_entry_ok hWF k hk
  obtain ⟨ckStep, qStep, ra, dOpen, _, _, _, _, hltCkStep, hra, hdRaw, hArg⟩ := hStep
  obtain ⟨_, _, _, _, _, hPosFn⟩ := hArg.2 (by omega)
  obtain ⟨cA, cB, nm, po, _, _, hGadA, _, _, _, _, _, ⟨addedA, hLocA⟩, hxNB, hxLB, ⟨addedB, hLocB⟩,
    -, ⟨hPosOutFn, -⟩, hShCase⟩ := hPosFn rfl
  obtain ⟨raw', qsP, _, hQsIdx, _, hSomeP, hWalkFn⟩ := hPosOutFn hΔu
  obtain ⟨efP, hPosWalk, hefEq⟩ := hWalkFn hGadA
  have hWalkCk3 := hPosWalk.mono hxNB hxLB
  have hmbRa : ra.maxBound ≤ k := exprDenotes_maxBound_le hDk hra
  have hmbOpen : (ra.substBlock (st.1.map (fun q => RawTerm.free q.1)) 0).maxBound = 0 :=
    rawTerm_substBlock_free_maxBound (fvs := st.1.map (·.1))
      (by simpa [List.length_map, hLenK] using hmbRa) |> fun h => by simpa [List.map_map, Function.comp_def] using h
  obtain ⟨hOpenD, hOpenP⟩ :=
    exprDenotes_substBlock_free hLenK hPwK hDk hPk hra hdRaw
  have hFreshP : ∀ (j : Nat) (hj : j < qsP.length),
      freeMapOfList st.1 hLenK (qsP[j]'hj).1 = none ∧
      ∀ (j' : Nat) (hj' : j' < j), (qsP[j']'(Nat.lt_trans hj' hj)).1 ≠ (qsP[j]'hj).1 := by
    intro j hj
    have hIdxJ : (qsP[j]'hj).1.val = cA.en.locals.val.length + j := hQsIdx j hj
    refine ⟨freeMapOfList_none_of_gt hLenK (fun p hp => by
      have hpLt := hltCkStep p hp
      have hLenLe : ckStep.en.locals.val.length ≤ cA.en.locals.val.length := by
        rw [hLocA, List.length_append]; omega
      omega), fun j' hj' heq => ?_⟩
    have hIdxJ' : (qsP[j']'(Nat.lt_trans hj' hj)).1.val = cA.en.locals.val.length + j' :=
      hQsIdx j' (Nat.lt_trans hj' hj)
    have := congrArg UScalar.val heq
    omega
  obtain ⟨_, _, _, _, Δ_rec, φF, efR', ufR, hWFr, _, _, _, hRfP, hDfP, hPfP, hTyR, hEqR, -⟩ :=
    posWalk_to_recField hE hDefSound
      (fun g hOK => gadgetsSound_of_rows hDefSound hOK (fun _ _ h => h) (fun _ _ h => h)) hWalkCk3 _
      (freeMapOfList st.1 hLenK)
      (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) u_k hmbOpen hΓk hOpenD hOpenP hAty hFreshP
  refine ⟨qsP, efP, raw', Δ_rec, φF, efR', ufR, hWFr, hRfP, hDfP, hPfP, hTyR, hEqR, ?_⟩
  -- the shape the step records, read in the constructor's frame
  · intro i3 n hsh
    rcases hShCase with ⟨-, hnone, -⟩ | ⟨fam, xsv, i3', pps, rfam, hpo, hsome, -, hVarPps, hfamR, hi3R⟩
    · rw [hnone] at hsh; simp at hsh
    · rw [hsome] at hsh
      simp only [List.append_cancel_left_eq, List.cons.injEq, Option.some.injEq, Prod.mk.injEq,
        and_true] at hsh
      obtain ⟨rfl, rfl⟩ := hsh
      obtain ⟨hfamRaw, -, -, hVarQ, i, ind, hind, hhead, hslen, -, -⟩ := hSomeP fam xsv hpo
      have hVarQ3 : List.Forall₂ (VarOK ck3.en.t.scope ck3.en.locals) xsv.val qsP := by
        simpa [alloc.vec.Vec.new] using hVarQ.imp fun _ _ hv => hv.grow hxNB ⟨addedB, hLocB⟩
      have hpq : pps = qsP := forall₂_varOK_functional hVarPps hVarQ3
      rw [hpq] at hi3R hVarPps
      have hfr : rfam = raw' := RawTermDenotes.functional hfamR (hfamRaw.mono hxNB.cells)
      rw [hfr] at hi3R
      have hef : efP = fam := hefEq fam xsv hpo
      subst hef
      refine ⟨by simp [alloc.vec.Vec.len, hVarPps.length_eq], hi3R, ⟨i, ind, hind, hhead, hslen⟩, ?_⟩
      have hk0 : k = 0 + ((st.1.map (·.1)).reverse).length := by simp [hLenK]
      obtain ⟨-, c', hc'⟩ := shape_tail_handle hi3R
      have hmapS := funext (freeMapOfList_stack hLenK hPwK hk0)
      have hOpenD' := exprDenotes_recast (L := LogicalWorld.mk ζ E hE pre B (termCell ck3.en.t.scope)
        (arenaCell ck3.en.t.u.levels) ps hnodup false false) hk0 hOpenD
      rw [hmapS] at hOpenD'
      have hAty' := typing_recast' hk0 hAty
      rw [exprRecast_sort] at hAty'
      have hFreshS : ∀ (j : Nat) (hj : j < qsP.length),
          extendFreeStack (k := 0) (fun _ => none) ((st.1.map (·.1)).reverse)
            (qsP[j]'hj).1 = none ∧
          ∀ (j' : Nat) (hj' : j' < j), (qsP[j']'(Nat.lt_trans hj' hj)).1 ≠ (qsP[j]'hj).1 := by
        intro j hj
        refine ⟨?_, (hFreshP j hj).2⟩
        rw [← freeMapOfList_stack hLenK hPwK hk0, (hFreshP j hj).1]; rfl
      obtain ⟨_, _, _, _, Δ_rec₂, φF₂, efR₂, uf₂, hWF₂, hMap₂, hOut₂, _, hRf₂, hDf₂, hPf₂, hTy₂, hEq₂, hLR₂⟩ :=
        posWalk_to_recField hE hDefSound
          (fun g hOK => gadgetsSound_of_rows hDefSound hOK (fun _ _ h => h) (fun _ _ h => h)) hWalkCk3 _
          (extendFreeStack (k := 0) (fun _ => none) ((st.1.map (·.1)).reverse))
          _ u_k hmbOpen (ctxWF_recast hk0 hΓk) hOpenD' (exprProjTeleOK_recast hk0 hOpenP) hAty' hFreshS
      have hpwAll : (st.1 ++ qsP).Pairwise (fun a b => a.1.val < b.1.val) := by
        refine List.pairwise_append.mpr ⟨hPwK, ?_, ?_⟩
        · rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          rw [hQsIdx a ha, hQsIdx b hb]; omega
        · intro p hp q hq
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
          have hpLt := hltCkStep p hp
          have hLenLe : ckStep.en.locals.val.length ≤ cA.en.locals.val.length := by
            rw [hLocA, List.length_append]; omega
          rw [hQsIdx j hj]; omega
      have hnd : ((qsP.map (·.1)).reverse ++ (st.1.map (·.1)).reverse).Nodup := by
        rw [← List.reverse_append, List.nodup_reverse, ← List.map_append]
        exact List.pairwise_map.mpr (hpwAll.imp fun h he => by rw [he] at h; exact Nat.lt_irrefl _ h)
      obtain ⟨T, hTD, hTP, hTEq⟩ := shape_tail_read
        (L := LogicalWorld.mk ζ E hE pre B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps
          hnodup false false) (ctxWF_recast hk0 hΓk) hnd hLR₂ hMap₂ hOut₂ hRf₂ hDf₂ hPf₂ ⟨_, hTy₂⟩ hc'
      exact ⟨hk0, c', T, Δ_rec₂, φF₂, efR₂, uf₂, hc', hTD, hTP, hTEq, hEq₂, hWF₂, hMap₂, hOut₂, hRf₂, hDf₂,
        hPf₂, hTy₂⟩

/-- **Phase-2 Constructor-Telescope & Positivity Bridge (`CtorCert` → `ctorTele_to_fields` +
`posWalk_to_recField`):** extracts `CtorTele` directly from `generate_inner_ok`'s `CtorCert`,
invokes `ctorTele_to_fields` to build the constructor's `Metalean` telescope `Δ_ctor` with
`TeleWF`, per-binder `CtorStep` + `ExprDenotes` correspondence, residual target `ef'`, and
`TypeEq`, and automatically lifts Rust's `positive` walk (`Positive.PosWalk`) via
`exprDenotes_substBlock_free` + `posWalk_to_recField` for every constructor field
`k ≥ i0.params.val`, yielding the concrete recursive-field telescope `Δ_rec`, `TeleWF`,
`E[Δ_pre] ⊢ entry ≡ Δ_rec.pi efR' typ`, and `ExprDenotes` on the residual handle `efP`. -/
theorem ctorCert_to_ctorTele_and_pos {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre}
    {rows : U32 → Option env.Decl} {W : World} {T : LocalTable} {Δ : Ctx}
    {ck0 ck3 : check.Checker} {c : inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels : Slice U32} {ul : Lvl}
    {sh : alloc.vec.Vec (Option (U32 × Usize))}
    {ps : List U32} {hnodup : ps.Nodup}
    {cTy' : Expr ζ ps.length 0} {u : Level ps.length}
    (hDefSound : ∀ n d value hints occ, rows n = some d → d.kind = .Definition value hints →
      d.unsafe_ = false → d.«partial» = false → B.resolve n = some occ →
      RowReadsAsC (LogicalWorld.mk ζ E hE pre B (termCell ck3.en.t.scope)
        (arenaCell ck3.en.t.u.levels) ps hnodup false false) (declInfo d) occ)
    (hcert : CtorCert rows W T Δ ck0 ck3 c inds params levels ul .Positive sh) (hΔu : Δ.unsafe_ = false)
    (hD : ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels)
      ps hnodup .nil (fun _ => none) c.d.ty cTy')
    (hP : ExprProjTeleOK E B (termCell ck3.en.t.scope) c.d.ty cTy')
    (hTy : E[.nil] ⊢ cTy' : .sort u) :
    ∃ (i0 : inductive.Ind) (xs : List U32) (qsF : List (U32 × RawTerm))
      (rfF : alloc.vec.Vec U32) (bodyF : U32)
      (doms : List U32) (_ : doms.length = xs.length)
      (states : List (List (U32 × RawTerm) × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize))))
      (_ : states.length = xs.length + 1)
      (Δ_ctor : Metalean.Ctx ζ ps.length 0 xs.length)
      (ef' : Expr ζ ps.length xs.length) (uf : Level ps.length),
      inds.val[0]? = some i0 ∧
      i0.params.val ≤ xs.length ∧
      xs.length - i0.params.val = c.fields.val ∧
      TeleWF E (fun _ => True) .nil Δ_ctor ∧
      (∀ (k : Nat) (hk : k < xs.length),
        let Δ_pre : Metalean.Ctx ζ ps.length 0 k :=
          (splitTele0 (p := k) (q := xs.length - k) (Δ_ctor.castEnd (by omega))).1
        CtorStep rows W T Δ ck3 i0.params params ul .Positive inds levels
          (states[k]'(by omega)) (doms[k]'(by omega)) (xs[k]'hk) (states[k + 1]'(by omega)) ∧
        ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels)
          ps hnodup (varTele Δ_pre) (fun _ => none) (doms[k]'(by omega))
          (Metalean.Ctx.entry Δ_ctor (Nat.zero_le k) hk) ∧
        ExprProjTeleOK E B (termCell ck3.en.t.scope) (doms[k]'(by omega))
          (Metalean.Ctx.entry Δ_ctor (Nat.zero_le k) hk) ∧
        (i0.params.val ≤ k →
          ∃ (qsP : List (U32 × RawTerm)) (efP : U32) (raw' : RawTerm)
            (Δ_rec : Metalean.Ctx ζ ps.length k (k + qsP.length))
            (φF : U32 → Option (Var (k + qsP.length)))
            (efR' : Expr ζ ps.length (k + qsP.length)) (ufR : Level ps.length),
            TeleWF E (fun _ => True) Δ_pre Δ_rec ∧
            RawTermDenotes (termCell ck3.en.t.scope) efP raw' ∧
            ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels)
              ps hnodup (varTele (Δ_pre ++ Δ_rec)) φF efP efR' ∧
            ExprProjTeleOK E B (termCell ck3.en.t.scope) efP efR' ∧
            (E[Δ_pre ++ Δ_rec] ⊢ efR' : .sort ufR) ∧
            (E[Δ_pre] ⊢ Metalean.Ctx.entry Δ_ctor (Nat.zero_le k) hk ≡ Δ_rec.pi efR' typ) ∧
              ShapeTailFacts E B ck3.en.t.scope (arenaCell ck3.en.t.u.levels) ps hnodup Δ_pre
                (Metalean.Ctx.entry Δ_ctor (Nat.zero_le k) hk) (states[k]'(by omega)).1 qsP
                (states[k]'(by omega)).2.2.val (states[k + 1]'(by omega)).2.2.val raw' efP inds levels params.val.length)) ∧
      ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels)
        ps hnodup (varTele Δ_ctor) (fun _ => none) bodyF ef' ∧
      ExprProjTeleOK E B (termCell ck3.en.t.scope) bodyF ef' ∧
      (E[Δ_ctor] ⊢ ef' : .sort uf) ∧
      (E[.nil] ⊢ cTy' ≡ Δ_ctor.pi ef' typ) := by
  obtain ⟨i0, xs, qsF, rfF, bodyF, _, hi0, _, hrunF, _, hct, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hle, hsub, _⟩ := hcert
  obtain ⟨doms, hdoms, states, hst, Δ_ctor, ef', uf, hst0, hstEnd, hWF, hBind, hDf, hPf, hTyf, hEq⟩ :=
    ctorTele_to_fields hct .nil (fun _ => none) cTy' u .nil hD hP hTy
  have hConv : E[.nil] ⊢ cTy' ≡ Δ_ctor.pi ef' typ := by
    rw [← hEq]
    exact TypeEq.ofDefEq hTy
  -- Show `(states[k]).1` has length `k` and is a prefix of `qsF` (hence strictly increasing).
  have hStLen : ∀ k (hk : k ≤ xs.length), (states[k]'(by omega)).1.length = k := by
    intro k hk
    induction k with
    | zero => rw [hst0]; rfl
    | succ k' ih =>
      obtain ⟨hStep, _, _⟩ := hBind k' (by omega)
      obtain ⟨_, _, _, _, hNext, _⟩ := hStep
      rw [hNext, List.length_append, List.length_singleton, ih (by omega)]
  have hStPref : ∀ k (hk : k ≤ xs.length), (states[k]'(by omega)).1 <+: qsF := by
    have hStepPref : ∀ j (hj : j ≤ xs.length) (k : Nat) (hk : k ≤ j),
        (states[k]'(by omega)).1 <+: (states[j]'(by omega)).1 := by
      intro j hj
      induction j with
      | zero => intro k hk; have hk0 : k = 0 := (by omega); subst hk0; exact List.prefix_refl _
      | succ j' ih =>
        intro k hk
        by_cases hkj : k = j' + 1
        · subst hkj; exact List.prefix_refl _
        · obtain ⟨hStep, _, _⟩ := hBind j' (by omega)
          obtain ⟨_, _, _, _, hNext, _⟩ := hStep
          exact (ih (by omega) k (by omega)).trans (by rw [hNext]; exact List.prefix_append _ _)
    intro k hk
    have h1 := hStepPref xs.length (le_refl _) k hk
    rwa [hstEnd] at h1
  have hStPw : ∀ k (hk : k ≤ xs.length), (states[k]'(by omega)).1.Pairwise (fun a b => a.1.val < b.1.val) := by
    intro k hk
    obtain ⟨tail, htail⟩ := hStPref k hk
    have hpwF := hrunF.2
    rw [← htail] at hpwF
    exact (List.pairwise_append.mp hpwF).1
  have hLiftNone : ∀ (m : Nat), liftFreeN (n := 0) m (fun _ => none) = (fun _ : U32 => (none : Option (Var (0 + m)))) :=
    fun m => funext fun fv => by simp [liftFreeN_apply]
  have hCastBind : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) {m : Nat} {Δ_c : Metalean.Ctx ζ ps.length 0 m}
      (h1 : n₁ < m) (h2 : n₂ < m) {d0 : U32},
      ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnodup
        (varTele (splitTele0 (p := n₁) (q := m - n₁) (Δ_c.castEnd (by omega))).1)
        (fun _ => none) d0 (Metalean.Ctx.entry Δ_c (Nat.zero_le n₁) h1) →
      ExprProjTeleOK E B (termCell ck3.en.t.scope) d0 (Metalean.Ctx.entry Δ_c (Nat.zero_le n₁) h1) →
      ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnodup
        (varTele (splitTele0 (p := n₂) (q := m - n₂) (Δ_c.castEnd (by omega))).1)
        (fun _ => none) d0 (Metalean.Ctx.entry Δ_c (Nat.zero_le n₂) h2) ∧
      ExprProjTeleOK E B (termCell ck3.en.t.scope) d0 (Metalean.Ctx.entry Δ_c (Nat.zero_le n₂) h2) := by
    intro n₁ n₂ hn m Δ_c h1 h2 d0 hd hp; subst hn; exact ⟨hd, hp⟩
  have hMain :
      ∃ (Δ_c : Metalean.Ctx ζ ps.length 0 (0 + xs.length))
        (ef0 : Expr ζ ps.length (0 + xs.length)) (uf0 : Level ps.length),
        TeleWF E (fun _ => True) .nil Δ_c ∧
        (∀ (k : Nat) (hk : k < 0 + xs.length),
          let Δ_pre : Metalean.Ctx ζ ps.length 0 k :=
            (splitTele0 (p := k) (q := 0 + xs.length - k) (Δ_c.castEnd (by omega))).1
          CtorStep rows W T Δ ck3 i0.params params ul .Positive inds levels
            (states[k]'(by omega)) (doms[k]'(by omega)) (xs[k]'(by omega)) (states[k + 1]'(by omega)) ∧
          ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnodup (varTele Δ_pre)
            (fun _ => none) (doms[k]'(by omega))
            (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) ∧
          ExprProjTeleOK E B (termCell ck3.en.t.scope) (doms[k]'(by omega))
            (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) ∧
          (i0.params.val ≤ k →
            ∃ (qsP : List (U32 × RawTerm)) (efP : U32) (raw' : RawTerm)
              (Δ_rec : Metalean.Ctx ζ ps.length k (k + qsP.length))
              (φF : U32 → Option (Var (k + qsP.length)))
              (efR' : Expr ζ ps.length (k + qsP.length)) (ufR : Level ps.length),
              TeleWF E (fun _ => True) Δ_pre Δ_rec ∧
              RawTermDenotes (termCell ck3.en.t.scope) efP raw' ∧
              ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels)
                ps hnodup (varTele (Δ_pre ++ Δ_rec)) φF efP efR' ∧
              ExprProjTeleOK E B (termCell ck3.en.t.scope) efP efR' ∧
              (E[Δ_pre ++ Δ_rec] ⊢ efR' : .sort ufR) ∧
              (E[Δ_pre] ⊢ Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk ≡ Δ_rec.pi efR' typ) ∧
              ShapeTailFacts E B ck3.en.t.scope (arenaCell ck3.en.t.u.levels) ps hnodup Δ_pre
                (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) (states[k]'(by omega)).1 qsP
                (states[k]'(by omega)).2.2.val (states[k + 1]'(by omega)).2.2.val raw' efP inds levels params.val.length)) ∧
        ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnodup (varTele Δ_c)
          (fun _ => none) bodyF ef0 ∧
        ExprProjTeleOK E B (termCell ck3.en.t.scope) bodyF ef0 ∧
        (E[Δ_c] ⊢ ef0 : .sort uf0) ∧
        (E[.nil] ⊢ cTy' ≡ Δ_c.pi ef0 typ) := by
    refine ⟨Δ_ctor, ef', uf, hWF, fun k hk => ?_, ?_, hPf, ?_, hConv⟩
    · have hk' : k < xs.length := by omega
      obtain ⟨hStep, hDk, hPk⟩ := hBind k hk'
      have hNilApp : (.nil : Metalean.Ctx ζ ps.length 0 0) ++ Δ_ctor = Δ_ctor := Tele.nil_append _
      rw [hNilApp, hLiftNone k] at hDk
      rw [hNilApp] at hPk
      have hSubEq : xs.length - k = 0 + xs.length - (0 + k) := by omega
      have hPreSub : (splitTele0 (p := 0 + k) (q := xs.length - k) (Δ_ctor.castEnd (by omega))).1 =
          (splitTele0 (p := 0 + k) (q := 0 + xs.length - (0 + k)) (Δ_ctor.castEnd (by omega))).1 := by
        unfold splitTele0
        rw [splitTele0Aux_fst_castEnd_eq, splitTele0Aux_fst_castEnd_eq]
        exact splitTele0Aux_fst_q_eq hSubEq _ _ Δ_ctor
      rw [hPreSub] at hDk
      obtain ⟨hDk', hPk'⟩ := hCastBind (Nat.zero_add k) (by omega) hk hDk hPk
      refine ⟨hStep, hDk', hPk', fun hge => ?_⟩
      exact ctorStep_recField hE hDefSound hΔu hk hWF hStep hDk' hPk' (hStLen k (by omega)) (hStPw k (by omega)) hge
    · have hNilApp : (.nil : Metalean.Ctx ζ ps.length 0 0) ++ Δ_ctor = Δ_ctor := Tele.nil_append _
      rw [hNilApp, hLiftNone xs.length] at hDf
      exact hDf
    · have hNilApp : (.nil : Metalean.Ctx ζ ps.length 0 0) ++ Δ_ctor = Δ_ctor := Tele.nil_append _
      rwa [hNilApp] at hTyf
  have hCast : ∀ {m : Nat} (hm : m = xs.length),
      (∃ (Δ_c : Metalean.Ctx ζ ps.length 0 m) (ef0 : Expr ζ ps.length m) (uf0 : Level ps.length),
        TeleWF E (fun _ => True) .nil Δ_c ∧
        (∀ (k : Nat) (hk : k < m),
          let Δ_pre : Metalean.Ctx ζ ps.length 0 k :=
            (splitTele0 (p := k) (q := m - k) (Δ_c.castEnd (by omega))).1
          CtorStep rows W T Δ ck3 i0.params params ul .Positive inds levels
            (states[k]'(by omega)) (doms[k]'(by omega)) (xs[k]'(by omega)) (states[k + 1]'(by omega)) ∧
          ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnodup (varTele Δ_pre)
            (fun _ => none) (doms[k]'(by omega)) (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) ∧
          ExprProjTeleOK E B (termCell ck3.en.t.scope) (doms[k]'(by omega))
            (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) ∧
          (i0.params.val ≤ k →
            ∃ (qsP : List (U32 × RawTerm)) (efP : U32) (raw' : RawTerm)
              (Δ_rec : Metalean.Ctx ζ ps.length k (k + qsP.length))
              (φF : U32 → Option (Var (k + qsP.length)))
              (efR' : Expr ζ ps.length (k + qsP.length)) (ufR : Level ps.length),
              TeleWF E (fun _ => True) Δ_pre Δ_rec ∧
              RawTermDenotes (termCell ck3.en.t.scope) efP raw' ∧
              ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels)
                ps hnodup (varTele (Δ_pre ++ Δ_rec)) φF efP efR' ∧
              ExprProjTeleOK E B (termCell ck3.en.t.scope) efP efR' ∧
              (E[Δ_pre ++ Δ_rec] ⊢ efR' : .sort ufR) ∧
              (E[Δ_pre] ⊢ Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk ≡ Δ_rec.pi efR' typ) ∧
              ShapeTailFacts E B ck3.en.t.scope (arenaCell ck3.en.t.u.levels) ps hnodup Δ_pre
                (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) (states[k]'(by omega)).1 qsP
                (states[k]'(by omega)).2.2.val (states[k + 1]'(by omega)).2.2.val raw' efP inds levels params.val.length)) ∧
        ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnodup (varTele Δ_c)
          (fun _ => none) bodyF ef0 ∧
        ExprProjTeleOK E B (termCell ck3.en.t.scope) bodyF ef0 ∧
        (E[Δ_c] ⊢ ef0 : .sort uf0) ∧
        (E[.nil] ⊢ cTy' ≡ Δ_c.pi ef0 typ)) →
      ∃ (Δ_c : Metalean.Ctx ζ ps.length 0 xs.length) (ef0 : Expr ζ ps.length xs.length) (uf0 : Level ps.length),
        TeleWF E (fun _ => True) .nil Δ_c ∧
        (∀ (k : Nat) (hk : k < xs.length),
          let Δ_pre : Metalean.Ctx ζ ps.length 0 k :=
            (splitTele0 (p := k) (q := xs.length - k) (Δ_c.castEnd (by omega))).1
          CtorStep rows W T Δ ck3 i0.params params ul .Positive inds levels
            (states[k]'(by omega)) (doms[k]'(by omega)) (xs[k]'hk) (states[k + 1]'(by omega)) ∧
          ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnodup (varTele Δ_pre)
            (fun _ => none) (doms[k]'(by omega)) (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) ∧
          ExprProjTeleOK E B (termCell ck3.en.t.scope) (doms[k]'(by omega))
            (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) ∧
          (i0.params.val ≤ k →
            ∃ (qsP : List (U32 × RawTerm)) (efP : U32) (raw' : RawTerm)
              (Δ_rec : Metalean.Ctx ζ ps.length k (k + qsP.length))
              (φF : U32 → Option (Var (k + qsP.length)))
              (efR' : Expr ζ ps.length (k + qsP.length)) (ufR : Level ps.length),
              TeleWF E (fun _ => True) Δ_pre Δ_rec ∧
              RawTermDenotes (termCell ck3.en.t.scope) efP raw' ∧
              ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels)
                ps hnodup (varTele (Δ_pre ++ Δ_rec)) φF efP efR' ∧
              ExprProjTeleOK E B (termCell ck3.en.t.scope) efP efR' ∧
              (E[Δ_pre ++ Δ_rec] ⊢ efR' : .sort ufR) ∧
              (E[Δ_pre] ⊢ Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk ≡ Δ_rec.pi efR' typ) ∧
              ShapeTailFacts E B ck3.en.t.scope (arenaCell ck3.en.t.u.levels) ps hnodup Δ_pre
                (Metalean.Ctx.entry Δ_c (Nat.zero_le k) hk) (states[k]'(by omega)).1 qsP
                (states[k]'(by omega)).2.2.val (states[k + 1]'(by omega)).2.2.val raw' efP inds levels params.val.length)) ∧
        ExprDenotes E .all B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) ps hnodup (varTele Δ_c)
          (fun _ => none) bodyF ef0 ∧
        ExprProjTeleOK E B (termCell ck3.en.t.scope) bodyF ef0 ∧
        (E[Δ_c] ⊢ ef0 : .sort uf0) ∧
        (E[.nil] ⊢ cTy' ≡ Δ_c.pi ef0 typ) := by
    intro m hm h; subst hm; exact h
  obtain ⟨Δ_c, ef0, uf0, hWF0, hBind0, hDf0, hPf0, hTyf0, hEq0⟩ := hCast (Nat.zero_add _) hMain
  exact ⟨i0, xs, qsF, rfF, bodyF, doms, hdoms, states, hst, Δ_c, ef0, uf0,
    hi0, hle, hsub, hWF0, hBind0, hDf0, hPf0, hTyf0, hEq0⟩

/-- **Primary recursor `RowReadsAsC` wired directly through `publicRule_iota_sound_primary`:**
composes `rowReadsAsC_new_recursor` with `publicRule_iota_sound_primary` so each generated
computation rule supplies `PrimaryRuleIotaOblig` plus `B.RecAllowed ls l`; the actual ι-reduction
equivalence to `publicRuleSaturatedRedex` is discharged automatically by
`publicRule_iota_sound_primary`. -/
theorem rowReadsAsC_new_recursor_primary_iota {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {hE₁ : EnvWF (E₀.snoc (.inductive I))}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {d : DeclInfo} {hnd : d.params.Nodup} {occ occInd : Occurrence}
    {s : Fin ι.nsorts} {dec : IndBlockDecor (E₀.snoc (.inductive I)) .here}
    {np ni nm nmin : Usize} {rules : alloc.vec.Vec env.Rule} {k : Bool} {ind : U32}
    {ty₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .Recursor np ni nm nmin rules k ind)
    (hpsLen : d.params.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (hco : B₁.coord occ = some (.recr .here (.inl s)))
    (hdecSome : B₁.indDecor .here = some dec)
    (hIndRes : B₁.resolve ind = some occInd)
    (hIndCo : B₁.coord occInd = some (.ind .here s))
    (hArity : np.val = ι.nparams ∧ ni.val = ι.allNindices (.inl s) ∧
      nm.val = ι.nsorts + ι.nnested ∧ nmin.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors)
    (hkProp : k = true →
      (∀ ν, ((E₀.snoc (.inductive I)).get .here).block.level.eval ν = 0) ∧
      ι.nsorts = 1 ∧ ι.nnested = 0 ∧
      ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
        ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0)
    (hAllow :
      let E₁ := E₀.snoc (.inductive I)
      let ls : Fin ι.nlevels → Level d.params.length := fun j =>
        if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
      let l : Level d.params.length :=
        if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩
      (E₁.get .here).block.RecAllowed ls l)
    (hRulesIota : ∀ r ∈ rules.val,
      PrimaryRuleIotaOblig B₁ nodes₁ srcLevels₁ d.params hnd s dec hpsLen r)
    (htyD : ExprDenotes (E₀.snoc (.inductive I)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty ty₀)
    (htyP : ExprProjTeleOK (E₀.snoc (.inductive I)) B₁ nodes₁ d.ty ty₀)
    (htyTy : (E₀.snoc (.inductive I))[.nil] ⊢ ty₀ : .sort u)
    (hRecSpecTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
      let E₁ := E₀.snoc (.inductive I)
      let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
      let lsI : Fin ι.nlevels → Level ℓ := fun j =>
        if hop : dec.onlyProp then ls[j.val]'(by have := j.isLt; simp [hop] at hpsLen; omega)
        else ls[j.val + 1]'(by have := j.isLt; simp [hop] at hpsLen; omega)
      let l : Level ℓ :=
        if hop : dec.onlyProp then .zero else ls[0]'(by simp [hop] at hpsLen; omega)
      let H := Leap.EndStatement.recrHeadSpecWithPerm E₁ .here (.inl s) lsI l dec
      (E₁[H.tele] ⊢ ok) ∧ (E₁[H.tele] ⊢ H.body : H.ret) ∧ (E₁[.nil] ⊢ H.type ≡ ty₀{lsFun} typ)) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.inductive ι))
      (E₀.snoc (.inductive I)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  refine rowReadsAsC_new_recursor (sSort := .inl s) (dec := dec)
    hKind hpsLen hco hdecSome hIndRes hIndCo hArity hkProp ?_ htyD htyP htyTy hRecSpecTy
  dsimp only
  intro r hr
  obtain ⟨c, occC, rhs₀, hnf, hresC, hcoC, hrhsD, hrhsP, hrhsTy, hΓ, hRedexTy,
    hps', hms', hmins, hfds, hrecFds, hσ, hres, hRhsEq⟩ := hRulesIota r hr
  have hIota := publicRule_iota_sound_primary hE₁
    (fun j =>
      if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
      else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩)
    (if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩)
    dec s c hΓ hAllow hRedexTy hps' hms' hmins hfds hrecFds hσ hres
  exact ⟨c, occC, rhs₀, hnf, hresC, hcoC, hrhsD, hrhsP, hrhsTy, hRhsEq.trans hIota.symm⟩

/-! ### 4. End-to-End Non-Nested `inductive.add_typed` Soundness -/

private theorem exprDenotes_mono_arenas {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    {levels₀ levels₁ : Nat → Option level_ast.Univ}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    (hlev : ∀ l u, levels₀ l = some u → levels₁ l = some u)
    {ps : List U32} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {e' : Expr ζ ps.length n}
    (hden : ExprDenotes E K B nodes₀ levels₀ ps hnodup Ξ φ e e') :
    ExprDenotes E K B nodes₁ levels₁ ps hnodup Ξ φ e e' := by
  induction hden with
  | bound hlt hc => exact .bound hlt (hnd _ _ hc)
  | free hc hfv => exact .free (hnd _ _ hc) hfv
  | sort hc hu => exact .sort (hnd _ _ hc) (univDenotes_mono hlev hu)
  | const hc hres hco hls hdt =>
    exact .const (hnd _ _ hc) hres hco (hls.imp fun _ _ h => univDenotes_mono hlev h) hdt
  | app hc _ _ ihf iha => exact .app (hnd _ _ hc) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hnd _ _ hc) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hnd _ _ hc) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hnd _ _ hc) iht ihv ihb
  | natLit hc hlit => exact .natLit (hnd _ _ hc) hlit
  | strLit hc hlit => exact .strLit (hnd _ _ hc) hlit
  | proj hc hres hco hdec huniq hlt hfi _ hsty hK hgp ihs =>
    exact .proj (hnd _ _ hc) hres hco hdec huniq hlt hfi ihs hsty hK hgp

private theorem exprProjTeleOK_mono_arenas {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    {ℓ n : Nat} {e : U32} {e' : Expr ζ ℓ n}
    (hpt : ExprProjTeleOK E B nodes₀ e e') :
    ExprProjTeleOK E B nodes₁ e e' := by
  induction hpt with
  | bound hc => exact .bound (hnd _ _ hc)
  | free hc => exact .free (hnd _ _ hc)
  | sort hc => exact .sort (hnd _ _ hc)
  | const hc => exact .const (hnd _ _ hc)
  | app hc _ _ ihf iha => exact .app (hnd _ _ hc) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hnd _ _ hc) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hnd _ _ hc) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hnd _ _ hc) iht ihv ihb
  | natLit hc => exact .natLit (hnd _ _ hc)
  | strLit hc => exact .strLit (hnd _ _ hc)
  | proj hc hres hco hdec huniq hlt hfi _ hpt ihs =>
    exact .proj (hnd _ _ hc) hres hco hdec huniq hlt hfi ihs hpt

section RecDeclCertsLemmas
variable {rows : U32 → Option env.Decl} {ds : List env.Decl} {ck5 ck7 ck8 : check.Checker}
  {selfRec : inductive.Recursors} {N N' : scope_backend.Storage}
  {Lv Lv' : verified_arena.Arena level_ast.Univ} {Δ : Ctx} {inds : List inductive.Ind} {ctors : List inductive.Ctor}
  {i0 : inductive.Ind} {levels : Slice U32} {elim : U32} {Pv Mv Miv : List (U32 × RawTerm)}
  {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
  {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))}

theorem RecDeclCerts.mono
    (h : RecDeclCerts rows ds ck5 ck7 ck8 selfRec N Lv Δ inds ctors i0 levels elim Pv Mv Miv Rs Is)
    (hN : TermArenasExtend N N') (hL : ArenaExtends Lv Lv') :
    RecDeclCerts rows ds ck5 ck7 ck8 selfRec N' Lv' Δ inds ctors i0 levels elim Pv Mv Miv Rs Is := by
  obtain ⟨T, infos, e0, params, opens, h1, h2, h3, h4, h5, h6, h7, h8, h8', h9, h10, h11, h12, hxN5, hxL5, hxN, hxL,
    hx7, hz, hc⟩ := h
  exact ⟨T, infos, e0, params, opens, h1, h2, h3, h4, h5, h6, h7, h8, h8', h9, h10, h11, h12, hxN5.trans hN,
    hxL5.trans hL, hxN.trans hN, hxL.trans hL, hx7.trans hL, hL _ _ hz, hc.imp fun _ _ h => hL _ _ h⟩

theorem RecDeclCerts.minLen
    (h : RecDeclCerts rows ds ck5 ck7 ck8 selfRec N Lv Δ inds ctors i0 levels elim Pv Mv Miv Rs Is) :
    selfRec.minors.val.length = ctors.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  exact h

theorem RecDeclCerts.ck5Out
    (h : RecDeclCerts rows ds ck5 ck7 ck8 selfRec N Lv Δ inds ctors i0 levels elim Pv Mv Miv Rs Is) :
    TermArenasExtend ck5.en.t.scope N ∧ ArenaExtends ck5.en.t.u.levels Lv := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hxN5, hxL5, -⟩ := h
  exact ⟨hxN5, hxL5⟩

end RecDeclCertsLemmas

private theorem staticWorld_decl_of_envOK {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) {n : U32} {d : DeclInfo}
    (hd : (staticWorld t ev ctx kn).decl n = some d) :
    ∃ dRaw, rows n = some dRaw ∧ d = declInfo dRaw := by
  have hg := env_get_opt_rows hE.table n
  unfold staticWorld at hd
  dsimp only at hd
  by_cases hex : ∃ d : env.Decl, env.Environment.get_opt ev n = Result.ok (some d)
  · rw [dite_eq_left hex] at hd
    have hc : rows n = some hex.choose := Result.ok_injective (hg.symm.trans hex.choose_spec)
    exact ⟨hex.choose, hc, (Option.some.inj hd).symm⟩
  · rw [dite_eq_right hex] at hd
    cases hd

private theorem staticWorld_decl_of_row {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) {n : U32} {dRaw : env.Decl}
    (hr : rows n = some dRaw) :
    (staticWorld t ev ctx kn).decl n = some (declInfo dRaw) := by
  unfold staticWorld
  dsimp only
  have hd : ∃ d : env.Decl, env.Environment.get_opt ev n = Result.ok (some d) :=
    ⟨dRaw, by rw [env_get_opt_rows hE.table n, hr]⟩
  rw [dite_eq_left hd]
  have hc : hd.choose = dRaw := by
    have hs : rows n = some hd.choose :=
      Result.ok_injective ((env_get_opt_rows hE.table n).symm.trans hd.choose_spec)
    exact Option.some.inj (hs.symm.trans hr)
  rw [hc]

private theorem indHeadSpec_type_eq_map_instL {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig}
    (I : Inductive ζ₀ ι) (s : Fin ι.nsorts) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) :
    (indHeadSpec (E₀.snoc (.inductive I)) .here s ls).type =
      (((I.params ++ I.indices s).pi (.sort I.level)).map (.step .refl)){ls} := by
  simp only [indHeadSpec, HeadSpec.type, Inductive.argTele, Env.get, Entry.map, Inductive.map]
  rw [Ctx.map_pi, Ctx.pi_instL, Ctx.map_append]
  rfl

/-- A phase-2 constructor walk whose parameter binders are the block's phase-1 parameter locals moves to the
phase-1 known constants when the parameter locals' types and the constructor type hold no gated literal. -/
theorem ctorWalk_lit_params {rowsF : U32 → Option env.Decl} {ck1 ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx}
    {gL : LitGate} {np : Usize} {params : alloc.vec.Vec U32} {pqs : List (U32 × RawTerm)} {ul : Lvl}
    {fs : inductive.Fields} {inds : Slice inductive.Ind} {lvls : Slice U32} {ty ef : U32} {xs : List U32}
    {sF : CtorWalkState} {added : List (U32 × Option U32)}
    (hK31 : KnownAgrees ck3.en.known ck1.en.known gL) (hLW3 : LitWorld (engineWorld ck3.en) gL (fun _ => False))
    (hOpen3 : ∀ lid l, G3.locals Δ3.context lid = some l →
      ∃ tyExpr, ck3.en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Replays (engineWorld ck3.en) G3.locals Δ3 (.eval CEnv.empty tyExpr l.ty))
    (hxN13 : TermArenasExtend ck1.en.t.scope ck3.en.t.scope)
    (hloc3 : ck3.en.locals.val = ck1.en.locals.val ++ added)
    (hps : OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs)
    (hpqLit : ∀ k (hk : k < pqs.length), ¬ RawHasLit gL (pqs[k]'hk).2 ∧
        (∀ i, RawFree (pqs[k]'hk).2 i → ∃ j, ∃ hj : j < k, (pqs[j]'(by omega)).1.val = i) ∧
        ∃ ty, ck1.en.locals.val[(pqs[k]'hk).1.val]? = some (ty, none))
    (hct : CtorTele (termCell ck3.en.t.scope)
      (CtorStep rowsF (engineWorld ck3.en) G3.locals Δ3 ck3 np (alloc.vec.Vec.deref params) ul fs inds lvls)
      ([], alloc.vec.Vec.new U32, alloc.vec.Vec.new (Option (U32 × Usize))) ty xs sF ef)
    (hOR : OpenedRun ck3.en.t.scope ck3.en.locals xs sF.1)
    (hrcClosed : ∃ r, RawTermDenotes (termCell ck3.en.t.scope) ty r ∧ ¬ RawHasLit gL r ∧ ∀ i, ¬ RawFree r i) :
    (∀ k (hkq : k < sF.1.length) (hkp : k < pqs.length), k < np.val → sF.1[k]'hkq = pqs[k]'hkp) ∧
    LitFrame (engineWorld ck3.en) gL (fun i => ∃ q ∈ sF.1, q.1.val = i) ck1.en.known G3.locals Δ3 ∧
    CtorTele (termCell ck3.en.t.scope)
      (CtorStep rowsF (engineWorld { ck3.en with known := ck1.en.known }) G3.locals Δ3 ck3 np
        (alloc.vec.Vec.deref params) ul fs inds lvls)
      ([], alloc.vec.Vec.new U32, alloc.vec.Vec.new (Option (U32 × Usize))) ty xs sF ef ∧
    ∀ lid l, G3.locals Δ3.context lid = some l → (∃ q ∈ sF.1, q.1.val = l.index) →
      ∃ tyE, ck3.en.locals.val[l.index]? = some (tyE, l.value) ∧
        Replays (engineWorld { ck3.en with known := ck1.en.known }) G3.locals Δ3 (.eval CEnv.empty tyE l.ty) := by
  have hqp : ∀ k (hkq : k < sF.1.length) (hkp : k < pqs.length), k < np.val → sF.1[k]'hkq = pqs[k]'hkp := by
    intro k hkq hkp hknp
    have hkx : k < xs.length := by rw [hOR.1.length_eq]; exact hkq
    have hph := CtorTele.param_handles hct k hkx (by simpa using hknp)
    have hpk : params.val[k]? = some (xs[k]'hkx) := by simpa [alloc.vec.Vec.deref] using hph
    obtain ⟨hkpar, hxk⟩ := List.getElem?_eq_some_iff.mp hpk
    obtain ⟨ty3, v3, hc3, hl3, hr3⟩ := hOR.1.get hkx hkq
    obtain ⟨ty1, v1, hc1, hl1, hr1⟩ := hps.1.get hkpar hkp
    simp only [List.get_eq_getElem] at hc3 hl3 hr3 hc1 hl1 hr1
    have hc1' := hxN13.cells _ _ hc1
    rw [hxk, hc3] at hc1'
    have h1 : (sF.1[k]'hkq).1 = (pqs[k]'hkp).1 := expr_ast.Node.Free.inj (Option.some.inj hc1')
    have hl1' : ck3.en.locals.val[(pqs[k]'hkp).1.val]? = some (ty1, v1) := by
      rw [hloc3, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl1).1]
      exact hl1
    rw [h1, hl1'] at hl3
    cases (Prod.mk.inj (Option.some.inj hl3)).1
    exact Prod.ext h1 (RawTermDenotes.functional hr3 (hr1.mono hxN13.cells))
  have hparamsLit : ∀ k (hk : k < sF.1.length), k < np.val → ¬ RawHasLit gL (sF.1[k]'hk).2 ∧
      (∀ i, RawFree (sF.1[k]'hk).2 i → ∃ j, ∃ hj : j < k, (sF.1[j]'(by omega)).1.val = i) ∧
      ∃ ty, ck3.en.locals.val[(sF.1[k]'hk).1.val]? = some (ty, none) := by
    intro k hk hknp
    have hkx : k < xs.length := by rw [hOR.1.length_eq]; exact hk
    have hph := CtorTele.param_handles hct k hkx (by simpa using hknp)
    have hpk : params.val[k]? = some (xs[k]'hkx) := by simpa [alloc.vec.Vec.deref] using hph
    have hkp : k < pqs.length := by rw [← hps.1.length_eq]; exact (List.getElem?_eq_some_iff.mp hpk).1
    rw [hqp k hk hkp hknp]
    obtain ⟨h1, h2, ty, h3⟩ := hpqLit k hkp
    refine ⟨h1, fun i hi => ?_, ty, ?_⟩
    · obtain ⟨j, hj, hji⟩ := h2 i hi
      refine ⟨j, hj, ?_⟩
      rw [hqp j (by omega) (by omega) (by omega)]
      exact hji
    · rw [hloc3, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h3).1]
      exact h3
  exact ⟨hqp, ctorWalk_lit (k' := ck1.en.known) hK31 hLW3 (fun _ => rfl) hOpen3 hct hOR hrcClosed hparamsLit⟩

/-- **Phase-2 ordinary fields:** the constructor certificates of phase 2, read in the phase-2 world with the
names outside the settled footprint masked, type every logical constructor's ordinary fields that
`CtorOrdMatch` binds to a physical constructor, at their bound levels. -/
theorem ordinaryFields_of_phase2
    {rows : U32 → Option env.Decl} {ck1 ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx} {ul : Lvl}
    {params levels : alloc.vec.Vec U32} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {ds : List env.Decl} {i0 : inductive.Ind}
    {pqs : List (U32 × RawTerm)} {g : GenContextC} {S : U32 → Bool} {L₀ : LogicalWorld}
    {hnd0 : i0.d.params.val.Nodup} {gL : LitGate}
    (hi0 : inds.val[0]? = some i0)
    (hE1 : EnvOK ck1.en.t ck1.en.env ck1.en.context rows)
    (hck3 : Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
        Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.env.names = ck1.en.env.names ∧
        (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added))
    (hX3 : WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }))
    (hxN13 : TermArenasExtend ck1.en.t.scope ck3.en.t.scope)
    (hxL13 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels)
    (hdsNames : ∀ d ∈ ds, d.name ∈ inds.val.map (·.d.name))
    (hΔ3p : Δ3.params = i0.d.params.val) (hΔ3u : Δ3.unsafe_ = false)
    (hps : OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs)
    (hcerts3 : List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
      CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
        (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
        (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val)
    (hFresh : ∀ m ∈ inds.val.map (·.d.name), S m = true)
    (hClosed : ∀ n d m, (engineWorld ck1.en).decl n = some d → S n = false →
      CRowEdge (engineWorld ck1.en) n m → S m = false)
    (hKn : KnownClean (engineWorld ck1.en) S) (hStr : StringKnownClean (engineWorld ck1.en) S)
    (hkm : GenKnownMatch (engineWorld ck1.en) g)
    (hLS : WorldAgreesC (engineWorld ck1.en) g (fun c => S c = false)
      (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels)
        i0.d.params.val hnd0 false false))
    (hRes : ∀ c occ, L₀.B.resolve c = some occ → S c = false)
    (hAuthBack : ∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
      (engineWorld ck1.en).authorized m)
    (Δ_params₀ : Metalean.Ctx L₀.ζ i0.d.params.val.length 0 i0.params.val)
    (hWFp₀ : TeleWF L₀.E (fun _ => True) .nil Δ_params₀)
    (hPTab : ∀ (k : Nat) (hk : k < i0.params.val) (y idx : U32), params.val[k]? = some y →
      termCell ck1.en.t.scope y.val = some (.Free idx) →
      ∃ (pt : U32) (φ_k₀ : U32 → Option (Var k)) (lt₀' : Expr L₀.ζ i0.d.params.val.length k)
        (lvx₀ : Level i0.d.params.val.length),
        ck1.en.locals.val[idx.val]? = some (pt, none) ∧
        (∀ j (hj : j < k) y' xj, params.val[j]? = some y' →
          termCell ck1.en.t.scope y'.val = some (.Free xj) → φ_k₀ xj = some ⟨j, hj⟩) ∧
        (∀ fv, (∀ j, j < k → ∀ y', params.val[j]? = some y' →
          termCell ck1.en.t.scope y'.val ≠ some (.Free fv)) → φ_k₀ fv = none) ∧
        (∀ i, Avoids (engineWorld ck1.en) pt i) ∧
        ExprDenotes L₀.E .all L₀.B (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels)
          i0.d.params.val hnd0
          (varTele (splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1) φ_k₀ pt lt₀' ∧
        ExprProjTeleOK L₀.E L₀.B (termCell ck1.en.t.scope) pt lt₀' ∧
        (L₀.E[(splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1] ⊢ lt₀' : .sort lvx₀) ∧
        (L₀.E[(splitTele0 (p := k) (q := i0.params.val - k) (Δ_params₀.castEnd (by omega))).1] ⊢
          lt₀' ≡ Metalean.Ctx.entry Δ_params₀ (Nat.zero_le k) hk typ))
    {ι : IndSig} (I : Inductive L₀.ζ ι) (hnl : ι.nlevels = i0.d.params.val.length) (hnp : ι.nparams = i0.params.val)
    (hΔpI : CtxEquiv L₀.E Δ_params₀ (ctxRecast hnl hnp I.params))
    (hul : LvlDenotes i0.d.params.val ul (levelRecast hnl I.level))
    (hCtorFoot : ∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
      S c = false ∨ c ∈ inds.val.map (·.d.name))
    (hCtorClosed : ∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc ∧
      rc.maxBound = 0 ∧ rc.freeBound = 0)
    (hLitRaw : ∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc →
      ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
      (inductive.literal_has_occ ck3.en.env (Array.to_slice term.NAT_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨true, false⟩ rc) ∧
        (inductive.literal_has_occ ck3.en.env (Array.to_slice term.STRING_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨false, true⟩ rc))
    (hTr : KnownAgrees ck3.en.known ck1.en.known gL ∧ KnownAgrees ck1.en.known ck3.en.known gL ∧
      LitWorld (engineWorld ck3.en) gL (fun _ => False) ∧
      (∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc → ¬ RawHasLit gL rc) ∧
      ∀ k (hk : k < pqs.length), ¬ RawHasLit gL (pqs[k]'hk).2 ∧
        (∀ i, RawFree (pqs[k]'hk).2 i → ∃ j, ∃ hj : j < k, (pqs[j]'(by omega)).1.val = i) ∧
        ∃ ty, ck1.en.locals.val[(pqs[k]'hk).1.val]? = some (ty, none))
    (h0 : ι.nnested = 0)
    (hCtorMatch : CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnl i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice)
    (hlvls : List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val))
    (hFormerDecl : ∀ (k : Nat) (hk : k < inds.val.length), ∃ dI : DeclInfo,
      (engineWorld ck3.en).decl (inds.val[k]'hk).d.name = some dI ∧ dI.params = i0.d.params.val ∧
        dI.ty = (inds.val[k]'hk).d.ty)
    (hHeadTy : ∀ s : Fin ι.nsorts, ∃ (hs : s.val < inds.val.length) (ty' : Expr L₀.ζ i0.d.params.val.length 0)
      (lv₀ : Level i0.d.params.val.length),
      ExprDenotes L₀.E .all L₀.B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) i0.d.params.val hnd0
        .nil (fun _ => none) (inds.val[s.val]'hs).d.ty ty' ∧
      ExprProjTeleOK L₀.E L₀.B (termCell ck3.en.t.scope) (inds.val[s.val]'hs).d.ty ty' ∧
      (L₀.E[.nil] ⊢ ty' ≡ Metalean.Ctx.pi (.sort lv₀) (ctxRecast hnl rfl (I.params ++ I.indices s)) typ) ∧
      LvlDenotes i0.d.params.val ul lv₀)
    (hPI : TeleWF L₀.E (fun _ => True) .nil I.params)
    (hXI : ∀ s : Fin ι.nsorts, TeleWF L₀.E (fun _ => True) I.params (I.indices s)) :
    ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      (∀ f : Fin (ι.ctors s c).nfields,
        FieldWF L₀.E (I.params ++ (I.ctors s c).ordinaryTeleAux f.val (by omega)) ((I.ctors s c).ordinary f) ∧
        I.LevelOK ((I.ctors s c).ordinary f).level) ∧
      (∀ f : Fin (ι.ctors s c).nrecFields,
        TeleWF L₀.E I.LevelOK (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive f).tele ∧
        ∃ idx₀ : Fin (ι.nindices (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f))) →
            Expr L₀.ζ ι.nlevels (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f),
          (∀ i : Fin (ι.allNindices ((ι.ctors s c).recursiveTarget f)),
            ((I.ctors s c).recursive f).indices i =
              (idx₀ (i.cast (ι.allNindices_eq_nindices h0 _))).map (.step .refl)) ∧
          I.IdxWF L₀.E ((I.params ++ (I.ctors s c).ordinaryTele) ++ ((I.ctors s c).recursive f).tele)
            (ι.primarySort h0 ((ι.ctors s c).recursiveTarget f)) Level.param
            (fun p => .var ⟨p.val, by omega⟩) idx₀) := by
  intro s c
  obtain ⟨hinv3, ho3, hnm3, ⟨added, hloc3⟩⟩ := hck3
  obtain ⟨hK31, hK13, hLW3, hrcLit, hpqLit⟩ := hTr
  let L_ck1 : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
    (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
  let L3 : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
    (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) i0.d.params.val hnd0 false false
  let rowsC := ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows
  have hE3 := ho3.env
  have hrows : ∀ n, n ∉ inds.val.map (·.d.name) → rowsC n = rows n := fun n hn =>
    foldl_update_eq_of_forall_ne (fun d : env.Decl => d.name) (fun d => d) ds rows n
      (fun d hd heq => hn (heq ▸ hdsNames d hd))
  have hRes1 : ∀ c occ, L_ck1.B.resolve c = some occ → S c = false := hRes
  obtain ⟨hSubW3, hKn3, hStr3, hkm3, hL3⟩ := ctorWorld_masked (e₁ := { ck3.en with known := ck1.en.known }) (L := L_ck1) hE1 hE3 hrows rfl hnm3 hxN13 hxL13
    hFresh hClosed hKn hStr hkm (WorldAgreesC.mask hLS hRes1) rfl rfl hAuthBack
  have hRes3 : ∀ c occ, L3.B.resolve c = some occ → S c = false := hRes
  have hnd3 : ∀ u : U32, (engineWorld { ck3.en with known := ck1.en.known }).node u =
      termCell ck3.en.t.scope u.val := fun _ => rfl
  have hGad3 : ∀ g', GadgetsOK ck3.en.t rowsC g' → GadgetsSound L3 g'.unary.val g'.binary.val := fun g' hOK =>
    gadgetsSound_of_gadgetsOK hL3 hOK (fun n d occ hr hres => by
      rw [maskWorld_decl_clean_eq _ (hRes3 n occ hres),
        engineWorld_decl_rows (en := { ck3.en with known := ck1.en.known }) hE3.table]
      exact congrArg (Option.map declInfo) hr) rfl (fun _ => rfl)
  have hOpen3 : ∀ lid l, G3.locals Δ3.context lid = some l →
      ∃ tyExpr, ck3.en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Replays (engineWorld ck3.en) G3.locals Δ3 (.eval CEnv.empty tyExpr l.ty) := fun lid l hl => by
    obtain ⟨tyE, hget, hev⟩ := hinv3.extra.openLocals lid l hl
    exact ⟨tyE, hget, Evidence.replays hev rfl⟩
  have hBelow3 : ∀ lid l, G3.locals Δ3.context lid = some l → l.value = none → l.ty.Below 0 :=
    fun lid l hl hv => (hinv3.ghost_local hl (fun ty val h => by
      obtain ⟨tyE, hget, -⟩ := hinv3.extra.openLocals lid l hl
      rw [hget] at h
      have h' := (Prod.mk.inj (Option.some.inj h)).2
      rw [← h']; exact hv)).1
  obtain ⟨j, hj, hjs, hM, -, hName, -, hMrec⟩ := hCtorMatch s c
  have hjmem : ctors.val[j]'hj ∈ ctors.val := List.getElem_mem hj
  obtain ⟨ck0, -, hcert⟩ := hcerts3.get hj hjs
  obtain ⟨i0', xs, qsF, rfF, bodyF, rbF, hi0', -, hOR, -, hct, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnpX,
    -, -⟩ := hcert
  have hi0eq : i0' = i0 := by
    have hsv : inds.slice.val = inds.val := rfl
    have h1 : inds.slice.val[0]? = some i0' := hi0'
    rw [hsv, hi0] at h1
    exact (Option.some.inj h1).symm
  rw [hi0eq] at hct hnpX
  have hM := hM _ _ _ hct hOR
  obtain ⟨rc, hrc, hrcB, hrcF⟩ := hCtorClosed _ hjmem
  have hrcN : ∀ c', ConstIn c' rc → S c' = false ∨ c' ∈ inds.slice.val.map (·.d.name) := fun c' hc' => by
    have hsv : inds.slice.val = inds.val := rfl
    rw [hsv]
    exact hCtorFoot _ hjmem c' (cTermNames_of_constIn hnd3 hrc hc')
  have hrcF' : ∀ i : U32, ¬ FreeIn i rc := fun i hi => by have := freeIn_lt hi; omega
  -- the parameter handles name the same locals in both checkers
  have hpar13 : ∀ k (hk : k < params.val.length), ∃ (hk' : k < pqs.length),
      termCell ck1.en.t.scope (params.val[k]'hk).val = some (.Free (pqs[k]'hk').1) ∧
      termCell ck3.en.t.scope (params.val[k]'hk).val = some (.Free (pqs[k]'hk').1) := fun k hk => by
    have hk' : k < pqs.length := by rw [← hps.1.length_eq]; exact hk
    obtain ⟨_, _, hc1, -, -⟩ := hps.1.get hk hk'
    exact ⟨hk', hc1, hxN13.cells _ _ hc1⟩
  have hrcClosed : ∃ r, RawTermDenotes (termCell ck3.en.t.scope) (ctors.val[j]'hj).d.ty r ∧
      ¬ RawHasLit gL r ∧ ∀ i, ¬ RawFree r i :=
    ⟨rc, hrc, hrcLit _ hjmem rc hrc, fun i hi => by
      obtain ⟨u, -, hu⟩ := RawFree.freeIn hi
      exact hrcF' u hu⟩
  obtain ⟨hqp, hLF, hctW, hOpenW⟩ := ctorWalk_lit_params hK31 hLW3 hOpen3 hxN13 hloc3 hps hpqLit hct hOR hrcClosed
  -- the obligation's field typings read at the predecessor's known constants
  have hMatchW := fun p ra rb k hpeel hnpp hsh hcnt qs t hqs hlen hnd f hkf Γ φ hΓ hspec d hd =>
    let hm := hM.2 rc hrc p ra rb k hpeel hnpp hsh hcnt qs t hqs hlen hnd f hkf Γ φ hΓ hspec d hd
    (⟨hm.1, fun τ u hI hWh => by
      have hdl : LitTerm (engineWorld ck3.en) gL (fun i => ∃ q ∈ qsF, q.1.val = i) d :=
        RawTermDenotes.litTerm (fun _ => rfl) hd
          (fun hl => (hrcLit _ hjmem rc hrc) (RawHasLit.of_piPeel hpeel
            (RawHasLit.substBlock (RawHasLit.not_free_map (·.1) qs) hl)))
          (fun i hi => by
            rcases RawFree.substBlock hi with h' | ⟨y, hy, hfy⟩
            · obtain ⟨u, -, hu⟩ := RawFree.freeIn (RawFree.of_piPeel hpeel h')
              exact absurd hu (hrcF' u)
            · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hy
              simp only [RawFree] at hfy
              have hqs' : qsF = qs ++ t := hqs
              exact ⟨p', by rw [hqs']; exact List.mem_append_left _ hp', hfy⟩)
      obtain ⟨hI', hWh'⟩ := replays_infer_sort_back hLF hK13 hdl hI hWh
      exact hm.2 τ u hI' hWh'⟩ : _ ∧ _)
  have hfinal := ctorOrdinary_wf S hSubW3 hKn3 hStr3 hkm3 hΔ3u L3 hL3 hRes3 hΔ3p.symm rfl hnd3 rfl hGad3
    hBelow3 hctW hOR hOpenW hrc hrcN hrcF' (Nat.le_of_eq hrcB) I s c hnl hnp hul Δ_params₀ hWFp₀ hΔpI
    (fun f hf qs q t x ρ φ _ hqs hpx hcx hhist hspec _ hβ hPart hFree hCleanT hDom lid l hl hidx => by
      have hpx' : params.val[f]? = some x := by simpa [alloc.vec.Vec.deref] using hpx
      obtain ⟨hflt, hxeq⟩ := List.getElem?_eq_some_iff.mp hpx'
      obtain ⟨hfq, hc1, hc3⟩ := hpar13 f hflt
      have hxeq' : params.val[f]'hflt = x := hxeq
      rw [hxeq'] at hc1 hc3
      have hq : q.1 = (pqs[f]'hfq).1 := by
        rw [hcx] at hc3
        exact expr_ast.Node.Free.inj (Option.some.inj hc3)
      have hc1' : termCell ck1.en.t.scope x.val = some (.Free q.1) := by rw [hq]; exact hc1
      obtain ⟨pt, φf, lt, lvx, hloc1, hMapF, hOutF, hav1, hden1, hpt1, hty1, heq1⟩ :=
        hPTab f hf x q.1 hpx' hc1'
      have hhist1 : ∀ j (hj : j < f), ∃ y, params.val[j]? = some y ∧
          termCell ck1.en.t.scope y.val = some (.Free (qs[j]'(by omega)).1) := fun j hj => by
        obtain ⟨y, hy0, hny⟩ := hhist j hj
        have hy : params.val[j]? = some y := by simpa [alloc.vec.Vec.deref] using hy0
        obtain ⟨hjl, hyeq⟩ := List.getElem?_eq_some_iff.mp hy
        obtain ⟨hjq, hp1, hp3⟩ := hpar13 j hjl
        have hyeq' : params.val[j]'hjl = y := hyeq
        rw [hyeq'] at hp1 hp3
        rw [hny] at hp3
        rw [← expr_ast.Node.Free.inj (Option.some.inj hp3)] at hp1
        exact ⟨y, hy, hp1⟩
      have hφeq : φ = φf := by
        funext fv
        cases hφv : φ fv with
        | some v =>
          have h1 := hFree.1 fv v hφv
          obtain ⟨p, hp, hpe⟩ := hDom fv.val (by simp [h1])
          obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
          have hfvj : (qs[j]'hj).1 = fv := by rw [hpj]; exact UScalar.eq_of_val_eq hpe
          have hjf : j < f := by omega
          have hsp := hspec j hj (.inl (by omega))
          rw [hfvj, hφv] at hsp
          have hjnp : j < i0.params.val := by omega
          simp only [ctorBinderVar, hjnp, ↓reduceIte, Option.map_some, Option.some.injEq] at hsp
          obtain ⟨y, hy, hny⟩ := hhist1 j hjf
          rw [hMapF j hjf y fv hy (by rw [← hfvj]; exact hny)]
          exact congrArg some (Fin.ext hsp)
        | none =>
          symm
          refine hOutF fv fun j hj y' hy' hc => ?_
          obtain ⟨y, hy, hny⟩ := hhist1 j hj
          rw [hy] at hy'
          cases hy'
          rw [hny] at hc
          have hfvj : (qs[j]'(by omega)).1 = fv := by
            have := Option.some.inj hc
            cases this
            rfl
          have hsp := hspec j (by omega) (.inl (by omega))
          rw [hfvj, hφv] at hsp
          simp at hsp
      subst hφeq
      have hfqF : f < qsF.length := by rw [← hOR.1.length_eq]; omega
      have hqmem : ∃ q' ∈ qsF, q'.1.val = l.index := ⟨qsF[f]'hfqF, List.getElem_mem _, by
        rw [hqp f hfqF hfq (by omega), hidx, hq]⟩
      obtain ⟨tyE, hget3, hEval⟩ := hOpenW lid l hl hqmem
      rw [hidx] at hget3
      have hget3' : ck3.en.locals.val[q.1.val]? = some (pt, none) := by
        rw [hloc3, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hloc1).1]
        exact hloc1
      rw [hget3'] at hget3
      have hpe : pt = tyE ∧ none = l.value := by simpa using hget3
      obtain ⟨rfl, hvn⟩ := hpe
      obtain ⟨hPreOK, -⟩ := teleWF_entry_ok hWFp₀ f hf
      obtain ⟨hCleanTy, T_slot, hRep, hEqT⟩ :=
        binderLocal_of_open_eval S hSubW3 hKn3 (fun _ => hStr3) hkm3 L3 hnd3 hPreOK hβ hPart hFree hCleanT hEval hL3 hRes3
          (fun i => (hav1 i).mono_world hX3) (exprDenotes_mono_arenas hxN13.cells hxL13 hden1)
          (exprProjTeleOK_mono_arenas hxN13.cells hpt1) hty1 heq1.symm
      exact ⟨hBelow3 lid l hl hvn.symm, hvn.symm, hCleanTy, T_slot, hRep, hEqT⟩)
    hMatchW (fun m hm => hFresh m hm) (hLitRaw _ hjmem rc hrc) hM.1
    (by rw [← hOR.1.length_eq]; exact hnpX)
  refine ⟨hfinal.1, fun fr => ?_⟩
  obtain ⟨f', Γ', ρ', φ', hk', hΓ', -, hPart', hFree', hClean', -, hspecF, hEqF, hseenF⟩ := hfinal.2
  obtain ⟨hcntR, hRM⟩ := hMrec
  have hshF : shapes.val[j]'hjs = (qsF, rfF, shapes.val[j]'hjs).2.2 := rfl
  obtain ⟨p, ra, rb, d, hnpp, hpl, hpeelp, ⟨y, hy⟩, hcntp, hdp, hfcp⟩ :=
    hseenF fr.val (by change fr.val < (shapes.val[j]'hjs).val.countP _; rw [hcntR]; exact fr.isLt)
  have hpl' : p ≤ qsF.length := Nat.le_of_lt hpl
  obtain ⟨rbody, nI, idx₀, hpeelR, hnI, hheadR, hlenR, hidxR, hteleR, hargsR⟩ :=
    hRM rc hrc p ra rb y fr hpeelp hnpp hy hcntp (qsF.take p) (by simp; omega) hk' φ'
      (ctorFreeSpec_take hspecF p)
  obtain ⟨hs, ty', lv₀', hty'D, hty'P, hty'Eq, hlvD⟩ := hHeadTy (ι.primarySort h0 ((ι.ctors s c).recursiveTarget fr))
  obtain ⟨dI, hdI, hdIp, hdIty⟩ := hFormerDecl _ hs
  have hnmT : (inds.val[(ι.primarySort h0 ((ι.ctors s c).recursiveTarget fr)).val]'hs).d.name = nI := by
    have h1 := hnI
    simp [List.getElem?_map, List.getElem?_eq_getElem hs] at h1
    exact h1
  rw [hnmT] at hdI
  have hlvls3 : List.Forall₂ (LvlEval (arenaCell ck3.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) :=
    hlvls.imp fun _ _ h => LvlEval.mono hxL13 h
  have hres := recField_read (W := engineWorld { ck3.en with known := ck1.en.known }) (T := G3.locals) (Δ := Δ3) S hSubW3 hKn3 hStr3 hkm3 hΔ3u L3 hL3
    hRes3 hΔ3p.symm rfl (fun _ => rfl) Γ' ρ' φ' hΓ' hPart' hFree' hClean' hdp
    (opened_domain_maxBound hrcB hpeelp (by simp; omega)) hfcp I hnl hk' (I.params ++ (I.ctors s c).ordinaryTele)
    hEqF ((I.ctors s c).recursive fr).tele (ι.primarySort h0 ((ι.ctors s c).recursiveTarget fr)) (by omega) idx₀
    hpeelR hteleR hheadR hlenR hargsR hdI (by rw [hdIp])
    (fun us lsC hus hargs => args_paramLevels hlvls3 us lsC hus hargs) ty' (by rw [hdIty]; exact hty'D)
    (by rw [hdIty]; exact hty'P) hty'Eq hPI (hXI _) hlvD hul
  exact ⟨hres.1, idx₀, hidxR, hres.2⟩


/-- With distinct names, folding the rows `ds` into a table finds each row under its name. -/
theorem foldl_update_getElem_of_nodup :
    ∀ (ds : List env.Decl) (r : U32 → Option env.Decl) (k : Nat) (hk : k < ds.length),
      (ds.map (·.name)).Nodup →
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r
        (ds[k]'hk).name = some (ds[k]'hk)
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | d :: ds, r, 0, _, hnd => by
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    simp only [List.getElem_cons_zero]
    have hfold : List.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
        Function.update r d.name (some d)) (Function.update r d.name (some d)) ds d.name =
        (Function.update r d.name (some d)) d.name :=
      foldl_update_eq_of_forall_ne (fun d : env.Decl => d.name) (fun d => d) ds _ d.name
        (fun x hx h => hnd.1 x hx h)
    rw [hfold]
    simp
  | d :: ds, r, k + 1, hk, hnd => by
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    exact foldl_update_getElem_of_nodup ds _ k (by simpa using hk) hnd.2

/-- The Π over a recast telescope keeps its sort body under a recast of the telescope's length. -/
theorem pi_sort_ctxRecast {ζ : Sigs} {ℓ ℓ' n₁ n₂ : Nat} (hℓ : ℓ = ℓ') (hn : n₁ = n₂)
    (X : Metalean.Ctx ζ ℓ 0 n₁) (l : Level ℓ') :
    Metalean.Ctx.pi (Expr.sort l : Expr ζ ℓ' n₂) (ctxRecast hℓ hn X) =
      Metalean.Ctx.pi (Expr.sort l : Expr ζ ℓ' n₁) (ctxRecast hℓ rfl X) := by
  subst hℓ hn; rfl

/-- **Phase-2 target indices:** the inference of each phase-2 constructor's type, read in the phase-2 world with
the names outside the settled footprint masked, makes every logical constructor's target indices well-formed for
the physical constructor `CtorsOrdMatch` binds it to. -/
theorem targetIndices_of_phase2
    {rows : U32 → Option env.Decl} {ck1 ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx} {ul : Lvl}
    {params levels : alloc.vec.Vec U32} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {ds : List env.Decl} {i0 : inductive.Ind}
    {g : GenContextC} {S : U32 → Bool} {L₀ : LogicalWorld}
    {hnd0 : i0.d.params.val.Nodup} {gL : LitGate} {pqs : List (U32 × RawTerm)}
    (hi0 : inds.val[0]? = some i0)
    (hE1 : EnvOK ck1.en.t ck1.en.env ck1.en.context rows)
    (hck3 : Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
        Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.env.names = ck1.en.env.names ∧
        (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added))
    (hxN13 : TermArenasExtend ck1.en.t.scope ck3.en.t.scope)
    (hxL13 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels)
    (hdsNames : ∀ d ∈ ds, d.name ∈ inds.val.map (·.d.name))
    (hΔ3p : Δ3.params = i0.d.params.val) (hΔ3u : Δ3.unsafe_ = false)
    (hcerts3 : List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
      CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
        (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
        (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val)
    (hFresh : ∀ m ∈ inds.val.map (·.d.name), S m = true)
    (hClosed : ∀ n d m, (engineWorld ck1.en).decl n = some d → S n = false →
      CRowEdge (engineWorld ck1.en) n m → S m = false)
    (hKn : KnownClean (engineWorld ck1.en) S) (hStr : StringKnownClean (engineWorld ck1.en) S)
    (hkm : GenKnownMatch (engineWorld ck1.en) g)
    (hLS : WorldAgreesC (engineWorld ck1.en) g (fun c => S c = false)
      (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels)
        i0.d.params.val hnd0 false false))
    (hRes : ∀ c occ, L₀.B.resolve c = some occ → S c = false)
    (hAuthBack : ∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
      (engineWorld ck1.en).authorized m)
    {ι : IndSig} (I : Inductive L₀.ζ ι) (hnl : ι.nlevels = i0.d.params.val.length) (hnp : ι.nparams = i0.params.val)
    (hCtorClosed : ∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc ∧
      rc.maxBound = 0 ∧ rc.freeBound = 0)
    (h0 : ι.nnested = 0)
    (hCtorMatch : CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnl i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice)
    (hlvls : List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val))
    (hFormerDecl : ∀ (k : Nat) (hk : k < inds.val.length), ∃ dI : DeclInfo,
      (engineWorld ck3.en).decl (inds.val[k]'hk).d.name = some dI ∧ dI.params = i0.d.params.val ∧
        dI.ty = (inds.val[k]'hk).d.ty)
    (hHeadTy : ∀ s : Fin ι.nsorts, ∃ (hs : s.val < inds.val.length) (ty' : Expr L₀.ζ i0.d.params.val.length 0)
      (lv₀ : Level i0.d.params.val.length),
      ExprDenotes L₀.E .all L₀.B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) i0.d.params.val hnd0
        .nil (fun _ => none) (inds.val[s.val]'hs).d.ty ty' ∧
      ExprProjTeleOK L₀.E L₀.B (termCell ck3.en.t.scope) (inds.val[s.val]'hs).d.ty ty' ∧
      (L₀.E[.nil] ⊢ ty' ≡ Metalean.Ctx.pi (.sort lv₀) (ctxRecast hnl rfl (I.params ++ I.indices s)) typ) ∧
      LvlDenotes i0.d.params.val ul lv₀)
    (hps : OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs)
    (hTr : KnownAgrees ck3.en.known ck1.en.known gL ∧ KnownAgrees ck1.en.known ck3.en.known gL ∧
      LitWorld (engineWorld ck3.en) gL (fun _ => False) ∧
      (∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc → ¬ RawHasLit gL rc) ∧
      ∀ k (hk : k < pqs.length), ¬ RawHasLit gL (pqs[k]'hk).2 ∧
        (∀ i, RawFree (pqs[k]'hk).2 i → ∃ j, ∃ hj : j < k, (pqs[j]'(by omega)).1.val = i) ∧
        ∃ ty, ck1.en.locals.val[(pqs[k]'hk).1.val]? = some (ty, none))
    (hPI : TeleWF L₀.E (fun _ => True) .nil I.params)
    (hXI : ∀ s : Fin ι.nsorts, TeleWF L₀.E (fun _ => True) I.params (I.indices s)) :
    ∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
      I.IdxWF L₀.E (I.params ++ (I.ctors s c).ordinaryTele) s Level.param
        (fun p => .var ⟨p.val, by omega⟩) (I.ctors s c).targetIndices := by
  intro s c
  obtain ⟨hinv3, ho3, hnm3, ⟨added, hloc3⟩⟩ := hck3
  obtain ⟨hK31, -, hLW3, hrcLit, hpqLit⟩ := hTr
  have hOpen3 : ∀ lid l, G3.locals Δ3.context lid = some l →
      ∃ tyExpr, ck3.en.locals.val[l.index]? = some (tyExpr, l.value) ∧
        Replays (engineWorld ck3.en) G3.locals Δ3 (.eval CEnv.empty tyExpr l.ty) := fun lid l hl => by
    obtain ⟨tyE, hget, hev⟩ := hinv3.extra.openLocals lid l hl
    exact ⟨tyE, hget, Evidence.replays hev rfl⟩
  let L_ck1 : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
    (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
  let L3 : LogicalWorld := LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
    (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) i0.d.params.val hnd0 false false
  let rowsC := ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows
  have hE3 := ho3.env
  have hrows : ∀ n, n ∉ inds.val.map (·.d.name) → rowsC n = rows n := fun n hn =>
    foldl_update_eq_of_forall_ne (fun d : env.Decl => d.name) (fun d => d) ds rows n
      (fun d hd heq => hn (heq ▸ hdsNames d hd))
  have hRes1 : ∀ c occ, L_ck1.B.resolve c = some occ → S c = false := hRes
  obtain ⟨hSubW3, hKn3, hStr3, hkm3, hL3⟩ := ctorWorld_masked (e₁ := { ck3.en with known := ck1.en.known }) (L := L_ck1) hE1 hE3 hrows rfl hnm3 hxN13 hxL13
    hFresh hClosed hKn hStr hkm (WorldAgreesC.mask hLS hRes1) rfl rfl hAuthBack
  have hRes3 : ∀ c occ, L3.B.resolve c = some occ → S c = false := hRes
  have hnd3 : ∀ u : U32, (engineWorld { ck3.en with known := ck1.en.known }).node u =
      termCell ck3.en.t.scope u.val := fun _ => rfl
  obtain ⟨j, hj, hjs, hMo, hMr, hName, hRU, -⟩ := hCtorMatch s c
  have hjmem : ctors.val[j]'hj ∈ ctors.val := List.getElem_mem hj
  obtain ⟨ck0, -, hcert⟩ := hcerts3.get hj hjs
  obtain ⟨i0', xs, qsF, rfF, bodyF, rbF, hi0', ⟨τ, -, hInfR, -⟩, hOR, -, hct, hbody, idx, indices, ind, rr, hrr,
    -, hindName, hspine, -, -, -, -, -, hnpX, -, -⟩ := hcert
  have hi0eq : i0' = i0 := by
    have hsv : inds.slice.val = inds.val := rfl
    have h1 : inds.slice.val[0]? = some i0' := hi0'
    rw [hsv, hi0] at h1
    exact (Option.some.inj h1).symm
  rw [hi0eq] at hct hnpX
  obtain ⟨rc, hrc, -, hrcB⟩ := hCtorClosed _ hjmem
  have hrcClosed : ∃ r, RawTermDenotes (termCell ck3.en.t.scope) (ctors.val[j]'hj).d.ty r ∧
      ¬ RawHasLit gL r ∧ ∀ i, ¬ RawFree r i :=
    ⟨rc, hrc, hrcLit _ hjmem rc hrc, fun i hi => by
      obtain ⟨u, -, hu⟩ := RawFree.freeIn hi
      have := freeIn_lt hu
      omega⟩
  obtain ⟨-, hLF, hctW, -⟩ := ctorWalk_lit_params hK31 hLW3 hOpen3 hxN13 hloc3 hps hpqLit hct hOR hrcClosed
  have hInfW := (Replays.lit_form hLF hInfR ⟨litEnvFor_empty _ _ _ _, by
    obtain ⟨r, hr, hl, hf⟩ := hrcClosed
    exact RawTermDenotes.litTerm (fun _ => rfl) hr hl (fun i hi => absurd hi (hf i))⟩).1
  obtain ⟨hs, ty', lv₀, hty'D, hty'P, hty'Eq, -⟩ := hHeadTy s
  have hnmS : (inds.val[s.val]'hs).d.name = ind.d.name := by
    have h1 : (inds.val.map (·.d.name))[s.val]? = some (ctors.val[j]'hj).induct := hName
    have h2 : (inds.val[s.val]'hs).d.name = (ctors.val[j]'hj).induct := by
      simpa [List.getElem?_map, List.getElem?_eq_getElem hs] using h1
    rw [h2]
    simpa using hindName.symm
  obtain ⟨dI, hdI, hdIp, hdIty⟩ := hFormerDecl s.val hs
  rw [hnmS] at hdI
  have hlvls3 : List.Forall₂ (LvlEval (arenaCell ck3.en.t.u.levels)) levels.val (paramLevels i0.d.params.val) :=
    hlvls.imp fun _ _ h => LvlEval.mono hxL13 h
  have hnd₀ : ∀ u : U32, (maskWorld (engineWorld { ck3.en with known := ck1.en.known }) S).node u = L3.nodes u.val :=
      fun u => by
    rw [hSubW3.node_eq]; rfl
  have hInf := hInfW.derives_current
  refine ctorTarget_idxWF (Δ := { Δ3 with locals := G3.locals Δ3.context }) (Δc := Δ3) S hSubW3 hKn3 hStr3 hkm3 hΔ3u L3 hL3 hRes3
    hΔ3p.symm rfl hnd3 rfl hctW ?_ hInf hrc I s c hnl hnp (hMr hnp) (hMo _ _ _ hct hOR).1 hRU ?_ hdI (by rw [hdIp]) ?_
    (fun us lsC hus hargs => args_paramLevels (lvls := (alloc.vec.Vec.deref levels).val)
      (by simpa [alloc.vec.Vec.deref] using hlvls3) us lsC hus hargs) ty' (by rw [hdIty]; exact hty'D)
    (by rw [hdIty]; exact hty'P) hty'Eq hPI (hXI s)
  · rw [← hOR.1.length_eq]; exact hnpX
  · intro rbody hrb
    rw [RawTermDenotes.functional hrb hbody]
    have hsp : (RawTerm.spine (rbF.substBlock (qsF.map fun q => RawTerm.free q.1) 0)).1 =
        .const ind.d.name (alloc.vec.Vec.deref levels).val := hrr ▸ hspine
    refine spine_head_const_of_substBlock (fun a ha => ?_) rbF 0 hsp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    exact ⟨_, rfl⟩
  · rw [hdIty]
    exact cleanTerm_of_exprDenotes hnd₀ hty'D (fun _ _ h => by simp at h) hRes3 (fun _ => hStr3)


/-- The parameter telescope, levels and indices read from the former certificates agree with the logical block. -/
def FormerTelescopeMatch
    (L₀ : LogicalWorld)
    (ι : IndSig)
    (I : Inductive L₀.ζ ι)
    (inds : alloc.vec.Vec inductive.Ind)
    (i0 : inductive.Ind)
    (ul : Lvl)
    (ck1 : check.Checker)
    (hnd0 : i0.d.params.val.Nodup)
    (hnsorts : ι.nsorts = inds.val.length)
    (hnparams : ι.nparams = i0.params.val)
    (hnlevels : ι.nlevels = i0.d.params.val.length)
    (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val) : Prop :=
      ∀ (Δ_params₀ : Metalean.Ctx L₀.ζ i0.d.params.val.length 0 i0.params.val)
        (lv₀ : Level i0.d.params.val.length),
        TeleWF L₀.E (fun _ => True) .nil Δ_params₀ →
        LvlDenotes i0.d.params.val ul lv₀ →
        (∀ (s : Fin inds.val.length),
          ∃ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
              (i0.params.val + (inds.val[s.val]'s.isLt).indices.val))
            (ty' : Expr L₀.ζ i0.d.params.val.length 0),
            TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx ∧
            ExprDenotes L₀.E .all L₀.B (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels)
              i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s.val]'s.isLt).d.ty ty' ∧
            ExprProjTeleOK L₀.E L₀.B (termCell ck1.en.t.scope) (inds.val[s.val]'s.isLt).d.ty ty' ∧
            (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ)) →
        (∀ ν, (hnlevels ▸ I.level).eval ν = lv₀.eval ν) ∧
        CtxEquiv L₀.E Δ_params₀ (hnlevels ▸ hnparams ▸ I.params) ∧
        (∀ (s : Fin ι.nsorts),
          let s' : Fin inds.val.length := ⟨s.val, hnsorts ▸ s.isLt⟩
          ∀ (Δ_idx : Metalean.Ctx L₀.ζ i0.d.params.val.length i0.params.val
              (i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val))
            (ty' : Expr L₀.ζ i0.d.params.val.length 0),
            TeleWF L₀.E (fun _ => True) Δ_params₀ Δ_idx →
            ExprDenotes L₀.E .all L₀.B (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels)
              i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[s'.val]'s'.isLt).d.ty ty' →
            (L₀.E[.nil] ⊢ ty' ≡ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) typ) →
            CtxEquiv L₀.E (Δ_params₀ ++ Δ_idx)
              (hnlevels ▸ (by rw [hnparams, hnindices s] :
                ι.nparams + ι.nindices s = i0.params.val + (inds.val[s'.val]'s'.isLt).indices.val) ▸
                (I.params ++ I.indices s)) ∧
            TeleWF L₀.E (fun _ => True) I.params (I.indices s))

/-- A native result in the extended world either comes from the original world or is witnessed by a typed computation in the extended environment. -/
def NativeResultExtension
    (W₁ : Layered.Nbe.World)
    (input : parse.Input)
    (kn : nbe.Known)
    (L₀ : LogicalWorld)
    (ι : IndSig)
    (I : Inductive L₀.ζ ι)
    (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step) : Prop := ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition →
      W₁.natOp cname = some op →
      W₁.authorized cname →
      NativeResult W₁ op x y r →
      B₁.resolve cname = some occ → B₁.coord occ = some rc →
      (∃ rc₀, (staticWorld input.t input.env input.context kn).ClassIs cname .Definition ∧
        (staticWorld input.t input.env input.context kn).natOp cname = some op ∧
        (staticWorld input.t input.env input.context kn).authorized cname ∧
        NativeResult (staticWorld input.t input.env input.context kn) op x y r ∧
        L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl)) ∨
      ∃ (h' a' b' T r' : Expr (L₀.ζ.snoc (.inductive ι)) 0 0),
        denoteCoord (L₀.E.snoc (.inductive I)) B₁ rc List.nil = some h' ∧
        litN (L₀.E.snoc (.inductive I)) B₁ x = some a' ∧
        litN (L₀.E.snoc (.inductive I)) B₁ y = some b' ∧
        (∀ z, r = .nat z → litN (L₀.E.snoc (.inductive I)) B₁ z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, B₁.resolve bname = some bocc ∧ B₁.coord bocc = some brc ∧
            denoteCoord (L₀.E.snoc (.inductive I)) B₁ brc List.nil = some r') ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)

/-- Each former has a selected telescope walk with distinct, value-free binders and a cleanliness transfer for each changed step before the final sort. -/
def FormerCleanCertificates
    (inds : alloc.vec.Vec inductive.Ind)
    (i0 : inductive.Ind)
    (ck1 : check.Checker)
    (G1 : Ghost)
    (Δ1 : Ctx)
    (params : alloc.vec.Vec U32)
    (ul : Lvl) : Prop := ∀ (s : Fin inds.val.length),
      ∃ xs, xs.length = i0.params.val + (inds.val[s.val]'s.isLt).indices.val ∧
        FormerCertClean (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets params
          (inds.val[s.val]'s.isLt).d.ty i0.params.val xs ul ∧
        (∀ k (hk : k < xs.length) xi, termCell ck1.en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
          ∀ lid l, G1.locals Δ1.context lid = some l → l.index = xi.val → l.ty.Below 0 ∧ l.value = none) ∧
        ∀ k (hk : k < xs.length), BinderPolarity (engineWorld ck1.en) G1.locals Δ1 ck1.en ck1.gadgets
          (decide (s.val = 0)) i0.params.val k (xs[k]'hk)

open scoped Model.ProofParts

start_proof generateRows
    {rows : U32 → Option env.Decl} {input out : parse.Input}
    {kn : nbe.Known}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {decls : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {res : U32} {ils : alloc.vec.Vec U32}
    {i0 : inductive.Ind}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {ul : Lvl} {params : alloc.vec.Vec U32}
    {pqs : List (U32 × RawTerm)} {names levels : alloc.vec.Vec U32} {ds dsMeta : List env.Decl}
    {ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {ck5 : check.Checker} {G5 : Ghost} {Δ5 : Ctx} {b : Bool}
    {ck7 ck8 : check.Checker} {Δ7 : Ctx} {recps : alloc.vec.Vec U32} {kLike : Bool} {elim : U32}
    {selfRec : inductive.Recursors} {Pv Mv Miv : List (U32 × RawTerm)}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {gL : LitGate}
    (hEI : EnvOK input.t input.env input.context rows)
    (hi0 : inds.val[0]? = some i0)
    (hIndUnif : ∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = i0.params ∧
      i.d.params.val = i0.d.params.val ∧ i.all.val = inds.val.map (·.d.name))
    (hCtorUnif : ∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = i0.d.params.val ∧
      c.params = i0.params)
    (hΔ1p : Δ1.params = i0.d.params.val) (hΔ1u : Δ1.unsafe_ = false)
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en)
    (hlv1 : LvlEval (arenaCell ck1.en.t.u.levels) res ul)
    (hClean1 : FormerCleanCertificates inds i0 ck1 G1 Δ1 params ul)
    (hNoFree1 : ∀ (s : Fin inds.val.length),
      ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i)
    (hgI1 : GadgetsInv ck1.en.t rows ck1.gadgets)
    (hds1 : List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds)
    (hilsLen : ils.val.length = inds.val.length)
    (hCtorsFilt : ∀ i ∈ inds.val.take ils.val.length,
      i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name))
    (hcerts3 : List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
      CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
        (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
        (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val)
    (hck3 : Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.env.names = ck1.en.env.names ∧
      (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added))
    (hX3 : WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }))
    (hΔ3p : Δ3.params = i0.d.params.val) (hΔ3u : Δ3.unsafe_ = false)
    (hrun1 : OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs)
    (hE_ck1 : EnvOK ck1.en.t ck1.en.env ck1.en.context rows)
    (hlvls : List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val))
    (hNamesNd : (inds.val.map fun i : inductive.Ind => i.d.name).Nodup)
    (hlw5 : LevelArenaWF ck5.en.t.u.levels)
    (hxN13 : TermArenasExtend ck1.en.t.scope ck3.en.t.scope)
    (hxL13 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels)
    (hxL35 : ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels)
    (hxN1Out : TermArenasExtend ck1.en.t.scope out.t.scope)
    (hxL1Out : ArenaExtends ck1.en.t.u.levels out.t.u.levels)
    (hxN3Out : TermArenasExtend ck3.en.t.scope out.t.scope)
    (hxL3Out : ArenaExtends ck3.en.t.u.levels out.t.u.levels)
    (hb5 : b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
      (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
        RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc ∧
        FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs))
    (hsu : selfRec.universes = recps.slice)
    (hMinLen : selfRec.minors.val.length = ctors.val.length)
    (hDeclOut : List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope Pv Mv Miv
      (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
      (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
      decls.val (inds.val.zipIdx 0))
    (hCerts : RecDeclCerts rows ds ck5 ck7 ck8 selfRec out.t.scope out.t.u.levels Δ7 inds.val ctors.val i0
      (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is)
    (hkEq : kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
      ∃ c, ctors.val = [c] ∧ c.fields = 0#usize)
    (hbt : b = true → elim = 0#u32 ∧ recps = i0.d.params)
    (hbf : b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
      recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val)
    (hMetaRows : List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta)
    (hxNOut : TermArenasExtend input.t.scope out.t.scope)
    (hxLOut : ArenaExtends input.t.u.levels out.t.u.levels)
    (W₁ : Layered.Nbe.World)
    (hW₁node : ∀ e, W₁.node e = termCell out.t.scope e.val)
    (hW₁src : ∀ l, W₁.srcLevel l = arenaCell out.t.u.levels l.val)
    (hW₁level : ∀ l u, W₁.level l = some u → RawUnivEval (arenaCell out.t.u.levels) l u)
    (hW₁decl : ∀ n d, W₁.decl n = some d → ∃ dRaw, (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))))
      n = some dRaw ∧ d = declInfo dRaw)
    {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC (staticWorld input.t input.env input.context kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = termCell input.t.scope)
    (hL₀src : L₀.srcLevels = arenaCell input.t.u.levels)
    {g_ck1 : GenContextC}
    (hnd0 : i0.d.params.val.Nodup)
    (hSubW1 : WorldSubClosed (engineWorld ck1.en) (engineWorld ck1.en) (fun _ => false))
    (hkm1 : GenKnownMatch (engineWorld ck1.en) g_ck1)
    (hL_ck1 : WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
      (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false))
    (hBlockFoot : ∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
      CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c)
    (hRowW1 : ∀ n row, rows n = some row → (engineWorld ck1.en).decl n = some (declInfo row))
    {ι : IndSig} (I : Inductive L₀.ζ ι)
    (h0 : ι.nnested = 0)
    (hnsorts : ι.nsorts = inds.val.length)
    (hnparams : ι.nparams = i0.params.val)
    (hnlevels : ι.nlevels = i0.d.params.val.length)
    (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val)
    (hTotalCtors : Fin.sum ι.nctors = ctors.val.length)
    (hEmptyCtors : inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0)
    (hKLikeMatch : ∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
      inds.val.length = 1 → ctors.val = [c] →
      ι.nctors ⟨0, h0'⟩ = 1 ∧
        ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val)
    (hSingleSub : ∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
      RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc →
      FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
      (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
      (∀ s c (f : Fin (ι.ctors s c).nfields),
        ((I.ctors s c).ordinary f).level = .zero ∨
          ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
      (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero))
    (hFormerMatch : FormerTelescopeMatch L₀ ι I inds i0 ul ck1 hnd0 hnsorts hnparams hnlevels hnindices)
    (hFootFresh : BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val)
    (hAuthBack : ∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
      (engineWorld ck1.en).authorized m)
    (hCtorFoot : ∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
      CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
        c ∈ inds.val.map (·.d.name))
    (hCtorClosed : ∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc ∧
      rc.maxBound = 0 ∧ rc.freeBound = 0)
    (hNK : ∀ m ∈ inds.val.map (·.d.name), ¬ KnownSlot (engineWorld ck1.en) m)
    (hLitRaw : ∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc →
      ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
      (inductive.literal_has_occ ck3.en.env (Array.to_slice term.NAT_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨true, false⟩ rc) ∧
        (inductive.literal_has_occ ck3.en.env (Array.to_slice term.STRING_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨false, true⟩ rc))
    (hTr : KnownAgrees ck3.en.known ck1.en.known gL ∧ KnownAgrees ck1.en.known ck3.en.known gL ∧
      LitWorld (engineWorld ck3.en) gL (fun _ => False) ∧
      (∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc → ¬ RawHasLit gL rc) ∧
      ∀ k (hk : k < pqs.length), ¬ RawHasLit gL (pqs[k]'hk).2 ∧
        (∀ i, RawFree (pqs[k]'hk).2 i → ∃ j, ∃ hj : j < k, (pqs[j]'(by omega)).1.val = i) ∧
        ∃ ty, ck1.en.locals.val[(pqs[k]'hk).1.val]? = some (ty, none))
    (hCtorMatch : CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
    (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here)
    (hdecSome : B₁.indDecor .here = some dec)
    (hDecOnlyProp : dec.onlyProp = b)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hdecInj : ∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hIndRows : IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val)
    (hCtorRowBind : ∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
      CtorRowBind B₁ dec
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
        ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
        (termCell out.t.scope) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ)
    (hRecrRows : RecrRowsOblig B₁ dec ck1.en.t.scope out.t.scope out.t.u.levels recps.val Pv Mv Miv
      i0.params (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val)
    (hOldResolve : ∀ n dRaw occ, rows n = some dRaw →
      B₁.resolve n = some occ → L₀.B.resolve n = some occ)
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
      ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n →
      W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hCtorNew : ∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
      (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
      W₁.decl n = some d →
      B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
      ¬ ((staticWorld input.t input.env input.context kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
      ∃ ind np nf, d.kind = .Constructor ind np nf)
    (hNatNew : ∀ n d, g₁.resolve `Nat = some n →
      W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT)))
    (hNatZeroNew : ∀ n d, g₁.resolve `Nat.zero = some n →
      W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t)
    (hNatSuccNew : ∀ n d, g₁.resolve `Nat.succ = some n →
      W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t)
    (hBoolNew : ∀ n d, g₁.resolve `Bool = some n →
      W₁.decl n = some d → d.Safe →
      (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT))
    (hNativeSplit : NativeResultExtension W₁ input kn L₀ ι I B₁)
    (hReflect : ∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
      (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
      {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
      GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
        sSort c hi ls
        (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
      GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
        ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j))
    (hPropNew : NewIndPropProjOblig B₁) :
    let W₀ := staticWorld input.t input.env input.context kn
    let L_ck1 : LogicalWorld :=
      LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
    (∀ g, ck1.gadgets = some g → GadgetsSound L_ck1 g.unary.val g.binary.val) ∧
    InductiveBlockWF L₀.E I ∧
    Entry.SetSupported L₀.E (.inductive I) ∧
    ∃ (hE₁ : EnvWF (L₀.E.snoc (.inductive I))),
      let L₁ : LogicalWorld := LogicalWorld.mk (L₀.ζ.snoc (.inductive ι))
        (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
        (termCell out.t.scope) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁
      WorldAgreesC W₁ g₁ K₁ L₁ ∧
      ∃ st : DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁, L₁⟩,
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre := by
  revert hEI hi0 hIndUnif hCtorUnif hΔ1p hΔ1u hinv1 hlv1 hClean1 hNoFree1 hgI1 hds1 hilsLen hCtorsFilt
    hcerts3 hck3 hX3 hΔ3p hΔ3u hrun1 hE_ck1 hlvls hNamesNd hlw5 hxN13 hxL13 hxL35 hxN1Out hxL1Out hxN3Out
    hxL3Out hb5 hsu hMinLen hDeclOut hCerts hkEq hbt hbf hMetaRows hxNOut hxLOut hW₁node hW₁src hW₁level
    hW₁decl hL₀ hL₀nd hL₀src hSubW1 hkm1 hL_ck1 hBlockFoot hRowW1 hTotalCtors hEmptyCtors hKLikeMatch
    hSingleSub hFormerMatch hFootFresh hAuthBack hCtorFoot hCtorClosed hNK hLitRaw hTr hCtorMatch hdecSome
    hDecOnlyProp hext hdecInj hIndRows hCtorRowBind hRecrRows hOldResolve hResolveSafe hResolvesFoot
    hSpellings hKnown hCtorNew hNatNew hNatZeroNew hNatSuccNew hBoolNew hNativeSplit hReflect hPropNew

resume_proof generateRows := by
  obtain ⟨hIndCoord, hIndCtorOblig⟩ := hIndRows
  obtain ⟨hRecrCoord, hIndResolve, hFormerLit, hRecCtorOblig⟩ := hRecrRows
  have hnc0 : ctors.val = [] → ∀ s₀ : Fin ι.nsorts, ι.nctors s₀ = 0 := fun hc s₀ =>
    fin_sum_zero_apply _ (by rw [hTotalCtors, hc]; rfl) s₀
  -- a family row's binding facts: the family's coordinate, and without constructors nothing else
  have hIndRowBind : ∀ (s : Fin ι.nsorts) (occ : Occurrence),
      IndRowBind B₁ dec recursive s (inds.val[s.val]'(hnsorts ▸ s.isLt)) occ := by
    intro s occ
    by_cases hc : ctors.val = []
    · dsimp only [IndRowBind]
      intro hres
      have hn := hnc0 hc
      have hcs : (inds.val[s.val]'(hnsorts ▸ s.isLt)).ctors.val = [] := by
        rw [hCtorsFilt _ (by rw [List.take_of_length_le (by omega)]; exact List.getElem_mem _), hc]; rfl
      refine ⟨hIndCoord s occ hres, fun c => absurd c.isLt (by have := hn s; omega),
        ⟨by simp [hcs, hn s], fun j hj => absurd hj (by simp [hcs])⟩,
        fun _ s' c => absurd c.isLt (by have := hn s'; omega),
        fun _ => ⟨fun s' c => absurd c.isLt (by have := hn s'; omega),
          fun s' c => absurd c.isLt (by have := hn s'; omega)⟩⟩
    · exact hIndCtorOblig hc s occ
  revert hRecrCoord hIndResolve hFormerLit hRecCtorOblig hIndRowBind

resume_proof generateRows := by
  -- The ck1 check stays inside the footprint of the settled names. `S` masks its complement and the block's
  -- family names, except those filling a `Known` slot, which every masked world keeps.
  let L_ck1 : LogicalWorld :=
    LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
      (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
  let F : U32 → Prop := CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
  let S : U32 → Bool := fun c => @decide (¬ F c ∨ (c ∈ inds.val.map (·.d.name) ∧ ¬ KnownSlot (engineWorld ck1.en) c))
    (Classical.propDecidable _)
  have hSF : ∀ c, S c = false ↔ F c ∧ (c ∈ inds.val.map (·.d.name) → KnownSlot (engineWorld ck1.en) c) := fun c => by
    simp only [S]
    rw [decide_eq_false_iff_not]
    constructor
    · intro h
      exact ⟨Classical.byContradiction fun h' => h (.inl h'),
        fun hm => Classical.byContradiction fun h' => h (.inr ⟨hm, h'⟩)⟩
    · rintro ⟨hF, hK⟩ (h | ⟨hm, h⟩)
      · exact h hF
      · exact h (hK hm)
  have hSpell : ∀ {sp n}, sp ∈ fixedSpellings → g_ck1.resolve sp = some n → KnownSlot (engineWorld ck1.en) n →
      S n = false :=
    fun hsp hn hk => (hSF _).mpr ⟨.ofSpelling ⟨_, hsp, hn⟩, fun _ => hk⟩
  have hKnS : KnownClean (engineWorld ck1.en) S :=
    ⟨fun _ hn => hSpell (sp := `Nat) (by decide) (by rw [← hkm1.nat]; exact hn) (.inl hn),
     fun _ hn => hSpell (sp := `Nat.zero) (by decide) (by rw [← hkm1.nat_zero]; exact hn) (.inr (.inl hn)),
     fun _ hn => hSpell (sp := `Nat.succ) (by decide) (by rw [← hkm1.nat_succ]; exact hn) (.inr (.inr (.inl hn))),
     fun _ hn => hSpell (sp := `Bool.true) (by decide) (by rw [← hkm1.bool_true]; exact hn) (.inr (.inr (.inr (.inl hn)))),
     fun _ hn => hSpell (sp := `Bool.false) (by decide) (by rw [← hkm1.bool_false]; exact hn) (.inr (.inr (.inr (.inr (.inl hn)))))⟩
  have hStrS : StringKnownClean (engineWorld ck1.en) S :=
    ⟨fun _ hn => hSpell (sp := `String) (by decide) (by rw [← hkm1.string]; exact hn) (.inr (.inr (.inr (.inr (.inr (.inl hn)))))),
     fun _ hn => hSpell (sp := `String.ofList) (by decide) (by rw [← hkm1.string_of_list]; exact hn) (.inr (.inr (.inr (.inr (.inr (.inr (.inl hn))))))),
     fun _ hn => hSpell (sp := `Char) (by decide) (by rw [← hkm1.char_]; exact hn) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hn)))))))),
     fun _ hn => hSpell (sp := `Char.ofNat) (by decide) (by rw [← hkm1.char_of_nat]; exact hn) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hn))))))))),
     fun _ hn => hSpell (sp := `List) (by decide) (by rw [← hkm1.list]; exact hn) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hn)))))))))),
     fun _ hn => hSpell (sp := `List.nil) (by decide) (by rw [← hkm1.list_nil]; exact hn) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hn))))))))))),
     fun _ hn => hSpell (sp := `List.cons) (by decide) (by rw [← hkm1.list_cons]; exact hn) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hn)))))))))))⟩
  have hRowS : ∀ n d m, (engineWorld ck1.en).decl n = some d → S n = false →
      CRowEdge (engineWorld ck1.en) n m → S m = false := fun n d m hd hsn he =>
    (hSF m).mpr ⟨.step ((hSF n).mp hsn).1 he, fun hm => absurd he ((hFootFresh m hm).2.1 n d hd)⟩
  have hResS : ∀ c occ, L₀.B.resolve c = some occ → S c = false := fun c occ h =>
    (hSF c).mpr ⟨.ofKey ⟨occ, h⟩, fun hm => absurd ⟨occ, h⟩ (hFootFresh c hm).1⟩
  have hBlockS : ∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c → S c = false :=
    fun ind hind c hc => (hSF c).mpr ⟨hBlockFoot ind hind c hc, fun hm => absurd hc ((hFootFresh c hm).2.2 ind hind)⟩
  have hCtorS : ∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
      S c = false ∨ c ∈ inds.val.map (·.d.name) := fun ct hct c hc => by
    by_cases hm : c ∈ inds.val.map (·.d.name)
    · exact .inr hm
    · exact (hCtorFoot ct hct c hc).imp (fun hF => (hSF c).mpr ⟨hF, fun h => absurd h hm⟩) id
  have hFrS : NamesFresh (engineWorld ck1.en) S :=
    NamesFresh.of_closed hSubW1 hRowS hKnS hStrS
  have hLS : WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => S c = false) L_ck1 :=
    hL_ck1.mono fun c hc => ((hSF c).mp hc).1
  revert hResS hBlockS hCtorS hFrS hLS

resume_proof generateRows := by
  obtain ⟨hGadSound, Δ_params₀, lv₀, hWFp₀, hLvD₀, hPTab, hFormers⟩ :=
    formers_of_generate_inner L_ck1 hi0 hinv1 S hFrS.1 hFrS.2.1 hFrS.2.2 hkm1 hΔ1u hLS
      hResS rfl hΔ1p.symm rfl
      (fun _ => rfl) (fun _ => rfl) hRowW1 hgI1
      hClean1 hNoFree1
      (fun s c hc => hBlockS _ (List.getElem_mem s.isLt) c hc)
  obtain ⟨hLvlEq, hParamsEq, hIdxMatch⟩ := hFormerMatch Δ_params₀ lv₀ hWFp₀ hLvD₀ hFormers
  have hLvDenI : LvlDenotes i0.d.params.val ul (hnlevels ▸ I.level) := fun ν φ hm => by
    rw [hLvlEq ν]; exact hLvD₀ ν φ hm
  -- each former's reading before admission, convertible to the family's type
  have hFam0 : ∀ t : Fin ι.nsorts, ∃ ty' : Expr L₀.ζ i0.d.params.val.length 0,
      ExprDenotes L₀.E .all L₀.B (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels)
        i0.d.params.val hnd0 .nil (fun _ => none) (inds.val[t.val]'(hnsorts ▸ t.isLt)).d.ty ty' ∧
      ExprProjTeleOK L₀.E L₀.B (termCell ck1.en.t.scope) (inds.val[t.val]'(hnsorts ▸ t.isLt)).d.ty ty' ∧
      (L₀.E[.nil] ⊢ (hnlevels ▸ ((I.params ++ I.indices t).pi (.sort I.level))) ≡ ty' typ) := by
    intro t
    obtain ⟨Δ_idx, ty', hWFi, hTyD, hTyP, hTyEq⟩ := hFormers ⟨t.val, hnsorts ▸ t.isLt⟩
    have hAppEq := (hIdxMatch t Δ_idx ty' hWFi hTyD hTyEq).1
    have hAppOK : L₀.E[Δ_params₀ ++ Δ_idx] ⊢ ok :=
      teleWF_ctxOK (teleWF_ctxOK_nil hWFp₀) hWFi
    have hlvEqS : lv₀ = hnlevels ▸ I.level := Level.ext (fun ν => (hLvlEq ν).symm)
    have hSortEq : L₀.E[Δ_params₀ ++ Δ_idx] ⊢ .sort lv₀ ≡ .sort (hnlevels ▸ I.level) typ := by
      rw [hlvEqS]; exact TypeEq.ofDefEq .sortDF
    have hPiCastEq : L₀.E[.nil] ⊢ (Δ_params₀ ++ Δ_idx).pi (.sort lv₀) ≡
        (hnlevels ▸ ((I.params ++ I.indices t).pi (.sort I.level))) typ := by
      have h1 := ctxEquiv_pi_typeEq L₀.hE hAppOK hAppEq hSortEq
      have hpiCast : ∀ {ℓ m : Nat} (hℓ : ι.nlevels = ℓ) (hm : ι.nparams + ι.nindices t = m)
          (Γ : Metalean.Ctx L₀.ζ ι.nlevels 0 (ι.nparams + ι.nindices t)) (lv : Level ι.nlevels),
          (hℓ ▸ hm ▸ Γ).pi (.sort (hℓ ▸ lv)) = hℓ ▸ (Γ.pi (.sort lv)) := by
        intro ℓ m hℓ hm Γ lv; subst hℓ; subst hm; rfl
      have h2 := hpiCast hnlevels
        (by rw [hnparams, hnindices t] :
          ι.nparams + ι.nindices t = i0.params.val + (inds.val[t.val]'(hnsorts ▸ t.isLt)).indices.val)
        (I.params ++ I.indices t) I.level
      rwa [h2] at h1
    exact ⟨ty', hTyD, hTyP, (hTyEq.trans hPiCastEq).symm⟩
  revert hGadSound hPTab hParamsEq hLvDenI hFam0

resume_proof generateRows := by
  have hdsNames : ∀ d ∈ ds, d.name ∈ inds.val.map (·.d.name) := by
    intro d hd
    obtain ⟨⟨ind, il⟩, hmem, hrow⟩ := List.Forall₂.mem_right hds1 _ hd
    obtain ⟨_, _, -, rfl⟩ := hrow
    exact List.mem_map.mpr ⟨ind, List.of_mem_zip hmem |>.1, rfl⟩
  have hpCast : TeleWF L₀.E (fun _ => True) .nil (hnlevels ▸ hnparams ▸ I.params) := by
    have hgen : ∀ {n : Nat} {Γ₁ Γ₂ : Metalean.Ctx L₀.ζ i0.d.params.val.length 0 n},
        CtxEquiv L₀.E Γ₁ Γ₂ → TeleWF L₀.E (fun _ => True) .nil Γ₁ → TeleWF L₀.E (fun _ => True) .nil Γ₂ := by
      intro n Γ₁ Γ₂ hEq hwf1
      induction hEq with
      | nil => exact .nil
      | @snoc m Δ₁ Δ₂ A₁ A₂ hpre hA ih =>
        cases hwf1 with
        | snoc hwfP _ =>
          have hwfR := ih hwfP
          have hAright : ∃ u : Level i0.d.params.val.length, L₀.E[Δ₁] ⊢ A₂ : .sort u := by
            cases hA with
            | single hd => obtain ⟨u, hd⟩ := hd; exact ⟨u, hd.right⟩
            | tail _ hd => obtain ⟨u, hd⟩ := hd; exact ⟨u, hd.right⟩
          obtain ⟨u, hd⟩ := hAright
          have h1 : TeleWF L₀.E (fun _ => True) Δ₁ ((.nil : Metalean.Ctx _ _ _ _).snoc A₂) :=
            .snoc .nil ⟨u, trivial, by rw [Tele.append_nil]; exact hd⟩
          have h2 := teleWF_ctxEquiv_transport hpre h1
          cases h2 with
          | snoc _ hB =>
            obtain ⟨u', _, hBu'⟩ := hB
            rw [Tele.append_nil] at hBu'
            exact .snoc hwfR ⟨u', trivial, by rw [Tele.nil_append]; exact hBu'⟩
    exact hgen hParamsEq hWFp₀
  have hp : TeleWF L₀.E (fun _ => True) .nil I.params := by
    have hcast : ∀ {ℓ₁ ℓ₂ n₁ n₂ : Nat} (hℓ : ℓ₁ = ℓ₂) (hn : n₁ = n₂)
        (Δ : Metalean.Ctx L₀.ζ ℓ₁ 0 n₁),
        TeleWF L₀.E (fun _ => True) .nil (hℓ ▸ hn ▸ Δ) → TeleWF L₀.E (fun _ => True) .nil Δ := by
      intro ℓ₁ ℓ₂ n₁ n₂ hℓ hn Δ h; subst hℓ; subst hn; exact h
    exact hcast hnlevels hnparams I.params hpCast
  revert hdsNames hp

resume_proof generateRows := by
  have hi : ∀ s : Fin ι.nsorts, TeleWF L₀.E (fun _ => True) I.params (I.indices s) := by
    intro s
    obtain ⟨Δ_idx, ty', hWFi, hTyD, _, hTyEq⟩ := hFormers ⟨s.val, hnsorts ▸ s.isLt⟩
    exact (hIdxMatch s Δ_idx ty' hWFi hTyD hTyEq).2
  have hFormerDecl : ∀ (k : Nat) (hk : k < inds.val.length), ∃ dI : DeclInfo,
      (engineWorld ck3.en).decl (inds.val[k]'hk).d.name = some dI ∧ dI.params = i0.d.params.val ∧
        dI.ty = (inds.val[k]'hk).d.ty := by
    intro k hk
    have hlenZ : k < (inds.val.zip ils.val).length := by simp [hilsLen]; exact hk
    have hkd : k < ds.length := by rw [← hds1.length_eq]; exact hlenZ
    have hdsMap : ds.map (·.name) = inds.val.map fun i : inductive.Ind => i.d.name := by
      apply List.ext_getElem (by simp [← hds1.length_eq, hilsLen])
      intro i hi1 hi2
      obtain ⟨_, _, -, hdi⟩ := hds1.get (by simp at hi1 ⊢; rw [← hds1.length_eq] at hi1; simpa using hi1) (by simpa using hi1)
      simp only [List.get_eq_getElem] at hdi
      simp only [List.getElem_map]
      rw [hdi]
      simp
    obtain ⟨_, _, -, hdk⟩ := hds1.get hlenZ hkd
    simp only [List.get_eq_getElem] at hdk
    have hrow := foldl_update_getElem_of_nodup ds rows k hkd (hdsMap ▸ hNamesNd)
    have hname : (ds[k]'hkd).name = (inds.val[k]'hk).d.name := by rw [hdk]; simp
    refine ⟨declInfo (ds[k]'hkd), ?_, ?_, ?_⟩
    · rw [engineWorld_decl_rows hck3.2.1.env.table, ← hname, hrow]; rfl
    · change (ds[k]'hkd).params.val = _
      rw [hdk]
      simpa using (hIndUnif _ (List.getElem_mem hk)).2.2.1
    · change (ds[k]'hkd).ty = _
      rw [hdk]; simp
  have hHeadTy : ∀ s : Fin ι.nsorts, ∃ (hs : s.val < inds.val.length) (ty' : Expr L₀.ζ i0.d.params.val.length 0)
      (lv : Level i0.d.params.val.length),
      ExprDenotes L₀.E .all L₀.B (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) i0.d.params.val hnd0
        .nil (fun _ => none) (inds.val[s.val]'hs).d.ty ty' ∧
      ExprProjTeleOK L₀.E L₀.B (termCell ck3.en.t.scope) (inds.val[s.val]'hs).d.ty ty' ∧
      (L₀.E[.nil] ⊢ ty' ≡ Metalean.Ctx.pi (.sort lv) (ctxRecast hnlevels rfl (I.params ++ I.indices s)) typ) ∧
      LvlDenotes i0.d.params.val ul lv := by
    intro s
    have hs : s.val < inds.val.length := hnsorts ▸ s.isLt
    obtain ⟨Δ_idx, ty', hWFi, hTyD, hTyP, hTyEq⟩ := hFormers ⟨s.val, hs⟩
    obtain ⟨hEqI, _⟩ := hIdxMatch s Δ_idx ty' hWFi hTyD hTyEq
    have hok : L₀.E[Δ_params₀ ++ Δ_idx] ⊢ ok := teleWF_ctxOK (teleWF_ctxOK_nil hWFp₀) hWFi
    have hpi := ctxEquiv_pi_typeEq L₀.hE hok hEqI (B₁ := .sort lv₀) (B₂ := .sort lv₀) (TypeEq.ofDefEq .sortDF)
    refine ⟨hs, ty', lv₀, exprDenotes_mono_arenas hxN13.cells hxL13 hTyD, exprProjTeleOK_mono_arenas hxN13.cells hTyP, ?_⟩
    refine ⟨?_, hLvD₀⟩
    rw [← pi_sort_ctxRecast hnlevels (by rw [hnparams, hnindices s])]
    exact hTyEq.trans hpi
  revert hi hFormerDecl hHeadTy

resume_proof generateRows := by
  have hDirect : BlockDirectWF L₀.E I h0 := by
    have hFreshS : ∀ m ∈ inds.val.map (·.d.name), S m = true := fun m hm => by
      cases hS : S m with
      | true => rfl
      | false => exact absurd (((hSF m).mp hS).2 hm) (hNK m hm)
    have hordAll := ordinaryFields_of_phase2 (L₀ := L₀) (hnd0 := hnd0) hi0 hE_ck1 hck3 hX3 hxN13 hxL13
      hdsNames hΔ3p hΔ3u hrun1 hcerts3 hFreshS
      hRowS hKnS hStrS hkm1 hLS hResS hAuthBack Δ_params₀ hWFp₀ hPTab I hnlevels hnparams
      hParamsEq hLvDenI hCtorS hCtorClosed hLitRaw hTr
      h0 hCtorMatch hlvls hFormerDecl hHeadTy hp hi
    have htgt := targetIndices_of_phase2 (L₀ := L₀) (hnd0 := hnd0) hi0 hE_ck1 hck3 hxN13 hxL13
      hdsNames hΔ3p hΔ3u hcerts3 hFreshS
      hRowS hKnS hStrS hkm1 hLS hResS hAuthBack I hnlevels hnparams hCtorClosed h0 hCtorMatch hlvls
      hFormerDecl hHeadTy hrun1 hTr hp hi
    exact ⟨fun s c f => ((hordAll s c).1 f).1, fun s c f => ((hordAll s c).1 f).2,
      fun s c f => ((hordAll s c).2 f).1, fun s c f => ((hordAll s c).2 f).2, htgt⟩
  obtain ⟨hordD, hordLvlD, hrecTeleD, hrecIdxD, htgtD⟩ := hDirect
  obtain ⟨hBlock, hE₁, hSupp⟩ :=
    ordinary_block_admit_and_setSupported L₀.E L₀.hE I h0 hp hi hordD hordLvlD hrecTeleD hrecIdxD htgtD
  clear hordD hordLvlD hrecTeleD hrecIdxD htgtD hck3 hX3 hrun1 hE_ck1 hFootFresh hAuthBack hCtorFoot hCtorClosed
    hLitRaw hTr hCtorMatch hPTab hdsNames hFormerDecl hHeadTy hlvls hNamesNd
  revert hBlock hE₁ hSupp

resume_proof generateRows := by
  have hLvEval3 : LvlEval (arenaCell ck3.en.t.u.levels) res ul := LvlEval.mono hxL13 hlv1
  have hLvEval5 : LvlEval (arenaCell ck5.en.t.u.levels) res ul := LvlEval.mono hxL35 hLvEval3
  have hLvEvalOut : LvlEval (arenaCell out.t.u.levels) res ul := LvlEval.mono hxL1Out hlv1
  have hDefSoundC : ∀ n d value hints occ',
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) n = some d →
      d.kind = .Definition value hints → d.unsafe_ = false → d.«partial» = false →
      B₁.resolve n = some occ' →
      RowReadsAsC (LogicalWorld.mk _ (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
        (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels)
        i0.d.params.val hnd0 false false) (declInfo d) occ' := by
    intro n0 d0 val0 hints0 occ0 hrC hkd _ _ hres0
    have hrOld : rows n0 = some d0 := by
      rcases foldl_update_mem_or (·.name) (fun x => x) ds rows n0 d0 hrC with ⟨di, hdi, -, rfl⟩ | ⟨hr0, -⟩
      · obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hdi
        have hir' := hds1.get (i := j') (by have := hds1.length_eq; omega) hj'
        simp only [List.get_eq_getElem] at hir'
        obtain ⟨_, _, _, hdiEq⟩ := hir'
        rw [hdiEq] at hkd; cases hkd
      · exact hr0
    have hresOld := hOldResolve n0 d0 occ0 hrOld hres0
    have hdecl1 := hRowW1 n0 d0 hrOld
    have hR1 := hL_ck1.declSound n0 (declInfo d0) occ0 hdecl1 hresOld
    exact rowReadsAsC_lift_step (L₀ := L_ck1) (L₁ := LogicalWorld.mk _ (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
      (termCell ck3.en.t.scope) (arenaCell ck3.en.t.u.levels) i0.d.params.val hnd0 false false)
      (.step .refl) hext hxN13.cells hxL13 hdecInj hR1
  revert hLvEval5 hLvEvalOut hDefSoundC

resume_proof generateRows := by
  -- each constructor's coordinate, and its source fields' well-formedness and match with the public fields at
  -- every level instance
  have hCtorTele : ∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
      B₁.resolve (ctors.val[j]'hj).d.name = some occ →
      ∃ (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)), B₁.coord occ = some (.ctor .here sSort c) ∧
        ∀ {ℓ : Nat} (lsI : Fin ι.nlevels → Level ℓ),
          Metalean.CtxWF (L₀.E.snoc (.inductive I))
            (((L₀.E.snoc (.inductive I)).get .here).block.params{lsI} ++ (dec.srcFields (.inl sSort) c){lsI}) ∧
          (dec.ctorPerm (.inl sSort) c).TeleMatch
            (((((L₀.E.snoc (.inductive I)).get .here).block.ctors sSort c).fieldTele
              ((L₀.E.snoc (.inductive I)).get .here).block .here lsI .var).castEnd (Nat.add_assoc ..))
            ((dec.srcFields (.inl sSort) c){lsI}) := by
    intro j hj occ hres
    obtain ⟨ty₀, u, htyD3, htyP3, htyTy, hPostTele⟩ := hCtorRowBind j hj occ hres
    have hcj := hcerts3.get (i := j) hj (by have := hcerts3.length_eq; omega)
    simp only [List.get_eq_getElem] at hcj
    obtain ⟨ck0, _, hcertJ⟩ := hcj
    obtain ⟨i0_c, xs, _, _, bodyF, doms, hdoms, states, hst, Δ_ctor, ef', uf,
      hi0_c, hle, hsub, hWF, hBind, hDf, hPf, hTyf, hEq⟩ :=
      ctorCert_to_ctorTele_and_pos hE₁ hDefSoundC hcertJ hΔ3u htyD3 htyP3 htyTy
    obtain ⟨sSort, c, _, hco, -, -, -, hDecTy, -⟩ :=
      hPostTele i0_c xs bodyF doms hdoms states hst Δ_ctor ef' uf hi0_c hle hsub hWF
      (fun k hk => ⟨(hBind k hk).1, (hBind k hk).2.1, (hBind k hk).2.2.1, fun hge =>
        let ⟨q1, q2, q3, q4, q5, q6, q7, r1, r2, r3, r4, r5, r6, _⟩ := (hBind k hk).2.2.2 hge
        ⟨q1, q2, q3, q4, q5, q6, q7, r1, r2, r3, r4, r5, r6⟩⟩) hDf hPf hTyf hEq
    refine ⟨sSort, c, hco, fun {ℓ} lsI => ?_⟩
    have hlsI : (fun i : Fin ι.nlevels => (List.ofFn lsI)[i.val]'(by have := i.isLt; simp)) = lsI :=
      funext fun i => by simp
    obtain ⟨hOK, hTM, -⟩ := hDecTy (List.ofFn lsI) (by simp; omega)
    exact hlsI ▸ ⟨hOK, hTM⟩
  revert hCtorTele

resume_proof generateRows := by
  -- the same for every logical constructor, through the physical constructor its family's row names
  have hSrcFields : ∀ (s₀ : Fin ι.nsorts) (c : Fin (ι.nctors s₀)) {ℓ : Nat} (lsI : Fin ι.nlevels → Level ℓ),
      Metalean.CtxWF (L₀.E.snoc (.inductive I))
        (((L₀.E.snoc (.inductive I)).get .here).block.params{lsI} ++ (dec.srcFields (.inl s₀) c){lsI}) ∧
      (dec.ctorPerm (.inl s₀) c).TeleMatch
        (((((L₀.E.snoc (.inductive I)).get .here).block.ctors s₀ c).fieldTele
          ((L₀.E.snoc (.inductive I)).get .here).block .here lsI .var).castEnd (Nat.add_assoc ..))
        ((dec.srcFields (.inl s₀) c){lsI}) := by
    intro s₀ c ℓ lsI
    obtain ⟨occI, hresI0⟩ := hIndResolve s₀
    obtain ⟨-, -, ⟨hct, hctC⟩, -⟩ := hIndRowBind s₀ occI hresI0
    have hcl : c.val < (inds.val[s₀.val]'(hnsorts ▸ s₀.isLt)).ctors.val.length := by rw [hct]; exact c.isLt
    obtain ⟨occC, hresC, hcoC⟩ := hctC c.val hcl
    have hF := hCtorsFilt (inds.val[s₀.val]'(hnsorts ▸ s₀.isLt))
      (by rw [List.take_of_length_le (by omega)]; exact List.getElem_mem _)
    have hmem : ((inds.val[s₀.val]'(hnsorts ▸ s₀.isLt)).ctors.val[c.val]'hcl) ∈
        (ctors.val.filter fun ct => decide (ct.induct = (inds.val[s₀.val]'(hnsorts ▸ s₀.isLt)).d.name)).map
          (·.d.name) := hF ▸ List.getElem_mem _
    obtain ⟨ct, hctm, hctn⟩ := List.mem_map.mp hmem
    obtain ⟨jj, hjj, hjjEq⟩ := List.getElem_of_mem (List.mem_filter.mp hctm).1
    obtain ⟨sS, cc, hco, hall⟩ := hCtorTele jj hjj occC (by rw [hjjEq, hctn]; exact hresC)
    rw [hcoC] at hco
    cases hco
    exact hall lsI
  revert hSrcFields

resume_proof generateRows := by
  let W₀ := staticWorld input.t input.env input.context kn
  let L₁ : LogicalWorld := LogicalWorld.mk (L₀.ζ.snoc (.inductive ι))
    (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
    (termCell out.t.scope) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁
  suffices hL₁ : WorldAgreesC W₁ g₁ K₁ L₁ by
    have hStepOK : Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported)
        (Env.Prefix.step Env.Prefix.refl : L₀.E.as ⟶ (L₀.E.snoc (.inductive I)).as) :=
      .step .refl hSupp
    exact ⟨hGadSound, hBlock, hSupp, hE₁, hL₁, ⟨⟨.step .refl, rfl, fun _ => hL₁⟩, hStepOK⟩⟩
  refine worldAgrees_extend_step_lifted hL₀ (.step .refl) hext
    (fun e nd hnd => by rw [hL₀nd] at hnd; exact hxNOut.cells e nd hnd)
    (fun l v hlv => by rw [hL₀src] at hlv; exact hxLOut l v hlv)
    hdecInj ?_ hResolveSafe hResolvesFoot hSpellings hKnown
    (fun e nd h => by rw [hW₁node] at h; exact h) (fun e nd h => by rw [hW₁node]; exact h)
    (fun l u h => by rw [hW₁src] at h; exact h) hW₁level
    ?_ hNatNew hNatZeroNew hNatSuccNew hBoolNew hNativeSplit hReflect ?_
  rotate_left
  · intro n d occ ι' η sSort c hd hres hco
    by_cases hold : W₀.decl n = some d ∧ L₀.B.resolve n = some occ
    · obtain ⟨rc₀, _, _, _, hco0, _⟩ := hL₀.declSound n d occ hold.1 hold.2
      exact .inl ⟨hold.1, hold.2, rc₀, hco0⟩
    · exact .inr (hCtorNew n d occ η sSort c hd hres hco hold)
  · intro ι' η dec' hdec'
    cases η with
    | here => exact .inr (hPropNew dec' hdec')
    | there η₀ => exact .inl ⟨η₀, rfl⟩
  intro n d occ hd hres
  obtain ⟨dRaw, hrFin, rfl⟩ := hW₁decl n _ hd
  rcases foldl_update_mem_index (·.name) (fun x => x) dsMeta _ n dRaw hrFin with
    ⟨j, hj, hnmEq, rfl⟩ | ⟨hr4, hNeMeta⟩
  revert hnmEq hres
  rotate_left
  revert hr4 hNeMeta hres
  rotate_left

resume_proof generateRows := by
  right
  have hlenM : dsMeta.length = (inds.val.zip ils.val).length := hMetaRows.length_eq.symm
  have hjZip : j < (inds.val.zip ils.val).length := hlenM ▸ hj
  have hjInd : j < inds.val.length := by simp [hilsLen] at hjZip; omega
  have hmr := hMetaRows.get (i := j) hjZip hj
  simp only [List.get_eq_getElem] at hmr
  obtain ⟨ident, hdmEq⟩ := hmr
  have hzipEq : (inds.val.zip ils.val)[j]'hjZip = (inds.val[j]'hjInd, ils.val[j]'(by omega)) :=
    List.getElem_zip
  rw [hzipEq] at hdmEq
  let s : Fin ι.nsorts := ⟨j, hnsorts.symm ▸ hjInd⟩
  let ind := inds.val[j]'hjInd
  have hIndU := hIndUnif ind (List.getElem_mem hjInd)
  have hdmName : (dsMeta[j]'hj).name = ind.d.name := by rw [hdmEq]
  have hresInd : B₁.resolve ind.d.name = some occ := by rw [← hdmName, hnmEq]; exact hres
  obtain ⟨hco, htm, hCtors, hNoRec, hNonProp⟩ := hIndRowBind s occ hresInd
  obtain ⟨ty', hTyD, hTyP, hFullEq0⟩ := hFam0 s
  have hTyD1 : ExprDenotes (L₀.E.snoc (.inductive I)) .all B₁ (termCell out.t.scope)
      (arenaCell out.t.u.levels) i0.d.params.val hnd0 .nil (fun _ => none) ind.d.ty
      (ty'.map (.step .refl)) :=
    exprDenotes_map_env hext hxN1Out.cells hxL1Out hTyD
  have hTyP1 : ExprProjTeleOK (L₀.E.snoc (.inductive I)) B₁ (termCell out.t.scope)
      ind.d.ty (ty'.map (.step .refl)) :=
    exprProjTeleOK_map_env hext hxN1Out.cells hTyP
  have hFullEq1 : (L₀.E.snoc (.inductive I))[.nil] ⊢
      (hnlevels ▸ ((I.params ++ I.indices s).pi (.sort I.level))).map (.step .refl) ≡
      ty'.map (.step .refl) typ :=
    TypeEqR.map (.step .refl) (fun _ _ h => h) hFullEq0
  obtain ⟨uTy, hTy1⟩ : ∃ uTy, (L₀.E.snoc (.inductive I))[.nil] ⊢ ty'.map (.step .refl) : .sort uTy := by
    cases hFullEq1 with
    | single hd => obtain ⟨u, hd⟩ := hd; exact ⟨u, hd.right⟩
    | tail _ hd => obtain ⟨u, hd⟩ := hd; exact ⟨u, hd.right⟩
  have hdmParams : (declInfo (dsMeta[j]'hj)).params = i0.d.params.val := by
    simp only [declInfo, hdmEq]; exact hIndU.2.2.1
  have hdmTy : (declInfo (dsMeta[j]'hj)).ty = ind.d.ty := by
    dsimp only [ind]; simp only [declInfo, hdmEq]
  have hdmKind : (declInfo (dsMeta[j]'hj)).kind =
      .Inductive ind.params ind.indices ind.ctors recursive reflexive 0#usize ind.all res (ils.val[j]'(by omega)) := by
    dsimp only [ind]; simp only [declInfo, hdmEq]
  revert hco htm hCtors hNoRec hNonProp hTyD1 hTyP1 uTy hTy1 hdmParams hdmTy hdmKind

resume_proof generateRows := by
  have hRowInd : ∀ (d' : DeclInfo), d'.params = i0.d.params.val → d'.ty = ind.d.ty →
      d'.kind = .Inductive ind.params ind.indices ind.ctors recursive reflexive 0#usize ind.all res (ils.val[j]'(by omega)) →
      RowReadsAsC L₁ d' occ := by
    intro d' hdp hdt hdk
    cases d' with
    | mk psD tyD kindD unsD partD =>
      simp only at hdp hdt hdk
      subst hdp; subst hdt
      refine rowReadsAsC_new_inductive (sSort := s)
        (hnd := hnd0) (ty₀ := ty'.map (.step .refl)) (u := uTy)
        hdk hco ⟨dec, hdecSome, fun c => rowFieldExchange_of_typed (htm c).2⟩
        ⟨by rw [hIndU.2.1]; exact hnparams.symm, (hnindices s).symm,
          by rw [hIndU.2.2.2, List.length_map, hnsorts]⟩
        hCtors (fun hr => ⟨h0, hNoRec hr⟩) hNonProp
        ⟨ul, hnlevels, rawUnivEval_of_lvlEval hLvEvalOut, hLvDenI⟩
        hTyD1 hTyP1 hTy1
        (fun {ℓ} ls hlen => by
          refine ⟨by rw [hlen, hnlevels], ?_⟩
          have hInst := TypeEqR.instLevel
            (fun i : Param i0.d.params.val.length => ls[i.val]'(by have := i.isLt; rw [hlen]; exact this))
            hFullEq1
          have hSpecCast : ∀ {ℓp : Nat} (hℓp : ι.nlevels = ℓp) (ls' : List (Level ℓ)) (hlen' : ls'.length = ℓp),
              (indHeadSpec (L₀.E.snoc (.inductive I)) .here s
                (fun i => ls'[i.val]'(by have := i.isLt; rw [hlen', ← hℓp]; exact this))).type =
              InstLevel.inst
                (fun i : Param ℓp => ls'[i.val]'(by have := i.isLt; rw [hlen']; exact this))
                ((hℓp ▸ ((I.params ++ I.indices s).pi (.sort I.level))).map (.step .refl)) := by
            intro ℓp hℓp ls' hlen'; subst hℓp
            rw [indHeadSpec_type_eq_map_instL]
          rw [hSpecCast hnlevels ls hlen]
          exact hInst)
  exact hRowInd (declInfo (dsMeta[j]'hj)) hdmParams hdmTy hdmKind

resume_proof generateRows := by
  rcases foldl_update_mem_index (·.name) (fun x => x) decls.val _ n dRaw hr4 with
      ⟨j, hj, hnmEq, rfl⟩ | ⟨hr2, _⟩
  right
  revert hnmEq
  rotate_left
  revert hr2
  rotate_left

resume_proof generateRows := by
  have hlenD : decls.val.length = inds.val.length := by
    have := hDeclOut.length_eq; simpa using this
  have hjInd : j < inds.val.length := hlenD ▸ hj
  let s : Fin ι.nsorts := ⟨j, hnsorts.symm ▸ hjInd⟩
  have hdo := hDeclOut.get (i := j) hj (by simp; omega)
  simp only [List.get_eq_getElem] at hdo
  have hzipI : (inds.val.zipIdx 0)[j]'(by simp; omega) = (inds.val[j]'hjInd, j) := by simp
  rw [hzipI] at hdo
  obtain ⟨iq, hIsj, _, hDrPs, _, _, hTyRaw, rules, hDrKind, hRuleOut⟩ := hdo
  have hDrPsEq : (decls.val[j]'hj).params.val = recps.val := by
    rw [hDrPs, hsu]; rfl
  have hndR : (decls.val[j]'hj).params.val.Nodup := by
    rw [hDrPsEq]
    cases hb : b with
    | true =>
      obtain ⟨-, hrecEq⟩ := hbt hb
      rw [hrecEq]; exact hnd0
    | false =>
      obtain ⟨nFresh, _, hrecEq, hnotMem⟩ := hbf hb
      rw [hrecEq]
      exact List.nodup_cons.mpr ⟨hnotMem, hnd0⟩
  have hpsLen : (decls.val[j]'hj).params.val.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1) := by
    rw [hDrPsEq, hDecOnlyProp]
    cases hb : b with
    | true =>
      obtain ⟨-, hrecEq⟩ := hbt hb
      simp [hrecEq, hnlevels]
    | false =>
      obtain ⟨nFresh, _, hrecEq, _⟩ := hbf hb
      simp [hrecEq, hnlevels]
  have hkProp : kLike = true →
      (∀ ν, ((L₀.E.snoc (.inductive I)).get .here).block.level.eval ν = 0) ∧
      ι.nsorts = 1 ∧ ι.nnested = 0 ∧
      ∃ (h0' : 0 < ι.nsorts), ι.nctors ⟨0, h0'⟩ = 1 ∧
        ∃ (hc0 : 0 < ι.nctors ⟨0, h0'⟩), ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = 0 :=
    kLike_of_generate_inner hnd0 h0 hnsorts hKLikeMatch hnlevels hlw5 hLvEval5 hLvDenI hkEq
  have hArity : i0.params.val = ι.nparams ∧
      (inds.val[j]'hjInd).indices.val = ι.allNindices (.inl s) ∧
      (Slice.len inds.slice).val = ι.nsorts + ι.nnested ∧
      (Slice.len selfRec.minors).val = Fin.sum ι.nctors + Fin.sum ι.auxNctors := by
    refine ⟨hnparams.symm, ?_, ?_, ?_⟩
    · exact (hnindices s).symm
    · change inds.val.length = ι.nsorts + ι.nnested
      rw [h0, Nat.add_zero, hnsorts]
    · have haux0 : Fin.sum ι.auxNctors = 0 := by
        have hfin0 : ∀ {n : Nat} (f : Fin n → Nat), n = 0 → Fin.sum f = 0 := by
          intro n f hn; subst hn; rfl
        exact hfin0 ι.auxNctors h0
      change selfRec.minors.val.length = Fin.sum ι.nctors + Fin.sum ι.auxNctors
      rw [hMinLen, hTotalCtors, haux0, Nat.add_zero]
  revert hIsj hTyRaw hDrKind hRuleOut hndR hpsLen hkProp hArity

resume_proof generateRows := by
  have hAllow :
      let ls : Fin ι.nlevels → Level (declInfo (decls.val[j]'hj)).params.length := fun j' =>
        if hop : dec.onlyProp then .param ⟨j'.val, by have := j'.isLt; simp [declInfo, hop] at hpsLen ⊢; omega⟩
        else .param ⟨j'.val + 1, by have := j'.isLt; simp [declInfo, hop] at hpsLen ⊢; omega⟩
      let l : Level (declInfo (decls.val[j]'hj)).params.length :=
        if hop : dec.onlyProp then .zero else .param ⟨0, by simp [declInfo, hop] at hpsLen ⊢; omega⟩
      ((L₀.E.snoc (.inductive I)).get .here).block.RecAllowed ls l := by
    dsimp only
    simp only [Env.get, Entry.map, Entry.block, Inductive.recAllowed_map]
    exact recAllowed_of_generate_phase3 I hnd0 h0 hnlevels hLvEval3 hLvDenI
      hEmptyCtors hSingleSub hb5 _ _ (fun hbt' => by simp [hDecOnlyProp, hbt'])
  -- the row's type and rules, read from the recursor declarations' certificates
  have hresI : ∀ t : Fin ι.nsorts, ∃ occ', B₁.resolve (inds.val[t.val]'(hnsorts ▸ t.isLt)).d.name = some occ' ∧
      B₁.coord occ' = some (.ind .here t) := fun t => by
    obtain ⟨occ', h⟩ := hIndResolve t
    exact ⟨occ', h, (hIndRowBind t occ' h).1⟩
  revert hAllow hresI

resume_proof generateRows := by
  suffices hAt : ∀ (ps' : List U32) (_ : ps' = recps.val) (hnd' : ps'.Nodup)
      (hpsLen' : ps'.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)),
      RecrTypeFacts (recWorld hE₁ B₁ (termCell out.t.scope) (arenaCell out.t.u.levels) ps' hnd') .here
        s dec hpsLen' (decls.val[j]'hj).ty ∧
      ∀ r ∈ rules.val, PrimaryRuleIotaOblig B₁ (termCell out.t.scope) (arenaCell out.t.u.levels) ps' hnd'
        s dec hpsLen' r by
    obtain ⟨⟨ty₀, u, htyD, htyP, htyTy, hRecSpecTy⟩, hRulesIota⟩ := hAt _ hDrPsEq hndR hpsLen
    obtain ⟨occInd, hIndRes, hIndCo⟩ := hresI s
    exact rowReadsAsC_new_recursor_primary_iota (s := s) (dec := dec)
      (d := declInfo (decls.val[j]'hj)) (hnd := hndR) hDrKind hpsLen (hRecrCoord s hj occ (hnmEq ▸ hres))
      hdecSome hIndRes hIndCo hArity hkProp hAllow hRulesIota htyD htyP htyTy hRecSpecTy
  intro ps' hps' hnd' hpsLen'
  subst hps'
  obtain ⟨T8, infos8, e08, params8, opens8, hPeel8, hPvLen, hVarP8, hMC8, hII8, hMvEq, hpw8, hMivSub, -,
    hMivLenC, hRsLen, -, hgI8, -, -, hxN8O, hxL8O, hxL7O, hZeroO, hlvO⟩ := hCerts
  subst hMvEq
  have hinfLen : infos8.length = ι.nsorts := hMC8.length_eq.symm.trans hnsorts.symm
  have hIsLen : Is.length = ι.nsorts := hII8.length_eq.symm.trans hinfLen
  have hjIs : j < Is.length := by omega
  obtain rfl : iq = Is[j]'hjIs := by
    rw [List.getElem?_eq_getElem hjIs] at hIsj; exact (Option.some.inj hIsj).symm
  have hcase : (dec.onlyProp = true ∧ recps.val = i0.d.params.val) ∨
      (dec.onlyProp = false ∧ ∃ n0, recps.val = n0 :: i0.d.params.val) := by
    rw [hDecOnlyProp]
    cases hb : b with
    | true => exact .inl ⟨rfl, by rw [(hbt hb).2]⟩
    | false =>
      obtain ⟨n0, _, hrec, _⟩ := hbf hb
      exact .inr ⟨rfl, n0, hrec⟩
  have helim : (dec.onlyProp = true ∧ arenaCell out.t.u.levels elim.val = some .Zero) ∨
      (dec.onlyProp = false ∧ ∃ n0, arenaCell out.t.u.levels elim.val = some (.Param n0) ∧
        recps.val = n0 :: i0.d.params.val) := by
    rw [hDecOnlyProp]
    cases hb : b with
    | true =>
      obtain ⟨he0, _⟩ := hbt hb
      refine .inl ⟨rfl, ?_⟩
      rw [he0]; exact hZeroO
    | false =>
      obtain ⟨n0, hc, hrec, _⟩ := hbf hb
      exact .inr ⟨rfl, n0, hxL7O _ _ hc, hrec⟩
  revert hPeel8 hPvLen hVarP8 hpw8 hMivSub hMivLenC hRsLen hgI8 hxN8O hxL8O hlvO hcase helim

resume_proof generateRows := by
  have hLit : ∀ t : Fin ι.nsorts, ∃ R, RawTermDenotes (termCell out.t.scope)
      (inds.val[t.val]'(hnsorts ▸ t.isLt)).d.ty R ∧ R.maxBound = 0 ∧
      ∀ k < Pv.length + (inds.val[t.val]'(hnsorts ▸ t.isLt)).indices.val,
        ∃ a b, rawPiPeel R k = some (.pi a b) := by
    intro t
    obtain ⟨R, hR, hpi⟩ := hFormerLit (inds.val[t.val]'(hnsorts ▸ t.isLt)) (List.getElem_mem _)
    obtain ⟨ty', hTyD, -, -⟩ := hFam0 t
    exact ⟨R, hR.mono hxN1Out.cells, Nat.le_zero.mp (exprDenotes_maxBound_le hTyD hR),
      fun k hk => hpi k (by omega)⟩
  have hback : ∀ n0 d0 v0 h0', (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
        Function.update r c.d.name (some (ctorRow i0.params c)))
      (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        rows)) n0 = some d0 → d0.kind = .Definition v0 h0' → rows n0 = some d0 := by
    intro n0 d0 v0 h0' hr hk
    rcases foldl_update_mem_index (·.d.name) (ctorRow i0.params) ctors.val _ n0 d0 hr with
      ⟨_, _, _, rfl⟩ | ⟨hr2, -⟩
    · simp [ctorRow] at hk
    · rcases foldl_update_mem_or (·.name) (fun x => x) ds rows n0 d0 hr2 with ⟨di, hdi, -, rfl⟩ | ⟨hr0, -⟩
      · obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hdi
        have hir' := hds1.get (i := j') (by have := hds1.length_eq; omega) hj'
        simp only [List.get_eq_getElem] at hir'
        obtain ⟨_, _, _, hdiEq⟩ := hir'
        rw [hdiEq] at hk; cases hk
      · exact hr0
  have hG8 : ∀ g, ck8.gadgets = some g → GadgetsSound (recWorld hE₁ B₁ (termCell out.t.scope)
      (arenaCell out.t.u.levels) recps.val hnd') g.unary.val g.binary.val := by
    intro g hg
    refine gadgetsSound_of_rows (fun n0 d0 _ _ occ0 hr0 _ _ _ hres0 => ?_) (gadgetsOK_restrict (hgI8 g hg) hback)
      (fun e nd h => hxN8O.cells _ _ h) (fun k u h => hxL8O k.val _ h)
    exact rowReadsAsC_lift_step (L₀ := L_ck1) (L₁ := recWorld hE₁ B₁ (termCell out.t.scope)
      (arenaCell out.t.u.levels) recps.val hnd') (.step .refl) hext hxN1Out.cells hxL1Out hdecInj
      (hL_ck1.declSound n0 (declInfo d0) occ0 (hRowW1 n0 d0 hr0) (hOldResolve n0 d0 occ0 hr0 hres0))
  have hAllowG : ((L₀.E.snoc (.inductive I)).get .here).block.RecAllowed (recLsGen dec hpsLen')
      (recLGen dec hpsLen') := by
    simp only [Env.get, Entry.map, Entry.block, Inductive.recAllowed_map]
    exact recAllowed_of_generate_phase3 I hnd0 h0 hnlevels hLvEval3 hLvDenI
      hEmptyCtors hSingleSub hb5 _ _ (fun hbt' => by simp [recLGen, hDecOnlyProp, hbt'])
  revert hLit hG8 hAllowG

resume_proof generateRows := by
  have hMinors : (Fin.sum ι.nctors = 0 ∧ Miv = []) ∨ MinorsOblig (recWorld hE₁ B₁
      (termCell out.t.scope) (arenaCell out.t.u.levels) recps.val hnd') .here dec hpsLen' Pv
      (Is.map (·.2.2)) Miv := by
    by_cases hc : ctors.val = []
    · rw [hc] at hMivLenC
      exact .inl ⟨by rw [hTotalCtors, hc]; rfl, List.eq_nil_of_length_eq_zero hMivLenC⟩
    · exact .inr ((hRecCtorOblig hc hnd' hpsLen').1 hE₁)
  have hi0L : 0 < inds.val.length := by omega
  have hi0E : inds.val[0]'hi0L = i0 := by
    rw [List.getElem?_eq_getElem hi0L] at hi0; exact Option.some.inj hi0
  refine ⟨recrRowBind_parts hE₁ hext dec h0 s (N1 := termCell ck1.en.t.scope)
    (Lv1 := arenaCell ck1.en.t.u.levels) (LvOut := arenaCell out.t.u.levels) (NA := out.t.scope)
    hxN1Out.cells hxL1Out hnd0 hnd' hnlevels hcase hpsLen' hG8 hAllowG
    (fun s₀ c => (hSrcFields s₀ c _).1) (fun s₀ c => (hSrcFields s₀ c _).2)
    inds.val hnsorts.symm (fun t => (hnindices t).symm) hFam0 Pv (hPvLen.trans hnparams.symm) hLit hresI
    hxN8O infos8 hinfLen Is hIsLen
    (fun t => forall₂_at hMC8 t.val (by omega) (by omega))
    (fun t => forall₂_at hII8 t.val (by omega) (by omega))
    (fun t => pairwise_family Pv hpw8 (List.getElem_mem _)) (by omega) (by rw [hi0E]; exact hPeel8)
    hVarP8 hlvO helim Miv (hndAll_of_pairwise Pv Miv Is opens8 hpw8 hMivSub j hjIs) hMinors
    (hTyRaw.mono hxN8O.cells), ?_⟩
  by_cases hc : ctors.val = []
  · intro r hr
    rw [hc] at hRsLen
    obtain rfl : Rs = [] := List.eq_nil_of_length_eq_zero hRsLen
    have hr0 : rules.val = [] := by simpa using hRuleOut.length_eq
    rw [hr0] at hr; cases hr
  · exact (hRecCtorOblig hc hnd' hpsLen').2 s hj rules hDrKind

resume_proof generateRows := by
  rcases foldl_update_mem_index (·.d.name) (ctorRow i0.params) ctors.val _ n dRaw hr2 with
      ⟨j, hj, hnmEq, rfl⟩ | ⟨hr1, _⟩
  · right
    let ct := ctors.val[j]'hj
    have hCtU := hCtorUnif ct (List.getElem_mem hj)
    obtain ⟨ty₀, u, htyD3, htyP3, htyTy, hPostTele⟩ := hCtorRowBind j hj occ (hnmEq ▸ hres)
    have hshLen := hcerts3.length_eq
    have hcj := hcerts3.get (i := j) hj (by omega)
    simp only [List.get_eq_getElem] at hcj
    obtain ⟨ck0, _, hcertJ⟩ := hcj
    obtain ⟨i0_c, xs, _, _, bodyF, doms, hdoms, states, hst, Δ_ctor, ef', uf,
      hi0_c, hle, hsub, hWF, hBind, hDf, hPf, hTyf, hEq⟩ :=
      ctorCert_to_ctorTele_and_pos hE₁ hDefSoundC hcertJ hΔ3u htyD3 htyP3 htyTy
    obtain ⟨sSort, c, occInd, hco, hIndRes, hIndCo, hFields, hDecTy, hPropCtor⟩ :=
      hPostTele i0_c xs bodyF doms hdoms states hst Δ_ctor ef' uf
        hi0_c hle hsub hWF (fun k hk => ⟨(hBind k hk).1, (hBind k hk).2.1, (hBind k hk).2.2.1, fun hge =>
let ⟨q1, q2, q3, q4, q5, q6, q7, r1, r2, r3, r4, r5, r6, _⟩ := (hBind k hk).2.2.2 hge
⟨q1, q2, q3, q4, q5, q6, q7, r1, r2, r3, r4, r5, r6⟩⟩) hDf hPf hTyf hEq
    have htyDOut : ExprDenotes (L₀.E.snoc (.inductive I)) .all B₁ (termCell out.t.scope)
        (arenaCell out.t.u.levels) i0.d.params.val hnd0 .nil (fun _ => none) ct.d.ty ty₀ :=
      exprDenotes_mono_arenas hxN3Out.cells hxL3Out htyD3
    have htyPOut : ExprProjTeleOK (L₀.E.snoc (.inductive I)) B₁ (termCell out.t.scope)
        ct.d.ty ty₀ :=
      exprProjTeleOK_mono_arenas hxN3Out.cells htyP3
    have hctPs : (declInfo (ctorRow i0.params ct)).params = i0.d.params.val := hCtU.2.1
    have hctTy : (declInfo (ctorRow i0.params ct)).ty = ct.d.ty := rfl
    have hRowCtor : ∀ (d' : DeclInfo), d'.params = i0.d.params.val → d'.ty = ct.d.ty →
        d'.kind = .Constructor ct.induct i0.params ct.fields →
        RowReadsAsC L₁ d' occ := by
      intro d' hdp hdt hdk
      cases d' with
      | mk psD tyD kindD unsD partD =>
        simp only at hdp hdt hdk
        subst hdp; subst hdt
        exact rowReadsAsC_new_constructor (sSort := sSort) (c := c)
          (hnd := hnd0) (ty₀ := ty₀) (u := u)
          hdk hco hIndRes hIndCo ⟨hnparams.symm, hFields⟩
          ⟨dec, hdecSome, fun {ℓ} ls hlen => by
            obtain ⟨hOK, hTM, hTE⟩ := hDecTy ls hlen
            exact ⟨by rw [hlen, hnlevels], hOK, hTM, hTE⟩⟩
          (fun hlv0 huniq hiE dec' hdec' => ⟨hnlevels, hPropCtor hlv0 huniq hiE dec' hdec'⟩)
          htyDOut htyPOut htyTy
    exact hRowCtor (declInfo (ctorRow i0.params ct)) hctPs hctTy rfl
  revert hr1

finish_proof generateRows := by
  rcases foldl_update_mem_index (·.name) (fun x => x) ds rows n dRaw hr1 with
    ⟨j, hj, hnmEq, _⟩ | ⟨hrOld, _⟩
  · exfalso
    have hlenD : ds.length = (inds.val.zip ils.val).length := hds1.length_eq.symm
    have hlenM : dsMeta.length = (inds.val.zip ils.val).length := hMetaRows.length_eq.symm
    have hjZip : j < (inds.val.zip ils.val).length := hlenD ▸ hj
    have hjM : j < dsMeta.length := hlenM.symm ▸ hjZip
    have hir := hds1.get (i := j) hjZip hj
    have hmr := hMetaRows.get (i := j) hjZip hjM
    simp only [List.get_eq_getElem] at hir hmr
    obtain ⟨_, _, _, hdEq⟩ := hir
    obtain ⟨_, hdmEq⟩ := hmr
    have hnameM : (dsMeta[j]'hjM).name = n := by
      rw [hdmEq]; simp only; rw [← hnmEq, hdEq]
    exact hNeMeta (dsMeta[j]'hjM) (List.getElem_mem hjM) hnameM
  · exact .inl ⟨staticWorld_decl_of_row hEI hrOld, hOldResolve n dRaw occ hrOld hres⟩

/-- The certificate-to-Metalean bridge of `inductive_generate_inner_to_metalean` for any output world `W₁`
that reads the output's arenas and whose declarations are rows of the generated block's rows `rowsFinal`.

The constructors' ordinary fields, recursive fields and target indices are derived from phase 2's certificates
for the logical inductive `I` that `CtorsOrdMatch` binds to the physical constructors. Phase 2 may read known
constants that name the block's own families; its certificates are read at phase 1's known constants instead
(`hTr`: the tables agree outside the gate `gL`, and the rows, the constructor types and the parameters' types
hold no literal of a gated kind), where no family name fills a slot (`hNK`). Through `CtorsOrdMatch` the bridge
covers constructors whose parameter binder domains read as `I`'s parameter types,
whose later binders and target do not syntactically mention a recursive field, and whose recursive fields'
domains are syntactically `Π tele, I_t params indices`. -/
theorem inductive_generate_inner_to_metalean_rows
    {rows : U32 → Option env.Decl} {input out : parse.Input}
    {kn : nbe.Known}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {decls : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {res : U32} {ils : alloc.vec.Vec U32}
    {i0 : inductive.Ind}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {ul : Lvl} {params : alloc.vec.Vec U32}
    {pqs : List (U32 × RawTerm)} {names levels : alloc.vec.Vec U32} {ds dsMeta : List env.Decl}
    {ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {ck5 : check.Checker} {G5 : Ghost} {Δ5 : Ctx} {b : Bool}
    {ck7 ck8 : check.Checker} {Δ7 : Ctx} {recps : alloc.vec.Vec U32} {kLike : Bool} {elim : U32}
    {selfRec : inductive.Recursors} {Pv Mv Miv : List (U32 × RawTerm)}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {gL : LitGate}
    (hEI : EnvOK input.t input.env input.context rows)
    (hi0 : inds.val[0]? = some i0)
    (hIndUnif : ∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = i0.params ∧
      i.d.params.val = i0.d.params.val ∧ i.all.val = inds.val.map (·.d.name))
    (hCtorUnif : ∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = i0.d.params.val ∧
      c.params = i0.params)
    (hΔ1p : Δ1.params = i0.d.params.val) (hΔ1u : Δ1.unsafe_ = false)
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en)
    (hlv1 : LvlEval (arenaCell ck1.en.t.u.levels) res ul)
    (hClean1 : FormerCleanCertificates inds i0 ck1 G1 Δ1 params ul)
    (hNoFree1 : ∀ (s : Fin inds.val.length),
      ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i)
    (hgI1 : GadgetsInv ck1.en.t rows ck1.gadgets)
    (hds1 : List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds)
    (hilsLen : ils.val.length = inds.val.length)
    (hCtorsFilt : ∀ i ∈ inds.val.take ils.val.length,
      i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name))
    (hcerts3 : List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
      CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
        (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
        (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val)
    (hck3 : Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.env.names = ck1.en.env.names ∧
      (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added))
    (hX3 : WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }))
    (hΔ3p : Δ3.params = i0.d.params.val) (hΔ3u : Δ3.unsafe_ = false)
    (hrun1 : OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs)
    (hE_ck1 : EnvOK ck1.en.t ck1.en.env ck1.en.context rows)
    (hlvls : List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val))
    (hNamesNd : (inds.val.map fun i : inductive.Ind => i.d.name).Nodup)
    (hlw5 : LevelArenaWF ck5.en.t.u.levels)
    (hxN13 : TermArenasExtend ck1.en.t.scope ck3.en.t.scope)
    (hxL13 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels)
    (hxL35 : ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels)
    (hxN1Out : TermArenasExtend ck1.en.t.scope out.t.scope)
    (hxL1Out : ArenaExtends ck1.en.t.u.levels out.t.u.levels)
    (hxN3Out : TermArenasExtend ck3.en.t.scope out.t.scope)
    (hxL3Out : ArenaExtends ck3.en.t.u.levels out.t.u.levels)
    (hb5 : b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
      (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
        RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc ∧
        FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs))
    (hsu : selfRec.universes = recps.slice)
    (hMinLen : selfRec.minors.val.length = ctors.val.length)
    (hDeclOut : List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope Pv Mv Miv
      (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
      (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
      decls.val (inds.val.zipIdx 0))
    (hCerts : RecDeclCerts rows ds ck5 ck7 ck8 selfRec out.t.scope out.t.u.levels Δ7 inds.val ctors.val i0
      (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is)
    (hkEq : kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
      ∃ c, ctors.val = [c] ∧ c.fields = 0#usize)
    (hbt : b = true → elim = 0#u32 ∧ recps = i0.d.params)
    (hbf : b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
      recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val)
    (hMetaRows : List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta)
    (hxNOut : TermArenasExtend input.t.scope out.t.scope)
    (hxLOut : ArenaExtends input.t.u.levels out.t.u.levels)
    (W₁ : Layered.Nbe.World)
    (hW₁node : ∀ e, W₁.node e = termCell out.t.scope e.val)
    (hW₁src : ∀ l, W₁.srcLevel l = arenaCell out.t.u.levels l.val)
    (hW₁level : ∀ l u, W₁.level l = some u → RawUnivEval (arenaCell out.t.u.levels) l u)
    (hW₁decl : ∀ n d, W₁.decl n = some d → ∃ dRaw, (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))))
      n = some dRaw ∧ d = declInfo dRaw)
    {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC (staticWorld input.t input.env input.context kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = termCell input.t.scope)
    (hL₀src : L₀.srcLevels = arenaCell input.t.u.levels)
    {g_ck1 : GenContextC}
    (hnd0 : i0.d.params.val.Nodup)
    (hSubW1 : WorldSubClosed (engineWorld ck1.en) (engineWorld ck1.en) (fun _ => false))
    (hkm1 : GenKnownMatch (engineWorld ck1.en) g_ck1)
    (hL_ck1 : WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
      (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false))
    (hBlockFoot : ∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
      CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c)
    (hRowW1 : ∀ n row, rows n = some row → (engineWorld ck1.en).decl n = some (declInfo row))
    {ι : IndSig} (I : Inductive L₀.ζ ι)
    (h0 : ι.nnested = 0)
    (hnsorts : ι.nsorts = inds.val.length)
    (hnparams : ι.nparams = i0.params.val)
    (hnlevels : ι.nlevels = i0.d.params.val.length)
    (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val)
    (hTotalCtors : Fin.sum ι.nctors = ctors.val.length)
    (hEmptyCtors : inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0)
    (hKLikeMatch : ∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
      inds.val.length = 1 → ctors.val = [c] →
      ι.nctors ⟨0, h0'⟩ = 1 ∧
        ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val)
    (hSingleSub : ∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
      RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc →
      FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
      (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
      (∀ s c (f : Fin (ι.ctors s c).nfields),
        ((I.ctors s c).ordinary f).level = .zero ∨
          ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
      (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero))
    (hFormerMatch : FormerTelescopeMatch L₀ ι I inds i0 ul ck1 hnd0 hnsorts hnparams hnlevels hnindices)
    (hFootFresh : BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val)
    (hAuthBack : ∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
      (engineWorld ck1.en).authorized m)
    (hCtorFoot : ∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
      CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
        c ∈ inds.val.map (·.d.name))
    (hCtorClosed : ∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc ∧
      rc.maxBound = 0 ∧ rc.freeBound = 0)
    (hNK : ∀ m ∈ inds.val.map (·.d.name), ¬ KnownSlot (engineWorld ck1.en) m)
    (hLitRaw : ∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc →
      ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
      (inductive.literal_has_occ ck3.en.env (Array.to_slice term.NAT_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨true, false⟩ rc) ∧
        (inductive.literal_has_occ ck3.en.env (Array.to_slice term.STRING_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨false, true⟩ rc))
    (hTr : KnownAgrees ck3.en.known ck1.en.known gL ∧ KnownAgrees ck1.en.known ck3.en.known gL ∧
      LitWorld (engineWorld ck3.en) gL (fun _ => False) ∧
      (∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc → ¬ RawHasLit gL rc) ∧
      ∀ k (hk : k < pqs.length), ¬ RawHasLit gL (pqs[k]'hk).2 ∧
        (∀ i, RawFree (pqs[k]'hk).2 i → ∃ j, ∃ hj : j < k, (pqs[j]'(by omega)).1.val = i) ∧
        ∃ ty, ck1.en.locals.val[(pqs[k]'hk).1.val]? = some (ty, none))
    (hCtorMatch : CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
    (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here)
    (hdecSome : B₁.indDecor .here = some dec)
    (hDecOnlyProp : dec.onlyProp = b)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hdecInj : ∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hIndRows : IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val)
    (hCtorRowBind : ∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
      CtorRowBind B₁ dec
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
        ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
        (termCell out.t.scope) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ)
    (hRecrRows : RecrRowsOblig B₁ dec ck1.en.t.scope out.t.scope out.t.u.levels recps.val Pv Mv Miv
      i0.params (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val)
    (hOldResolve : ∀ n dRaw occ, rows n = some dRaw →
      B₁.resolve n = some occ → L₀.B.resolve n = some occ)
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
      ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n →
      W₁.decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hCtorNew : ∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
      (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
      W₁.decl n = some d →
      B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
      ¬ ((staticWorld input.t input.env input.context kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
      ∃ ind np nf, d.kind = .Constructor ind np nf)
    (hNatNew : ∀ n d, g₁.resolve `Nat = some n →
      W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT)))
    (hNatZeroNew : ∀ n d, g₁.resolve `Nat.zero = some n →
      W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t)
    (hNatSuccNew : ∀ n d, g₁.resolve `Nat.succ = some n →
      W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t)
    (hBoolNew : ∀ n d, g₁.resolve `Bool = some n →
      W₁.decl n = some d → d.Safe →
      (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT))
    (hNativeSplit : NativeResultExtension W₁ input kn L₀ ι I B₁)
    (hReflect : ∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
      (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
      {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
      GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
        sSort c hi ls
        (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
      GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
        ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j))
    (hPropNew : NewIndPropProjOblig B₁) :
    let W₀ := staticWorld input.t input.env input.context kn
    let L_ck1 : LogicalWorld :=
      LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
    (∀ g, ck1.gadgets = some g → GadgetsSound L_ck1 g.unary.val g.binary.val) ∧
    InductiveBlockWF L₀.E I ∧
    Entry.SetSupported L₀.E (.inductive I) ∧
    ∃ (hE₁ : EnvWF (L₀.E.snoc (.inductive I))),
      let L₁ : LogicalWorld := LogicalWorld.mk (L₀.ζ.snoc (.inductive ι))
        (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
        (termCell out.t.scope) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁
      WorldAgreesC W₁ g₁ K₁ L₁ ∧
      ∃ st : DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁, L₁⟩,
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre :=
  @generateRows rows input out kn inds ctors decls recursive reflexive res ils i0 ck1 G1 Δ1 ul params pqs
    names levels ds dsMeta ck3 G3 Δ3 shapes ck5 G5 Δ5 b ck7 ck8 Δ7 recps kLike elim selfRec Pv Mv Miv Rs
    Is gL hEI hi0 hIndUnif hCtorUnif hΔ1p hΔ1u hinv1 hlv1 hClean1 hNoFree1 hgI1 hds1 hilsLen hCtorsFilt
    hcerts3 hck3 hX3 hΔ3p hΔ3u hrun1 hE_ck1 hlvls hNamesNd hlw5 hxN13 hxL13 hxL35 hxN1Out hxL1Out hxN3Out
    hxL3Out hb5 hsu hMinLen hDeclOut hCerts hkEq hbt hbf hMetaRows hxNOut hxLOut W₁ hW₁node hW₁src
    hW₁level hW₁decl g₀ g₁ K₀ K₁ L₀ hL₀ hL₀nd hL₀src g_ck1 hnd0 hSubW1 hkm1 hL_ck1 hBlockFoot hRowW1 ι I
    h0 hnsorts hnparams hnlevels hnindices hTotalCtors hEmptyCtors hKLikeMatch hSingleSub hFormerMatch
    hFootFresh hAuthBack hCtorFoot hCtorClosed hNK hLitRaw hTr hCtorMatch ps₁ hnodup₁ u₁ p₁ B₁ dec
    hdecSome hDecOnlyProp hext hdecInj hIndRows hCtorRowBind hRecrRows hOldResolve hResolveSafe
    hResolvesFoot hSpellings hKnown hCtorNew hNatNew hNatZeroNew hNatSuccNew hBoolNew hNativeSplit
    hReflect hPropNew

start_proof generateInner
    {rows : U32 → Option env.Decl} {input out : parse.Input}
    {kn knOut : nbe.Known}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {decls : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {res : U32} {ils : alloc.vec.Vec U32}
    {i0 : inductive.Ind}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {ul : Lvl} {params : alloc.vec.Vec U32}
    {pqs : List (U32 × RawTerm)} {names levels : alloc.vec.Vec U32} {ds dsMeta : List env.Decl}
    {ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {ck5 : check.Checker} {G5 : Ghost} {Δ5 : Ctx} {b : Bool}
    {ck7 ck8 : check.Checker} {Δ7 : Ctx} {recps : alloc.vec.Vec U32} {kLike : Bool} {elim : U32}
    {selfRec : inductive.Recursors} {Pv Mv Miv : List (U32 × RawTerm)}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {gL : LitGate}
    (hEI : EnvOK input.t input.env input.context rows)
    (hi0 : inds.val[0]? = some i0)
    (hIndUnif : ∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = i0.params ∧
      i.d.params.val = i0.d.params.val ∧ i.all.val = inds.val.map (·.d.name))
    (hCtorUnif : ∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = i0.d.params.val ∧
      c.params = i0.params)
    (hΔ1p : Δ1.params = i0.d.params.val) (hΔ1u : Δ1.unsafe_ = false)
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en)
    (hlv1 : LvlEval (arenaCell ck1.en.t.u.levels) res ul)
    (hClean1 : FormerCleanCertificates inds i0 ck1 G1 Δ1 params ul)
    (hNoFree1 : ∀ (s : Fin inds.val.length),
      ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i)
    (hgI1 : GadgetsInv ck1.en.t rows ck1.gadgets)
    (hds1 : List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds)
    (hilsLen : ils.val.length = inds.val.length)
    (hCtorsFilt : ∀ i ∈ inds.val.take ils.val.length,
      i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name))
    (hcerts3 : List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
      CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
        (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
        (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val)
    (hck3 : Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.env.names = ck1.en.env.names ∧
      (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added))
    (hX3 : WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }))
    (hΔ3p : Δ3.params = i0.d.params.val) (hΔ3u : Δ3.unsafe_ = false)
    (hrun1 : OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs)
    (hE_ck1 : EnvOK ck1.en.t ck1.en.env ck1.en.context rows)
    (hlvls : List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val))
    (hNamesNd : (inds.val.map fun i : inductive.Ind => i.d.name).Nodup)
    (hlw5 : LevelArenaWF ck5.en.t.u.levels)
    (hxN13 : TermArenasExtend ck1.en.t.scope ck3.en.t.scope)
    (hxL13 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels)
    (hxL35 : ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels)
    (hxN1Out : TermArenasExtend ck1.en.t.scope out.t.scope)
    (hxL1Out : ArenaExtends ck1.en.t.u.levels out.t.u.levels)
    (hxN3Out : TermArenasExtend ck3.en.t.scope out.t.scope)
    (hxL3Out : ArenaExtends ck3.en.t.u.levels out.t.u.levels)
    (hb5 : b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
      (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
        RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc ∧
        FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs))
    (hsu : selfRec.universes = recps.slice)
    (hMinLen : selfRec.minors.val.length = ctors.val.length)
    (hDeclOut : List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope Pv Mv Miv
      (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
      (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
      decls.val (inds.val.zipIdx 0))
    (hCerts : RecDeclCerts rows ds ck5 ck7 ck8 selfRec out.t.scope out.t.u.levels Δ7 inds.val ctors.val i0
      (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is)
    (hkEq : kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
      ∃ c, ctors.val = [c] ∧ c.fields = 0#usize)
    (hbt : b = true → elim = 0#u32 ∧ recps = i0.d.params)
    (hbf : b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
      recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val)
    (hMetaRows : List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta)
    (hxNOut : TermArenasExtend input.t.scope out.t.scope)
    (hxLOut : ArenaExtends input.t.u.levels out.t.u.levels)
    (hEOut : EnvOK out.t out.env out.context
      (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)))))
    {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC (staticWorld input.t input.env input.context kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = termCell input.t.scope)
    (hL₀src : L₀.srcLevels = arenaCell input.t.u.levels)
    {g_ck1 : GenContextC}
    (hnd0 : i0.d.params.val.Nodup)
    (hSubW1 : WorldSubClosed (engineWorld ck1.en) (engineWorld ck1.en) (fun _ => false))
    (hkm1 : GenKnownMatch (engineWorld ck1.en) g_ck1)
    (hL_ck1 : WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
      (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false))
    (hBlockFoot : ∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
      CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c)
    (hRowW1 : ∀ n row, rows n = some row → (engineWorld ck1.en).decl n = some (declInfo row))
    {ι : IndSig} (I : Inductive L₀.ζ ι)
    (h0 : ι.nnested = 0)
    (hnsorts : ι.nsorts = inds.val.length)
    (hnparams : ι.nparams = i0.params.val)
    (hnlevels : ι.nlevels = i0.d.params.val.length)
    (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val)
    (hTotalCtors : Fin.sum ι.nctors = ctors.val.length)
    (hEmptyCtors : inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0)
    (hKLikeMatch : ∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
      inds.val.length = 1 → ctors.val = [c] →
      ι.nctors ⟨0, h0'⟩ = 1 ∧
        ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val)
    (hSingleSub : ∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
      RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc →
      FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
      (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
      (∀ s c (f : Fin (ι.ctors s c).nfields),
        ((I.ctors s c).ordinary f).level = .zero ∨
          ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
      (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero))
    (hFormerMatch : FormerTelescopeMatch L₀ ι I inds i0 ul ck1 hnd0 hnsorts hnparams hnlevels hnindices)
    (hFootFresh : BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val)
    (hAuthBack : ∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
      (engineWorld ck1.en).authorized m)
    (hCtorFoot : ∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
      CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
        c ∈ inds.val.map (·.d.name))
    (hCtorClosed : ∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc ∧
      rc.maxBound = 0 ∧ rc.freeBound = 0)
    (hNK : ∀ m ∈ inds.val.map (·.d.name), ¬ KnownSlot (engineWorld ck1.en) m)
    (hLitRaw : ∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc →
      ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
      (inductive.literal_has_occ ck3.en.env (Array.to_slice term.NAT_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨true, false⟩ rc) ∧
        (inductive.literal_has_occ ck3.en.env (Array.to_slice term.STRING_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨false, true⟩ rc))
    (hTr : KnownAgrees ck3.en.known ck1.en.known gL ∧ KnownAgrees ck1.en.known ck3.en.known gL ∧
      LitWorld (engineWorld ck3.en) gL (fun _ => False) ∧
      (∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc → ¬ RawHasLit gL rc) ∧
      ∀ k (hk : k < pqs.length), ¬ RawHasLit gL (pqs[k]'hk).2 ∧
        (∀ i, RawFree (pqs[k]'hk).2 i → ∃ j, ∃ hj : j < k, (pqs[j]'(by omega)).1.val = i) ∧
        ∃ ty, ck1.en.locals.val[(pqs[k]'hk).1.val]? = some (ty, none))
    (hCtorMatch : CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
    (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here)
    (hdecSome : B₁.indDecor .here = some dec)
    (hDecOnlyProp : dec.onlyProp = b)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hdecInj : ∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hIndRows : IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val)
    (hCtorRowBind : ∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
      CtorRowBind B₁ dec
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
        ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
        (termCell out.t.scope) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ)
    (hRecrRows : RecrRowsOblig B₁ dec ck1.en.t.scope out.t.scope out.t.u.levels recps.val Pv Mv Miv
      i0.params (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val)
    (hOldResolve : ∀ n dRaw occ, rows n = some dRaw →
      B₁.resolve n = some occ → L₀.B.resolve n = some occ)
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
      ∃ d, (staticWorld out.t out.env out.context knOut).decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint (staticWorld out.t out.env out.context knOut) g₁ K₁ n →
      (staticWorld out.t out.env out.context knOut).decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match (staticWorld out.t out.env out.context knOut).decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch (staticWorld out.t out.env out.context knOut) g₁)
    (hCtorNew : ∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
      (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
      (staticWorld out.t out.env out.context knOut).decl n = some d →
      B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
      ¬ ((staticWorld input.t input.env input.context kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
      ∃ ind np nf, d.kind = .Constructor ind np nf)
    (hNatNew : ∀ n d, g₁.resolve `Nat = some n →
      (staticWorld out.t out.env out.context knOut).decl n = some d → d.Safe →
      (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT)))
    (hNatZeroNew : ∀ n d, g₁.resolve `Nat.zero = some n →
      (staticWorld out.t out.env out.context knOut).decl n = some d → d.Safe →
      (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t)
    (hNatSuccNew : ∀ n d, g₁.resolve `Nat.succ = some n →
      (staticWorld out.t out.env out.context knOut).decl n = some d → d.Safe →
      (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t)
    (hBoolNew : ∀ n d, g₁.resolve `Bool = some n →
      (staticWorld out.t out.env out.context knOut).decl n = some d → d.Safe →
      (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT))
    (hNativeSplit : NativeResultExtension (staticWorld out.t out.env out.context knOut) input kn L₀ ι I B₁)
    (hReflect : ∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
      (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
      {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
      GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
        sSort c hi ls
        (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
      GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
        ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j))
    (hPropNew : NewIndPropProjOblig B₁) :
    let W₀ := staticWorld input.t input.env input.context kn
    let W₁ := staticWorld out.t out.env out.context knOut
    let L_ck1 : LogicalWorld :=
      LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
    (∀ g, ck1.gadgets = some g → GadgetsSound L_ck1 g.unary.val g.binary.val) ∧
    InductiveBlockWF L₀.E I ∧
    Entry.SetSupported L₀.E (.inductive I) ∧
    ∃ (hE₁ : EnvWF (L₀.E.snoc (.inductive I))),
      let L₁ : LogicalWorld := LogicalWorld.mk (L₀.ζ.snoc (.inductive ι))
        (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
        (termCell out.t.scope) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁
      WorldAgreesC W₁ g₁ K₁ L₁ ∧
      ∃ st : DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁, L₁⟩,
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre := by
  revert hEI hi0 hIndUnif hCtorUnif hΔ1p hΔ1u hinv1 hlv1 hClean1 hNoFree1 hgI1 hds1 hilsLen hCtorsFilt
    hcerts3 hck3 hX3 hΔ3p hΔ3u hrun1 hE_ck1 hlvls hNamesNd hlw5 hxN13 hxL13 hxL35 hxN1Out hxL1Out hxN3Out
    hxL3Out hb5 hsu hMinLen hDeclOut hCerts hkEq hbt hbf hMetaRows hxNOut hxLOut hEOut hL₀ hL₀nd hL₀src hSubW1 hkm1 hL_ck1 hBlockFoot hRowW1 hTotalCtors hEmptyCtors hKLikeMatch
    hSingleSub hFormerMatch hFootFresh hAuthBack hCtorFoot hCtorClosed hNK hLitRaw hTr hCtorMatch hdecSome
    hDecOnlyProp hext hdecInj hIndRows hCtorRowBind hRecrRows hOldResolve hResolveSafe hResolvesFoot
    hSpellings hKnown hCtorNew hNatNew hNatZeroNew hNatSuccNew hBoolNew hNativeSplit hReflect hPropNew

finish_proof generateInner := by
  apply inductive_generate_inner_to_metalean_rows (hEI := hEI) (hinv1 := hinv1) (hClean1 := hClean1)
    (W₁ := staticWorld out.t out.env out.context knOut) (hW₁node := fun _ => rfl)
    (hW₁src := fun _ => rfl)
    (hW₁level := fun l u hl => by
      classical
      simp only [staticWorld] at hl
      split at hl
      · rename_i hex; cases Option.some.inj hl
        exact rawUnivEval_of_lvlEval hex.choose_spec
      · cases hl)
    (hW₁decl := fun _ _ hd => staticWorld_decl_of_envOK hEOut hd)
  all_goals assumption

/-- **Coupled Certificate-to-Metalean Bridge (`generate_inner_ok` + `recursor_declarations_ok` →
`InductiveBlockWF` + `EnvWF` + `Entry.SetSupported` + `WorldAgreesC` + `DeclStreamStep`):**
genuinely couples the concrete Rust witnesses (`input`, `out`, `rows`, `rowsFinal`, `inds`,
`ctors`, `recnames`, `decls`, `dsMeta`, `ck1`, `ck3`, `ck5`, `ck7`, `ck8`, `selfRec`) to
`W₀ := staticWorld input.t input.env input.context kn`,
`W₁ := staticWorld out.t out.env out.context knOut`, and `I : Inductive L₀.ζ ι`. -/
theorem inductive_generate_inner_to_metalean
    {rows : U32 → Option env.Decl} {input out : parse.Input}
    {kn knOut : nbe.Known}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {decls : alloc.vec.Vec env.Decl}
    {recursive reflexive : Bool} {res : U32} {ils : alloc.vec.Vec U32}
    {i0 : inductive.Ind}
    {ck1 : check.Checker} {G1 : Ghost} {Δ1 : Ctx} {ul : Lvl} {params : alloc.vec.Vec U32}
    {pqs : List (U32 × RawTerm)} {names levels : alloc.vec.Vec U32} {ds dsMeta : List env.Decl}
    {ck3 : check.Checker} {G3 : Ghost} {Δ3 : Ctx}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {ck5 : check.Checker} {G5 : Ghost} {Δ5 : Ctx} {b : Bool}
    {ck7 ck8 : check.Checker} {Δ7 : Ctx} {recps : alloc.vec.Vec U32} {kLike : Bool} {elim : U32}
    {selfRec : inductive.Recursors} {Pv Mv Miv : List (U32 × RawTerm)}
    {Rs : List (inductive.Ctor × List RawTerm × List (U32 × RawTerm) × List RecDec)}
    {Is : List (List (U32 × RawTerm) × (U32 × RawTerm) × (U32 × RawTerm))} {gL : LitGate}
    (hEI : EnvOK input.t input.env input.context rows)
    (hi0 : inds.val[0]? = some i0)
    (hIndUnif : ∀ i ∈ inds.val, i.d.unsafe_ = i0.d.unsafe_ ∧ i.params = i0.params ∧
      i.d.params.val = i0.d.params.val ∧ i.all.val = inds.val.map (·.d.name))
    (hCtorUnif : ∀ c ∈ ctors.val, c.d.unsafe_ = i0.d.unsafe_ ∧ c.d.params.val = i0.d.params.val ∧
      c.params = i0.params)
    (hΔ1p : Δ1.params = i0.d.params.val) (hΔ1u : Δ1.unsafe_ = false)
    (hinv1 : Inv (engineWorld ck1.en) G1 Δ1 ck1.en)
    (hlv1 : LvlEval (arenaCell ck1.en.t.u.levels) res ul)
    (hClean1 : FormerCleanCertificates inds i0 ck1 G1 Δ1 params ul)
    (hNoFree1 : ∀ (s : Fin inds.val.length),
      ∀ i, ¬ CTermFrees (engineWorld ck1.en).node (inds.val[s.val]'s.isLt).d.ty i)
    (hgI1 : GadgetsInv ck1.en.t rows ck1.gadgets)
    (hds1 : List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds)
    (hilsLen : ils.val.length = inds.val.length)
    (hCtorsFilt : ∀ i ∈ inds.val.take ils.val.length,
      i.ctors.val = (ctors.val.filter fun c => decide (c.induct = i.d.name)).map (·.d.name))
    (hcerts3 : List.Forall₂ (fun x sh => ∃ ck0 : check.Checker, ck0.en.env = ck3.en.env ∧
      CtorCert (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
        (engineWorld ck3.en) G3.locals Δ3 ck0 ck3 x inds.slice
        (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul .Positive sh) ctors.val shapes.val)
    (hck3 : Inv (engineWorld ck3.en) G3 Δ3 ck3.en ∧ OuterOK (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) =>
      Function.update r d.name (some d)) rows) ck3.en ∧ ck3.en.env.names = ck1.en.env.names ∧
      (∃ added, ck3.en.locals.val = ck1.en.locals.val ++ added))
    (hX3 : WorldExtends (engineWorld ck1.en) (engineWorld { ck3.en with known := ck1.en.known }))
    (hΔ3p : Δ3.params = i0.d.params.val) (hΔ3u : Δ3.unsafe_ = false)
    (hrun1 : OpenedRun ck1.en.t.scope ck1.en.locals params.val pqs)
    (hE_ck1 : EnvOK ck1.en.t ck1.en.env ck1.en.context rows)
    (hlvls : List.Forall₂ (LvlEval (arenaCell ck1.en.t.u.levels)) levels.val (paramLevels i0.d.params.val))
    (hNamesNd : (inds.val.map fun i : inductive.Ind => i.d.name).Nodup)
    (hlw5 : LevelArenaWF ck5.en.t.u.levels)
    (hxN13 : TermArenasExtend ck1.en.t.scope ck3.en.t.scope)
    (hxL13 : ArenaExtends ck1.en.t.u.levels ck3.en.t.u.levels)
    (hxL35 : ArenaExtends ck3.en.t.u.levels ck5.en.t.u.levels)
    (hxN1Out : TermArenasExtend ck1.en.t.scope out.t.scope)
    (hxL1Out : ArenaExtends ck1.en.t.u.levels out.t.u.levels)
    (hxN3Out : TermArenasExtend ck3.en.t.scope out.t.scope)
    (hxL3Out : ArenaExtends ck3.en.t.u.levels out.t.u.levels)
    (hb5 : b = false → term.Terms.positive ck3.en.t res = Result.ok true ∨ (inds.val.length = 1 ∧ ctors.val = []) ∨
      (inds.val.length = 1 ∧ ∃ c0 rc, ctors.val = [c0] ∧
        RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc ∧
        FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs))
    (hsu : selfRec.universes = recps.slice)
    (hMinLen : selfRec.minors.val.length = ctors.val.length)
    (hDeclOut : List.Forall₂ (DeclOut selfRec inds.val ck8.en.t.scope Pv Mv Miv
      (Pv.map fun q => RawTerm.free q.1) (Mv.map fun q => RawTerm.free q.1)
      (Miv.map fun q => RawTerm.free q.1) Rs Is i0.params (Slice.len inds.slice) kLike)
      decls.val (inds.val.zipIdx 0))
    (hCerts : RecDeclCerts rows ds ck5 ck7 ck8 selfRec out.t.scope out.t.u.levels Δ7 inds.val ctors.val i0
      (alloc.vec.Vec.deref levels) elim Pv Mv Miv Rs Is)
    (hkEq : kLike = true ↔ inds.val.length = 1 ∧ universe.Terms.level_eq ck5.en.t res 0#u32 = Result.ok true ∧
      ∃ c, ctors.val = [c] ∧ c.fields = 0#usize)
    (hbt : b = true → elim = 0#u32 ∧ recps = i0.d.params)
    (hbf : b = false → ∃ n, arenaCell ck7.en.t.u.levels elim.val = some (level_ast.Univ.Param n) ∧
      recps.val = n :: i0.d.params.val ∧ n ∉ i0.d.params.val)
    (hMetaRows : List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta)
    (hxNOut : TermArenasExtend input.t.scope out.t.scope)
    (hxLOut : ArenaExtends input.t.u.levels out.t.u.levels)
    (hEOut : EnvOK out.t out.env out.context
      (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)))))
    {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop} {L₀ : LogicalWorld}
    (hL₀ : WorldAgreesC (staticWorld input.t input.env input.context kn) g₀ K₀ L₀)
    (hL₀nd : L₀.nodes = termCell input.t.scope)
    (hL₀src : L₀.srcLevels = arenaCell input.t.u.levels)
    {g_ck1 : GenContextC}
    (hnd0 : i0.d.params.val.Nodup)
    (hSubW1 : WorldSubClosed (engineWorld ck1.en) (engineWorld ck1.en) (fun _ => false))
    (hkm1 : GenKnownMatch (engineWorld ck1.en) g_ck1)
    (hL_ck1 : WorldAgreesC (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ)
      (LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false))
    (hBlockFoot : ∀ ind ∈ inds.val, ∀ c, CTermNames (engineWorld ck1.en).node ind.d.ty c →
      CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c)
    (hRowW1 : ∀ n row, rows n = some row → (engineWorld ck1.en).decl n = some (declInfo row))
    {ι : IndSig} (I : Inductive L₀.ζ ι)
    (h0 : ι.nnested = 0)
    (hnsorts : ι.nsorts = inds.val.length)
    (hnparams : ι.nparams = i0.params.val)
    (hnlevels : ι.nlevels = i0.d.params.val.length)
    (hnindices : ∀ s : Fin ι.nsorts, ι.nindices s = (inds.val[s.val]'(hnsorts ▸ s.isLt)).indices.val)
    (hTotalCtors : Fin.sum ι.nctors = ctors.val.length)
    (hEmptyCtors : inds.val.length = 1 → ctors.val = [] → ∀ s : Fin ι.nsorts, ι.nctors s = 0)
    (hKLikeMatch : ∀ (h0' : 0 < ι.nsorts) (c : inductive.Ctor),
      inds.val.length = 1 → ctors.val = [c] →
      ι.nctors ⟨0, h0'⟩ = 1 ∧
        ∀ hc0 : 0 < ι.nctors ⟨0, h0'⟩, ι.allCtorArity (.inl ⟨0, h0'⟩) ⟨0, hc0⟩ = c.fields.val)
    (hSingleSub : ∀ c0 rc, b = false → inds.val.length = 1 → ctors.val = [c0] →
      RawTermDenotes (termCell ck3.en.t.scope) c0.d.ty rc →
      FieldsFixedOrProp (engineWorld ck5.en) G5.locals Δ5 ck5.en rc params.val.length pqs →
      (∀ s : Fin ι.nsorts, ι.nctors s ≤ 1) ∧
      (∀ s c (f : Fin (ι.ctors s c).nfields),
        ((I.ctors s c).ordinary f).level = .zero ∨
          ∃ i, ((I.ctors s c).targetIndices i).isVar = some (ι.nparams + f.val)) ∧
      (∀ s c (_ : Fin (ι.ctors s c).nrecFields), I.level = .zero))
    (hFormerMatch : FormerTelescopeMatch L₀ ι I inds i0 ul ck1 hnd0 hnsorts hnparams hnlevels hnindices)
    (hFootFresh : BlockNamesFresh (engineWorld ck1.en) (fun c => ∃ occ, L₀.B.resolve c = some occ) inds.val)
    (hAuthBack : ∀ m occ, L₀.B.resolve m = some occ → (engineWorld ck3.en).authorized m →
      (engineWorld ck1.en).authorized m)
    (hCtorFoot : ∀ ct ∈ ctors.val, ∀ c, CTermNames (engineWorld ck3.en).node ct.d.ty c →
      CFootprint (engineWorld ck1.en) g_ck1 (fun c => ∃ occ, L₀.B.resolve c = some occ) c ∨
        c ∈ inds.val.map (·.d.name))
    (hCtorClosed : ∀ ct ∈ ctors.val, ∃ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc ∧
      rc.maxBound = 0 ∧ rc.freeBound = 0)
    (hNK : ∀ m ∈ inds.val.map (·.d.name), ¬ KnownSlot (engineWorld ck1.en) m)
    (hLitRaw : ∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc →
      ∀ nm : alloc.vec.Vec U32, nm.val = inds.val.map (·.d.name) →
      (inductive.literal_has_occ ck3.en.env (Array.to_slice term.NAT_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨true, false⟩ rc) ∧
        (inductive.literal_has_occ ck3.en.env (Array.to_slice term.STRING_LITERAL_NAMES)
          (alloc.vec.Vec.deref nm) = Result.ok true → ¬ RawHasLit ⟨false, true⟩ rc))
    (hTr : KnownAgrees ck3.en.known ck1.en.known gL ∧ KnownAgrees ck1.en.known ck3.en.known gL ∧
      LitWorld (engineWorld ck3.en) gL (fun _ => False) ∧
      (∀ ct ∈ ctors.val, ∀ rc, RawTermDenotes (termCell ck3.en.t.scope) ct.d.ty rc → ¬ RawHasLit gL rc) ∧
      ∀ k (hk : k < pqs.length), ¬ RawHasLit gL (pqs[k]'hk).2 ∧
        (∀ i, RawFree (pqs[k]'hk).2 i → ∃ j, ∃ hj : j < k, (pqs[j]'(by omega)).1.val = i) ∧
        ∃ ty, ck1.en.locals.val[(pqs[k]'hk).1.val]? = some (ty, none))
    (hCtorMatch : CtorsOrdMatch L₀.B ck3 G3.locals Δ3 i0.d.params.val hnd0 I hnlevels i0.params.val ctors.val shapes.val (inds.val.map fun i : inductive.Ind => i.d.name) h0 levels.val (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows) i0.params (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul inds.slice)
    (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
    (B₁ : BindingTable (L₀.E.snoc (.inductive I)) L₀.pre.step)
    (dec : IndBlockDecor (L₀.E.snoc (.inductive I)) .here)
    (hdecSome : B₁.indDecor .here = some dec)
    (hDecOnlyProp : dec.onlyProp = b)
    (hext : BindingTableExtends L₀.B B₁ (.step .refl))
    (hdecInj : ∀ {ι' : IndSig} (η : Head L₀.ζ (.inductive ι'))
      (dec₁ : IndBlockDecor (L₀.E.snoc (.inductive I)) (η.map (.step .refl))),
      B₁.indDecor (η.map (.step .refl)) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
    (hIndRows : IndRowsOblig B₁ dec recursive inds.val hnsorts ctors.val)
    (hCtorRowBind : ∀ (j : Nat) (hj : j < ctors.val.length) (occ : Occurrence),
      CtorRowBind B₁ dec
        (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows)
        ck3 G3 Δ3 inds.slice (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels) ul
        (termCell out.t.scope) i0.d.params.val hnd0 hnlevels (ctors.val[j]'hj) occ)
    (hRecrRows : RecrRowsOblig B₁ dec ck1.en.t.scope out.t.scope out.t.u.levels recps.val Pv Mv Miv
      i0.params (Slice.len inds.slice) (Slice.len selfRec.minors) kLike inds.val hnsorts ctors.val decls.val)
    (hOldResolve : ∀ n dRaw occ, rows n = some dRaw →
      B₁.resolve n = some occ → L₀.B.resolve n = some occ)
    (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
      ∃ d, (staticWorld out.t out.env out.context knOut).decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint (staticWorld out.t out.env out.context knOut) g₁ K₁ n →
      (staticWorld out.t out.env out.context knOut).decl n = some d → d.Safe →
      ∃ occ, B₁.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => B₁.support sp = none
      | some n =>
        match (staticWorld out.t out.env out.context knOut).decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
          else B₁.support sp = none
        | none => B₁.support sp = none)
    (hKnown : GenKnownMatch (staticWorld out.t out.env out.context knOut) g₁)
    (hCtorNew : ∀ n d occ {ι'} (η : Head (L₀.ζ.snoc (.inductive ι)) (.inductive ι'))
      (sSort : Fin ι'.nsorts) (c : Fin (ι'.nctors sSort)),
      (staticWorld out.t out.env out.context knOut).decl n = some d →
      B₁.resolve n = some occ → B₁.coord occ = some (.ctor η sSort c) →
      ¬ ((staticWorld input.t input.env input.context kn).decl n = some d ∧ L₀.B.resolve n = some occ) →
      ∃ ind np nf, d.kind = .Constructor ind np nf)
    (hNatNew : ∀ n d, g₁.resolve `Nat = some n →
      (staticWorld out.t out.env out.context knOut).decl n = some d → d.Safe →
      (g₀.resolve `Nat = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ natT : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
          litN (L₀.E.snoc (.inductive I)) B₁ k = some t ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ t : natT)))
    (hNatZeroNew : ∀ n d, g₁.resolve `Nat.zero = some n →
      (staticWorld out.t out.env out.context knOut).decl n = some d → d.Safe →
      (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat.zero List.nil = some t)
    (hNatSuccNew : ∀ n d, g₁.resolve `Nat.succ = some n →
      (staticWorld out.t out.env out.context knOut).decl n = some d → d.Safe →
      (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Nat.succ List.nil = some t)
    (hBoolNew : ∀ n d, g₁.resolve `Bool = some n →
      (staticWorld out.t out.env out.context knOut).decl n = some d → d.Safe →
      (g₀.resolve `Bool = some n ∧ ∃ d₀, (staticWorld input.t input.env input.context kn).decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ boolT bt bf : Expr (L₀.ζ.snoc (.inductive ι)) 0 0,
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool List.nil = some boolT ∧
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool.true List.nil = some bt ∧
        litC (L₀.E.snoc (.inductive I)) B₁ `Bool.false List.nil = some bf ∧
        ((L₀.E.snoc (.inductive I))[.nil] ⊢ bt : boolT) ∧ ((L₀.E.snoc (.inductive I))[.nil] ⊢ bf : boolT))
    (hNativeSplit : NativeResultExtension (staticWorld out.t out.env out.context knOut) input kn L₀ ι I B₁)
    (hReflect : ∀ {ι' : IndSig} (η₀ : Head L₀.ζ (.inductive ι')) (sSort : Fin ι'.nsorts)
      (c : Fin (ι'.nctors sSort)) (hi : IsEmpty (Fin (ι'.nindices sSort)))
      {ℓ : Nat} (ls : Fin ι'.nlevels → Level ℓ) (j : Fin (ι'.ctors sSort c).nfields),
      GenericProjOK (L₀.E.snoc (.inductive I)) (η₀.map (.step .refl)) (Head.here.map (L₀.pre.step (entry := .inductive I)).sigs)
        sSort c hi ls
        (((((L₀.E.snoc (.inductive I)).get (η₀.map (.step .refl))).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
      GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
        ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j))
    (hPropNew : NewIndPropProjOblig B₁) :
    let W₀ := staticWorld input.t input.env input.context kn
    let W₁ := staticWorld out.t out.env out.context knOut
    let L_ck1 : LogicalWorld :=
      LogicalWorld.mk L₀.ζ L₀.E L₀.hE L₀.pre L₀.B
        (termCell ck1.en.t.scope) (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0 false false
    (∀ g, ck1.gadgets = some g → GadgetsSound L_ck1 g.unary.val g.binary.val) ∧
    InductiveBlockWF L₀.E I ∧
    Entry.SetSupported L₀.E (.inductive I) ∧
    ∃ (hE₁ : EnvWF (L₀.E.snoc (.inductive I))),
      let L₁ : LogicalWorld := LogicalWorld.mk (L₀.ζ.snoc (.inductive ι))
        (L₀.E.snoc (.inductive I)) hE₁ L₀.pre.step B₁
        (termCell out.t.scope) (arenaCell out.t.u.levels) ps₁ hnodup₁ u₁ p₁
      WorldAgreesC W₁ g₁ K₁ L₁ ∧
      ∃ st : DeclStreamStep ⟨W₀, g₀, K₀, L₀⟩ ⟨W₁, g₁, K₁, L₁⟩,
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre :=
  @generateInner rows input out kn knOut inds ctors decls recursive reflexive res ils i0 ck1 G1 Δ1 ul
    params pqs names levels ds dsMeta ck3 G3 Δ3 shapes ck5 G5 Δ5 b ck7 ck8 Δ7 recps kLike elim selfRec Pv
    Mv Miv Rs Is gL hEI hi0 hIndUnif hCtorUnif hΔ1p hΔ1u hinv1 hlv1 hClean1 hNoFree1 hgI1 hds1 hilsLen
    hCtorsFilt hcerts3 hck3 hX3 hΔ3p hΔ3u hrun1 hE_ck1 hlvls hNamesNd hlw5 hxN13 hxL13 hxL35 hxN1Out
    hxL1Out hxN3Out hxL3Out hb5 hsu hMinLen hDeclOut hCerts hkEq hbt hbf hMetaRows hxNOut hxLOut hEOut g₀
    g₁ K₀ K₁ L₀ hL₀ hL₀nd hL₀src g_ck1 hnd0 hSubW1 hkm1 hL_ck1 hBlockFoot hRowW1 ι I h0 hnsorts hnparams
    hnlevels hnindices hTotalCtors hEmptyCtors hKLikeMatch hSingleSub hFormerMatch hFootFresh hAuthBack
    hCtorFoot hCtorClosed hNK hLitRaw hTr hCtorMatch ps₁ hnodup₁ u₁ p₁ B₁ dec hdecSome hDecOnlyProp hext
    hdecInj hIndRows hCtorRowBind hRecrRows hOldResolve hResolveSafe hResolvesFoot hSpellings hKnown
    hCtorNew hNatNew hNatZeroNew hNatSuccNew hBoolNew hNativeSplit hReflect hPropNew


end Layered.Check
