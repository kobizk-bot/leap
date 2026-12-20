import Layered.Nbe.LitInfer
import Layered.Check.InductiveSoundness
import Layered.Check.RenameCtx
import Layered.Check.QuoteMotive
import Layered.Check.Ctors
import Layered.Check.RecursorRule
import Layered.Check.EnvGrow
import Layered.Check.Continuing
import Layered.Check.SuppliedRows
import Layered.Check.FootprintClosure
import Layered.Nbe.NbeSoundness
import Layered.Nbe.Sound.NatOpEquations
import LeapRefinement.EndStatement.Realizes
import SessionTheory.HeadsMap
import SessionTheory.Lift
import Layered.Nbe.NodeBridge

/-!
# Physical-to-Logical Inductive Bridge (`InductiveBridge`)

Connects the outer physical checker certificates (`Layered.Check.TypeFormers`,
`Layered.Check.Ctors`, `Layered.Check.Positive`, `Layered.Check.Unannotate`,
`Layered.Check.RecursorRule`) through `Layered.Check.Stage1Bridge`, `Layered.Check.FamAxBridge`,
and `Layered.Check.InductiveSoundness` to `Metalean` inductive block admission and post-admission
`WorldAgreesC` extension:

1. **`RawTerm` ↔ `CleanTerm` / `Avoids` / `ExprDenotes` / `ExprProjTeleOK` / `Unannotates`:**
   - `cleanTerm_of_noOcc_noFreeIn`: translates `HasOcc` (`¬ Occ`) + `Independent` (`¬ FreeIn`)
     directly into `Stage1Bridge.CleanTerm`.
   - `avoids_of_maxBound`: connects `RawTerm.maxBound` to `Nbe.Avoids`.
   - `exprDenotes_rawTerm_eq`, `exprDenotes_substOne_free`, `exprDenotes_close_free`,
     `exprDenotes_closeStack`, `exprDenotes_bindRaw_stack`, `exprDenotes_bindRaw_closed_cont`,
     `exprDenotes_bindRaw_closed`: syntactic identity of `ExprDenotes` + `ExprProjTeleOK` under
     opening (`.Bound ↦ .Free`) and closing (`.Free ↦ .Bound`, `bindRaw`).
   - `GadgetsSound`, `unary_gadget_beta`, `binary_gadget_beta`, `unannotates_defeq`: proves
     stripping canonical unary/binary type annotations (`outParam`, `semiOutParam`, `optParam`,
     `autoParam`) preserves `Metalean.Defeq`.
2. **Active-Prefix `LocalTable` Strengthening & `TeleSteps` / `FormerCert` → `E₀` `TeleWF`:**
   - `varTele`, `filterMaskLocalTable`, `localTableSubClosed_of_filterMask`, `worldSubClosed_refl`,
     `localsOK_filterMask_of_partialOK`, `binderLocal_of_open_eval`: strengthens active-prefix
     `LocalTable`s for `Stage1Bridge.whnfCert_strengthen_stage1` / `replays_strengthen_stage1`
     while threading `LocalsPartialOK` per opened binder.
   - `TeleStepsClean`, `FormerCertClean`, `teleSteps_to_teleWF`, `formerCert_to_teleWF`: turns clean type-former telescope walks and certificates into
     `Metalean.TeleWF E₀` with closed `TypeEq` to `Δ.pi (.sort lv)` and full per-binder
     `(φ_k, ρ_k, ExprDenotes)` correspondence for mutual parameters and `CtorCert`.
3. **Constructor / Positivity Bridges (`PosWalk` / `CtorTele` / `FieldCert`):**
   - `levelOK_of_fieldCert`, `teleWF_ctxEquiv_transport`, `paramCert_to_typeEq`,
     `ctxEquiv_of_pointwise_typeEq`, `ctxEquiv_of_pointwise_typeEq_left`, `exposeStep_defeq`,
     `posWalk_to_recField`, `ctorTele_to_fields`.
4. **General `Env.Prefix` Step-Lifting & `WorldAgreesC` Step Extensions:**
   - `BindingTableExtends`, `denoteCoord_map_env`, `exprDenotes_map_env`, `exprProjTeleOK_map_env`,
     `rowReadsAsC_lift_step`, `reservedBuiltins_lift_step`, `nativeSound_lift_step`,
   - `ctorCoordKind_lift_step`, `propProjMotiveOK_lift_step`, `worldAgrees_extend_step`,
     `worldAgrees_extend_step_lifted`, `publicRule_iota_sound_primary`,
     `publicRule_iota_sound_aux`, and `rowReadsAsC_new_*`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Metalean.Checker.Value
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext ExprDenotes liftFree
    denoteCoord litC litN litL litS fixedSpellings arenaCell termCell UnivDenotes
    publicRuleRedexCtx publicRuleRedexRet publicRuleRedexPiType publicRuleSaturatedRedex
    recrHeadSpecWithPerm)
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv SubstEquiv ctxEquiv_refl ctxEquiv_toRight ctxEquiv_toLeft typeEq_ctxEquiv_toLeft)

namespace Layered.Check

/-! ### 1. `RawTerm` ↔ `CleanTerm` / `Avoids` / `ExprDenotes` / `Unannotates` Bridges -/

/-- No constant/projection owner from `names` occurs in `e` (`CTermNames`) when `¬ Occ` holds. -/
theorem ctermNames_not_mem_of_noOcc {nodes : Nat → Option expr_ast.Node}
    {names : List U32} {natOcc strOcc : Prop} {e : U32} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) (hno : ¬ Occ names natOcc strOcc r) :
    ∀ c, CTermNames (fun u => nodes u.val) e c → c ∉ names := by
  intro c hc
  induction hc generalizing r with
  | const h1 =>
    cases hr <;> simp_all
    intro hm; exact hno (.const hm)
  | projOwner h1 =>
    cases hr <;> simp_all
    intro hm; exact hno (.projOwner hm)
  | projRecv h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.projS ho))
  | appL h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.appF ho))
  | appR h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.appA ho))
  | lamDom h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.lamT ho))
  | lamBody h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.lamB ho))
  | piDom h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.piT ho))
  | piBody h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.piB ho))
  | letTy h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.letT ho))
  | letVal h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.letV ho))
  | letBody h1 _ ih =>
    cases hr <;> simp_all
    exact ih ‹_› (fun ho => hno (.letB ho))

/-- No string literal occurs in `e` (`CTermHasStr`) when `strOcc` holds and `¬ Occ`. -/
theorem not_ctermHasStr_of_noOcc {nodes : Nat → Option expr_ast.Node}
    {names : List U32} {natOcc strOcc : Prop} {e : U32} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) (hno : ¬ Occ names natOcc strOcc r) (hstr : strOcc) :
    ¬ CTermHasStr (fun u => nodes u.val) e := by
  intro hs
  induction hs generalizing r with
  | str h1 =>
    cases hr with
    | strLit h2 => exact hno (.strLit hstr)
    | _ => simp_all
  | projRecv h1 _ ih =>
    cases hr with
    | proj h2 h => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.projS ho))
    | _ => simp_all
  | appL h1 _ ih =>
    cases hr with
    | app h2 h _ => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.appF ho))
    | _ => simp_all
  | appR h1 _ ih =>
    cases hr with
    | app h2 _ h => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.appA ho))
    | _ => simp_all
  | lamDom h1 _ ih =>
    cases hr with
    | lam h2 h _ => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.lamT ho))
    | _ => simp_all
  | lamBody h1 _ ih =>
    cases hr with
    | lam h2 _ h => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.lamB ho))
    | _ => simp_all
  | piDom h1 _ ih =>
    cases hr with
    | pi h2 h _ => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.piT ho))
    | _ => simp_all
  | piBody h1 _ ih =>
    cases hr with
    | pi h2 _ h => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.piB ho))
    | _ => simp_all
  | letTy h1 _ ih =>
    cases hr with
    | letE h2 h _ _ => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.letT ho))
    | _ => simp_all
  | letVal h1 _ ih =>
    cases hr with
    | letE h2 _ h _ => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.letV ho))
    | _ => simp_all
  | letBody h1 _ ih =>
    cases hr with
    | letE h2 _ _ h => rw [h1] at h2; cases h2; exact ih h (fun ho => hno (.letB ho))
    | _ => simp_all

/-- Every `CTermFrees` index in `e` corresponds to a `FreeIn` occurrence in its `RawTerm`. -/
theorem freeIn_of_ctermFrees {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm} {i : Nat}
    (hr : RawTermDenotes nodes e r) (hf : CTermFrees (fun u => nodes u.val) e i) :
    ∃ j : U32, j.val = i ∧ FreeIn j r := by
  induction hf generalizing r with
  | free h1 =>
    cases hr with
    | free h2 => rw [h1] at h2; cases h2; exact ⟨_, rfl, rfl⟩
    | _ => simp_all
  | projRecv h1 _ ih =>
    cases hr with
    | proj h2 h => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, hfr⟩
    | _ => simp_all
  | appL h1 _ ih =>
    cases hr with
    | app h2 h _ => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inl hfr⟩
    | _ => simp_all
  | appR h1 _ ih =>
    cases hr with
    | app h2 _ h => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inr hfr⟩
    | _ => simp_all
  | lamDom h1 _ ih =>
    cases hr with
    | lam h2 h _ => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inl hfr⟩
    | _ => simp_all
  | lamBody h1 _ ih =>
    cases hr with
    | lam h2 _ h => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inr hfr⟩
    | _ => simp_all
  | piDom h1 _ ih =>
    cases hr with
    | pi h2 h _ => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inl hfr⟩
    | _ => simp_all
  | piBody h1 _ ih =>
    cases hr with
    | pi h2 _ h => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inr hfr⟩
    | _ => simp_all
  | letTy h1 _ ih =>
    cases hr with
    | letE h2 h _ _ => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inl hfr⟩
    | _ => simp_all
  | letVal h1 _ ih =>
    cases hr with
    | letE h2 _ h _ => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inr (.inl hfr)⟩
    | _ => simp_all
  | letBody h1 _ ih =>
    cases hr with
    | letE h2 _ _ h => rw [h1] at h2; cases h2; obtain ⟨j, hj, hfr⟩ := ih h; exact ⟨j, hj, .inr (.inr hfr)⟩
    | _ => simp_all

/-- Direct bridge from `HasOcc` (`¬ Occ`) and `Independent` (`¬ FreeIn`) to
`Stage1Bridge.CleanTerm`. -/
theorem cleanTerm_of_noOcc_noFreeIn {W₀ : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {nodes : Nat → Option expr_ast.Node} (hnd : ∀ u : U32, W₀.node u = nodes u.val)
    {names : List U32} (hS : ∀ c, S_new c = true → c ∈ names)
    {natOcc strOcc : Prop} (hStrSafe : ¬ strOcc → StringKnownClean W₀ S_new)
    {e : U32} {r : RawTerm} (hr : RawTermDenotes nodes e r)
    (hno : ¬ Occ names natOcc strOcc r)
    (hfree : ∀ j : U32, FreeIn j r → F_ok j.val) :
    CleanTerm W₀ S_new F_ok e := by
  have hfn : W₀.node = fun u => nodes u.val := funext hnd
  rw [CleanTerm, hfn]
  refine ⟨fun c hc => ?_, fun i hi => ?_, fun hstr => ?_⟩
  · cases hsc : S_new c with
    | false => rfl
    | true => exact (ctermNames_not_mem_of_noOcc hr hno c hc (hS c hsc)).elim
  · obtain ⟨j, rfl, hfr⟩ := freeIn_of_ctermFrees hr hi
    exact hfree j hfr
  · by_cases hs : strOcc
    · exact (not_ctermHasStr_of_noOcc hr hno hs hstr).elim
    · exact hStrSafe hs

/-- A `RawTerm` with `r.maxBound ≤ d` satisfies `Avoids W e i` for every `i ≥ d`. -/
theorem avoids_of_maxBound {W : World} {nodes : Nat → Option expr_ast.Node}
    (hnd : ∀ u : U32, W.node u = nodes u.val) {e : U32} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) :
    ∀ {d i : Nat}, r.maxBound ≤ d → d ≤ i → Avoids W e i := by
  induction hr with
  | bound hc =>
    intro d i hmb hle
    exact .bound (by rw [hnd]; exact hc) (by simp only [RawTerm.maxBound] at hmb; omega)
  | free hc => intro _ _ _ _; exact .free (by rw [hnd]; exact hc)
  | sort hc => intro _ _ _ _; exact .sort (by rw [hnd]; exact hc)
  | const hc => intro _ _ _ _; exact .const (by rw [hnd]; exact hc)
  | natLit hc => intro _ _ _ _; exact .nat (by rw [hnd]; exact hc)
  | strLit hc => intro _ _ _ _; exact .str (by rw [hnd]; exact hc)
  | app hc _ _ ihf iha =>
    intro d i hmb hle
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    exact .app (by rw [hnd]; exact hc) (ihf hmb.1 hle) (iha hmb.2 hle)
  | lam hc _ _ iht ihb =>
    intro d i hmb hle
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    exact .lam (by rw [hnd]; exact hc) (iht hmb.1 hle) (ihb (d := d + 1) (by omega) (by omega))
  | pi hc _ _ iht ihb =>
    intro d i hmb hle
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    exact .pi (by rw [hnd]; exact hc) (iht hmb.1 hle) (ihb (d := d + 1) (by omega) (by omega))
  | letE hc _ _ _ iht ihv ihb =>
    intro d i hmb hle
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    exact .letE (by rw [hnd]; exact hc) (iht hmb.1 hle) (ihv hmb.2.1 hle)
      (ihb (d := d + 1) (by omega) (by omega))
  | proj hc _ ihs =>
    intro d i hmb hle
    exact .proj (by rw [hnd]; exact hc) (ihs hmb hle)

/-- Converse: if `Avoids W e i` holds for all `i ≥ d`, then `r.maxBound ≤ d`. -/
theorem maxBound_le_of_avoids {W : World} {nodes : Nat → Option expr_ast.Node}
    (hnd : ∀ u : U32, W.node u = nodes u.val) {e : U32} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) :
    ∀ {d : Nat}, (∀ i, d ≤ i → Avoids W e i) → r.maxBound ≤ d := by
  induction hr with
  | bound hc =>
    rename_i e idx
    intro d hav
    by_contra hlt
    have hge : d ≤ idx.val := by simp only [RawTerm.maxBound] at hlt; omega
    have h1 := hav idx.val hge
    cases h1 with
    | bound h1 hne =>
      rw [hnd] at h1; rw [hc] at h1; cases h1; exact hne rfl
    | _ => rw [hnd] at *; simp_all
  | free _ | sort _ | const _ | natLit _ | strLit _ =>
    intro _ _; exact Nat.zero_le _
  | app hc _ _ ihf iha =>
    intro d hav
    simp only [RawTerm.maxBound, Nat.max_le]
    refine ⟨ihf (fun i hi => ?_), iha (fun i hi => ?_)⟩
    · cases hav i hi with
      | app h1 hf _ => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hf
      | _ => rw [hnd] at *; simp_all
    · cases hav i hi with
      | app h1 _ ha => rw [hnd] at h1; rw [hc] at h1; cases h1; exact ha
      | _ => rw [hnd] at *; simp_all
  | lam hc _ _ iht ihb =>
    intro d hav
    simp only [RawTerm.maxBound, Nat.max_le]
    refine ⟨iht (fun i hi => ?_), ?_⟩
    · cases hav i hi with
      | lam h1 ht _ => rw [hnd] at h1; rw [hc] at h1; cases h1; exact ht
      | _ => rw [hnd] at *; simp_all
    · have hb := ihb (d := d + 1) (fun i hi => by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        cases hav j (by omega) with
        | lam h1 _ hb => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hb
        | _ => rw [hnd] at *; simp_all)
      omega
  | pi hc _ _ iht ihb =>
    intro d hav
    simp only [RawTerm.maxBound, Nat.max_le]
    refine ⟨iht (fun i hi => ?_), ?_⟩
    · cases hav i hi with
      | pi h1 ht _ => rw [hnd] at h1; rw [hc] at h1; cases h1; exact ht
      | _ => rw [hnd] at *; simp_all
    · have hb := ihb (d := d + 1) (fun i hi => by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        cases hav j (by omega) with
        | pi h1 _ hb => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hb
        | _ => rw [hnd] at *; simp_all)
      omega
  | letE hc _ _ _ iht ihv ihb =>
    intro d hav
    simp only [RawTerm.maxBound, Nat.max_le]
    refine ⟨iht (fun i hi => ?_), ihv (fun i hi => ?_), ?_⟩
    · cases hav i hi with
      | letE h1 ht _ _ => rw [hnd] at h1; rw [hc] at h1; cases h1; exact ht
      | _ => rw [hnd] at *; simp_all
    · cases hav i hi with
      | letE h1 _ hv _ => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hv
      | _ => rw [hnd] at *; simp_all
    · have hb := ihb (d := d + 1) (fun i hi => by
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        cases hav j (by omega) with
        | letE h1 _ _ hb => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hb
        | _ => rw [hnd] at *; simp_all)
      omega
  | proj hc _ ihs =>
    intro d hav
    exact ihs (fun i hi => by
      cases hav i hi with
      | proj h1 hs => rw [hnd] at h1; rw [hc] at h1; cases h1; exact hs
      | _ => rw [hnd] at *; simp_all)

/-! #### Exact `ExprDenotes` & `ExprProjTeleOK` Invariance under RawTerm Equality, Opening, and Closing -/

theorem rtd_bound_inv {nodes : Nat → Option expr_ast.Node} {e : U32} {k : Nat}
    (h : RawTermDenotes nodes e (.bound k)) :
    ∃ idx : U32, nodes e.val = some (.Bound idx) ∧ idx.val = k := by
  generalize hr : RawTerm.bound k = r at h
  cases h with
  | bound hc => cases hr; exact ⟨_, hc, rfl⟩
  | _ => cases hr

theorem rtd_const_inv {nodes : Nat → Option expr_ast.Node} {e nm : U32} {ls : List U32}
    (h : RawTermDenotes nodes e (.const nm ls)) :
    ∃ us, nodes e.val = some (.Const nm us) ∧ Leap.EndStatement.UniverseArgs.toList us = ls := by
  generalize hr : RawTerm.const nm ls = r at h
  cases h with
  | const hc => cases hr; exact ⟨_, hc, rfl⟩
  | _ => cases hr

theorem rtd_natLit_inv {nodes : Nat → Option expr_ast.Node} {e : U32} {k : Nat}
    (h : RawTermDenotes nodes e (.natLit k)) :
    ∃ n, nodes e.val = some (.Nat n) ∧ n.val = k := by
  generalize hr : RawTerm.natLit k = r at h
  cases h with
  | natLit hc => cases hr; exact ⟨_, hc, rfl⟩
  | _ => cases hr

/-- Two handles denoting the exact same `RawTerm` share the exact same `ExprDenotes` and
`ExprProjTeleOK` derivations. -/
theorem exprDenotes_rawTerm_eq {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {m k' : Nat} {Ξ' : Leap.EndStatement.LocalContext ζ ps.length k' m} {φ' : U32 → Option (Var k')}
    {r0 : RawTerm} {x y : U32} {X : Expr ζ ps.length k'}
    (hx : RawTermDenotes nodes x r0) (hy : RawTermDenotes nodes y r0)
    (hdx : ExprDenotes E K B nodes levels ps hnodup Ξ' φ' x X)
    (hpx : ExprProjTeleOK E B nodes x X) :
    ExprDenotes E K B nodes levels ps hnodup Ξ' φ' y X ∧
    ExprProjTeleOK E B nodes y X := by
  induction hdx generalizing r0 y with
  | @bound n m Ξ φ e idx hlt hc =>
    cases hx with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv hy
      have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
      subst hidx
      exact ⟨.bound hlt hc2, .bound hc2⟩
    | _ => simp_all
  | free hc hfv =>
    cases hx with
    | free hc' =>
      rw [hc] at hc'; cases hc'
      cases hy with | free hc2 => exact ⟨.free hc2 hfv, .free hc2⟩
    | _ => simp_all
  | sort hc hu =>
    cases hx with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      cases hy with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | _ => simp_all
  | const hc hres hco hls hdt =>
    cases hx with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv hy
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | _ => simp_all
  | app hc _ _ ihf iha =>
    cases hx with
    | app hc' hxf hxa =>
      rw [hc] at hc'; cases hc'
      cases hpx with
      | app hcp hpf hpa =>
        rw [hc] at hcp; cases hcp
        cases hy with | app hc2 hyf hya =>
        obtain ⟨df, pf⟩ := ihf hxf hyf hpf
        obtain ⟨da, pa⟩ := iha hxa hya hpa
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | _ => simp_all
    | _ => simp_all
  | lam hc _ _ iht ihb =>
    cases hx with
    | lam hc' hxt hxb =>
      rw [hc] at hc'; cases hc'
      cases hpx with
      | lam hcp hpt' hpb =>
        rw [hc] at hcp; cases hcp
        cases hy with | lam hc2 hyt hyb =>
        obtain ⟨dt, pt⟩ := iht hxt hyt hpt'
        obtain ⟨db, pb⟩ := ihb hxb hyb hpb
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | pi hc _ _ iht ihb =>
    cases hx with
    | pi hc' hxt hxb =>
      rw [hc] at hc'; cases hc'
      cases hpx with
      | pi hcp hpt' hpb =>
        rw [hc] at hcp; cases hcp
        cases hy with | pi hc2 hyt hyb =>
        obtain ⟨dt, pt⟩ := iht hxt hyt hpt'
        obtain ⟨db, pb⟩ := ihb hxb hyb hpb
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | letE hc _ _ _ iht ihv ihb =>
    cases hx with
    | letE hc' hxt hxv hxb =>
      rw [hc] at hc'; cases hc'
      cases hpx with
      | letE hcp hpt' hpv hpb =>
        rw [hc] at hcp; cases hcp
        cases hy with | letE hc2 hyt hyv hyb =>
        obtain ⟨dt, pt⟩ := iht hxt hyt hpt'
        obtain ⟨dv, pv⟩ := ihv hxv hyv hpv
        obtain ⟨db, pb⟩ := ihb hxb hyb hpb
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | _ => simp_all
    | _ => simp_all
  | natLit hc hlit =>
    cases hx with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv hy
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | _ => simp_all
  | strLit hc hlit =>
    cases hx with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      cases hy with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | _ => simp_all
  | proj hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    cases hx with
    | proj hc' hxs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hps, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpx
      cases hy with | proj hc2 hys =>
      obtain ⟨ds, ps'⟩ := ihs hxs hys hps
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all

/-- Extend a free-variable map `φ : U32 → Option (Var n)` by binding `xi` to the newest variable
slot `⟨n, _⟩` (while lifting all existing entries via `Fin.castSucc`). -/
def extendFree {n : Nat} (φ : U32 → Option (Var n)) (xi : U32) : U32 → Option (Var (n + 1)) :=
  fun fv => if fv = xi then some ⟨n, Nat.lt_succ_self n⟩ else liftFree φ fv

/-- Iterate `liftFree` `d` times. -/
def liftFreeN : {n : Nat} → (d : Nat) → (U32 → Option (Var n)) → (U32 → Option (Var (n + d)))
  | _, 0, φ => φ
  | _, d + 1, φ => liftFree (liftFreeN d φ)

theorem liftFreeN_apply {n : Nat} (d : Nat) (φ : U32 → Option (Var n)) (fv : U32) :
    liftFreeN d φ fv = (φ fv).map (fun v => ⟨v.val, by omega⟩) := by
  induction d with
  | zero =>
    simp only [liftFreeN]
    cases h : φ fv <;> simp
  | succ d ih =>
    simp only [liftFreeN, liftFree, ih, Option.map_map]
    cases h : φ fv <;> simp

/-- Variable-only `LocalTele` built directly from a `Metalean.Ctx ζ ℓ 0 n`. -/
def varTele {ζ : Sigs} {ℓ : Nat} : {n : Nat} → Metalean.Ctx ζ ℓ 0 n → Leap.EndStatement.LocalContext ζ ℓ n n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => (varTele Γ).snocVar A

theorem varTele_letSubst {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n), (varTele Γ).letSubst = Subst.id
  | 0, .nil => by funext v; exact v.elim0
  | _ + 1, .snoc Γ A => by
    simp only [varTele, LocalContext.letSubst, varTele_letSubst Γ, Subst.lift_id]

theorem varTele_toCtx {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n), (varTele Γ).toCtx = Γ
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
    simp only [varTele, LocalContext.toCtx, varTele_toCtx Γ, varTele_letSubst Γ, Expr.subst_id]

private theorem exprDenotes_substOne_free_aux {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k : Nat} (φ₀ : U32 → Option (Var k)) (xi : U32) (hfresh : φ₀ xi = none) :
    ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
      {e : U32} {e' : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ (d : Nat) (hn : n = k + 1 + d),
      (∀ fv, φ fv = (liftFreeN d (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩)) →
      ∀ {rb : RawTerm} {e2 : U32},
      RawTermDenotes nodes e rb →
      rb.maxBound ≤ d + 1 →
      RawTermDenotes nodes e2 (rb.substOne (.free xi) d) →
      ExprDenotes E K B nodes levels ps hnodup Ξ
        (fun fv => (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩)) e2 e' ∧
      ExprProjTeleOK E B nodes e2 e' := by
  intro n m Ξ φ e e' hden
  induction hden with
  | @bound n m Ξ φ e idx hlt hc =>
    intro _ d hn _ rb e2 hrb hmb he2
    cases hrb with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound] at hmb
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      by_cases hltD : idx.val < d
      · simp only [hltD, ↓reduceIte] at he2
        obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv he2
        have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
        subst hidx
        exact ⟨.bound hlt hc2, .bound hc2⟩
      · have heqD : idx.val = d := by omega
        simp only [heqD, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.length_singleton,
          Nat.zero_lt_one, ↓reduceDIte, List.getElem_cons_zero, RawTerm.shift] at he2
        cases he2 with | free hc2 =>
        have hmap : (liftFreeN d (extendFree φ₀ xi) xi).map (fun v => (⟨v.val, by omega⟩ : Var n)) =
            some ⟨n - 1 - idx.val, by omega⟩ := by
          rw [liftFreeN_apply]
          simp only [extendFree, ↓reduceIte, Option.map_some]
          exact congrArg some (Fin.ext (by dsimp; omega))
        exact ⟨.free hc2 hmap, .free hc2⟩
    | _ => simp_all
  | @free n m Ξ φ e fv v hc hfv =>
    intro _ d hn hφ rb e2 hrb _ he2
    cases hrb with
    | free hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | free hc2 =>
      have hne : fv ≠ xi := by
        intro heq; subst heq
        rw [hφ fv, liftFreeN_apply] at hfv
        simp [liftFree, hfresh] at hfv
      have hfv' : (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩) = some v := by
        rw [← hfv, hφ fv, liftFreeN_apply, liftFreeN_apply]
        simp [extendFree, hne]
      exact ⟨.free hc2 hfv', .free hc2⟩
    | _ => simp_all
  | @sort n m Ξ φ e l u hc hu =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | _ => simp_all
  | @const n m Ξ φ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv he2
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | _ => simp_all
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hcp hptf hpta =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substOne, RawTerm.substBlock] at he2
        cases he2 with | app hc2 hf2 ha2 =>
        obtain ⟨df, pf⟩ := ihf hptf d hn hφ hrf hmb.1 hf2
        obtain ⟨da, pa⟩ := iha hpta d hn hφ hra hmb.2 ha2
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | _ => simp_all
    | _ => simp_all
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substOne, RawTerm.substBlock] at he2
        cases he2 with | lam hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases liftFreeN d (liftFree φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substOne, RawTerm.substBlock] at he2
        cases he2 with | pi hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (liftFree φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hcp hptt hptv hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substOne, RawTerm.substBlock] at he2
        cases he2 with | letE hc2 ht2 hv2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        obtain ⟨dv, pv⟩ := ihv hptv d hn hφ hrv hmb.2.1 hv2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (liftFree φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | _ => simp_all
    | _ => simp_all
  | @natLit n m Ξ φ e kn t hc hlit =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv he2
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | _ => simp_all
  | @strLit n m Ξ φ e s t hc hlit =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | _ => simp_all
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hpts, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      simp only [RawTerm.maxBound] at hmb
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | proj hc2 hs2 =>
      obtain ⟨ds, ps'⟩ := ihs hpts d hn hφ hrs hmb hs2
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all

/-- **Opening invariance (`RawTerm.substOne (.free xi) 0`):** substituting a fresh free variable
`xi` for `Bound 0` in the body `b` of a binder yields the **exact same** `Metalean.Expr` `b'`
under `extendFree φ xi` (preserving both `ExprDenotes` and `ExprProjTeleOK`). -/
theorem exprDenotes_substOne_free {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + 1) m} {φ : U32 → Option (Var k)}
    {b e2 : U32} {b' : Expr ζ ps.length (k + 1)} {rb : RawTerm} {xi : U32}
    (hfresh : φ xi = none)
    (hden : ExprDenotes E K B nodes levels ps hnodup Ξ (liftFree φ) b b')
    (hpt : ExprProjTeleOK E B nodes b b')
    (hrb : RawTermDenotes nodes b rb)
    (hmb : rb.maxBound ≤ 1)
    (he2 : RawTermDenotes nodes e2 (rb.substOne (.free xi) 0)) :
    ExprDenotes E K B nodes levels ps hnodup Ξ (extendFree φ xi) e2 b' ∧
    ExprProjTeleOK E B nodes e2 b' := by
  have h := exprDenotes_substOne_free_aux φ xi hfresh hden hpt 0 rfl
    (fun fv => by simp only [liftFreeN]; cases h : liftFree φ fv <;> simp) hrb hmb he2
  have heq : (fun fv => (liftFreeN 0 (extendFree φ xi) fv).map (fun v => (⟨v.val, by omega⟩ : Var (k + 1)))) =
      extendFree φ xi := by
    funext fv; simp only [liftFreeN]; cases h : extendFree φ xi fv <;> simp
  rw [heq] at h
  exact h

private theorem exprDenotes_close_free_aux {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k : Nat} (φ₀ : U32 → Option (Var k)) (xi : U32) (hfresh : φ₀ xi = none) :
    ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
      {e : U32} {e' : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ (d : Nat) (hn : n = k + 1 + d),
      (∀ fv, φ fv = (liftFreeN d (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩)) →
      ∀ {rb : RawTerm} {eCl : U32},
      RawTermDenotes nodes e rb →
      RawTermDenotes nodes eCl (rb.close xi d) →
      ExprDenotes E K B nodes levels ps hnodup Ξ
        (fun fv => (liftFreeN d (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩)) eCl e' ∧
      ExprProjTeleOK E B nodes eCl e' := by
  intro n m Ξ φ e e' hden
  induction hden with
  | @bound n m Ξ φ e idx hlt hc =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv heCl
      have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
      subst hidx
      exact ⟨.bound hlt hc2, .bound hc2⟩
    | _ => simp_all
  | @free n m Ξ φ e fv v hc hfv =>
    intro _ d hn hφ rb eCl hrb heCl
    cases hrb with
    | free hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      by_cases hxi : fv = xi
      · subst hxi
        simp only [↓reduceIte] at heCl
        obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv heCl
        rw [hφ fv, liftFreeN_apply] at hfv
        simp only [extendFree, ↓reduceIte, Option.map_some, Option.some.injEq] at hfv
        have hvEq : v = ⟨n - 1 - idx2.val, by omega⟩ := by
          rw [← hfv]; exact Fin.ext (by dsimp; omega)
        rw [hvEq]
        exact ⟨.bound (by omega) hc2, .bound hc2⟩
      · simp only [hxi, ↓reduceIte] at heCl
        cases heCl with | free hc2 =>
        have hfv' : (liftFreeN d (liftFree φ₀) fv).map (fun v => ⟨v.val, by omega⟩) = some v := by
          rw [← hfv, hφ fv, liftFreeN_apply, liftFreeN_apply]
          simp [extendFree, hxi]
        exact ⟨.free hc2 hfv', .free hc2⟩
    | _ => simp_all
  | @sort n m Ξ φ e l u hc hu =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      cases heCl with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | _ => simp_all
  | @const n m Ξ φ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv heCl
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | _ => simp_all
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hcp hptf hpta =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.close] at heCl
        cases heCl with | app hc2 hf2 ha2 =>
        obtain ⟨df, pf⟩ := ihf hptf d hn hφ hrf hf2
        obtain ⟨da, pa⟩ := iha hpta d hn hφ hra ha2
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | _ => simp_all
    | _ => simp_all
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.close] at heCl
        cases heCl with | lam hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFree φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.close] at heCl
        cases heCl with | pi hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFree φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hcp hptt hptv hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.close] at heCl
        cases heCl with | letE hc2 ht2 hv2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        obtain ⟨dv, pv⟩ := ihv hptv d hn hφ hrv hv2
        have hφ' : ∀ fv, liftFree φ fv = (liftFreeN (d + 1) (extendFree φ₀ xi) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (extendFree φ₀ xi) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFree φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFree φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | _ => simp_all
    | _ => simp_all
  | @natLit n m Ξ φ e kn t hc hlit =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv heCl
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | _ => simp_all
  | @strLit n m Ξ φ e s t hc hlit =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.close] at heCl
      cases heCl with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | _ => simp_all
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hpts, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      simp only [RawTerm.close] at heCl
      cases heCl with | proj hc2 hs2 =>
      obtain ⟨ds, ps'⟩ := ihs hpts d hn hφ hrs hs2
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all

/-- **Closing invariance (`RawTerm.close xi 0`):** abstracting free variable `xi` back to `Bound 0`
yields the **exact same** `Metalean.Expr` `b'` under `liftFree φ` (preserving both `ExprDenotes`
and `ExprProjTeleOK`). -/
theorem exprDenotes_close_free {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + 1) m} {φ : U32 → Option (Var k)}
    {b eCl : U32} {b' : Expr ζ ps.length (k + 1)} {rb : RawTerm} {xi : U32}
    (hfresh : φ xi = none)
    (hden : ExprDenotes E K B nodes levels ps hnodup Ξ (extendFree φ xi) b b')
    (hpt : ExprProjTeleOK E B nodes b b')
    (hrb : RawTermDenotes nodes b rb)
    (heCl : RawTermDenotes nodes eCl (rb.close xi 0)) :
    ExprDenotes E K B nodes levels ps hnodup Ξ (liftFree φ) eCl b' ∧
    ExprProjTeleOK E B nodes eCl b' := by
  have h := exprDenotes_close_free_aux φ xi hfresh hden hpt 0 rfl
    (fun fv => by simp only [liftFreeN]; cases h : extendFree φ xi fv <;> simp) hrb heCl
  have heq : (fun fv => (liftFreeN 0 (liftFree φ) fv).map (fun v => (⟨v.val, by omega⟩ : Var (k + 1)))) =
      liftFree φ := by
    funext fv; simp only [liftFreeN]; cases h : liftFree φ fv <;> simp
  rw [heq] at h
  exact h

/-- `RawTermDenotes` for `binderRaw true`/`binderRaw false` decomposes directly into a `.Lam`/`.Pi`
node whose domain and closed body denote `T` and `b.close xi 0`. -/
theorem exprDenotes_binderRaw_one {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : U32 → Option (Var k)}
    {lam : Bool} {e ty b : U32} {rT rb : RawTerm} {xi : U32}
    {A : Expr ζ ps.length k} {b' : Expr ζ ps.length (k + 1)}
    (hfresh : φ xi = none)
    (hTyR : RawTermDenotes nodes ty rT)
    (hTyD : ExprDenotes E K B nodes levels ps hnodup Ξ φ ty A)
    (hTyP : ExprProjTeleOK E B nodes ty A)
    (hBR : RawTermDenotes nodes b rb)
    (hBD : ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar A) (extendFree φ xi) b b')
    (hBP : ExprProjTeleOK E B nodes b b')
    (hE : RawTermDenotes nodes e (binderRaw lam rT (rb.close xi 0))) :
    ExprDenotes E K B nodes levels ps hnodup Ξ φ e (if lam then .lam A b' else .forallE A b') ∧
    ExprProjTeleOK E B nodes e (if lam then .lam A b' else .forallE A b') := by
  cases lam with
  | true =>
    simp only [binderRaw, ↓reduceIte] at hE ⊢
    cases hE with | lam hc hrt hrb =>
    obtain ⟨dA, pA⟩ := exprDenotes_rawTerm_eq hTyR hrt hTyD hTyP
    obtain ⟨dB, pB⟩ := exprDenotes_close_free hfresh hBD hBP hBR hrb
    exact ⟨.lam hc dA dB, .lam hc pA pB⟩
  | false =>
    simp only [binderRaw, Bool.false_eq_true, ↓reduceIte] at hE ⊢
    cases hE with | pi hc hrt hrb =>
    obtain ⟨dA, pA⟩ := exprDenotes_rawTerm_eq hTyR hrt hTyD hTyP
    obtain ⟨dB, pB⟩ := exprDenotes_close_free hfresh hBD hBP hBR hrb
    exact ⟨.pi hc dA dB, .pi hc pA pB⟩

/-! #### `GadgetsSound` & `Unannotates` Soundness -/

/-- Semantic soundness of gadget annotations (`outParam`, `semiOutParam`, `optParam`, `autoParam`
from `Gadgets::find`, `inductive.rs:370-395`): every unary gadget resolves to a constant
definitionally equal to `λ (α : Sort u), α`, and every binary gadget resolves to a constant
definitionally equal to `λ (α : Sort u) (_ : B), α`. -/
structure GadgetsSound (L : LogicalWorld) (unary binary : List (Option U32)) : Prop where
  unary_eq : ∀ n, some n ∈ unary → ∀ occ, L.B.resolve n = some occ →
    ∃ rc, L.B.coord occ = some rc ∧
      ∀ {ℓ m : Nat} (Γ : Metalean.Ctx L.ζ ℓ 0 m) (ls : List (Level ℓ))
        (t : Expr L.ζ ℓ 0) (A : Expr L.ζ ℓ m) (u : Level ℓ),
        (L.E[Γ] ⊢ ok) →
        denoteCoord L.E L.B rc ls = some t →
        (L.E[Γ] ⊢ .app t.wkClosed A : .sort u) →
        (L.E[Γ] ⊢ .app t.wkClosed A ≡ A : .sort u)
  binary_eq : ∀ n, some n ∈ binary → ∀ occ, L.B.resolve n = some occ →
    ∃ rc, L.B.coord occ = some rc ∧
      ∀ {ℓ m : Nat} (Γ : Metalean.Ctx L.ζ ℓ 0 m) (ls : List (Level ℓ))
        (t : Expr L.ζ ℓ 0) (A y : Expr L.ζ ℓ m) (u : Level ℓ),
        (L.E[Γ] ⊢ ok) →
        denoteCoord L.E L.B rc ls = some t →
        (L.E[Γ] ⊢ .app (.app t.wkClosed A) y : .sort u) →
        (L.E[Γ] ⊢ .app (.app t.wkClosed A) y ≡ A : .sort u)

private theorem unary_unannotates_step {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {sub : Subst ζ ℓ k n} {t : Expr ζ ℓ 0}
    {a : Expr ζ ℓ k} {u : Level ℓ}
    (step : (E[Γ] ⊢ .app t.wkClosed (a.subst sub) : .sort u) →
      (E[Γ] ⊢ .app t.wkClosed (a.subst sub) ≡ a.subst sub : .sort u))
    (typed : E[Γ] ⊢ (Expr.app t.wkClosed a).subst sub : .sort u) :
    E[Γ] ⊢ (Expr.app t.wkClosed a).subst sub ≡ a.subst sub : .sort u := by
  have appSubst := (Expr.subst_app sub t.wkClosed a).trans
    (congrArg (fun f => Expr.app f (a.subst sub)) (Expr.wkClosed_subst t sub))
  rw [appSubst] at typed ⊢
  exact step typed

private theorem binary_unannotates_step {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {sub : Subst ζ ℓ k n} {t : Expr ζ ℓ 0}
    {x y : Expr ζ ℓ k} {u : Level ℓ}
    (step : (E[Γ] ⊢ .app (.app t.wkClosed (x.subst sub)) (y.subst sub) : .sort u) →
      (E[Γ] ⊢ .app (.app t.wkClosed (x.subst sub)) (y.subst sub) ≡ x.subst sub : .sort u))
    (typed : E[Γ] ⊢ (Expr.app (.app t.wkClosed x) y).subst sub : .sort u) :
    E[Γ] ⊢ (Expr.app (.app t.wkClosed x) y).subst sub ≡ x.subst sub : .sort u := by
  have inner := (Expr.subst_app sub t.wkClosed x).trans
    (congrArg (fun f => Expr.app f (x.subst sub)) (Expr.wkClosed_subst t sub))
  have appSubst := (Expr.subst_app sub (.app t.wkClosed x) y).trans
    (congrArg (fun f => Expr.app f (y.subst sub)) inner)
  rw [appSubst] at typed ⊢
  exact step typed

/-- **Soundness of `inductive::unannotated` (`Unannotates`):** stripping leading canonical gadget
annotations from a typed expression `e` (denoting `A`) produces an expression `e'` denoting a type
`A'` definitionally equal to `A` at `.sort u` (preserving `ExprProjTeleOK`). -/
theorem unannotates_defeq {L : LogicalWorld} {unary binary : List (Option U32)}
    (hG : GadgetsSound L unary binary)
    {k n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} (hΓ : L.E[Γ] ⊢ ok)
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)}
    {sub : Subst L.ζ L.ps.length k n}
    {r r' : RawTerm} (hun : Unannotates unary binary r r') :
    ∀ {e e' : U32} {A : Expr L.ζ L.ps.length k} {u : Level L.ps.length},
      RawTermDenotes L.nodes e r →
      RawTermDenotes L.nodes e' r' →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e A →
      ExprProjTeleOK L.E L.B L.nodes e A →
      (L.E[Γ] ⊢ A.subst sub : .sort u) →
      ∃ A' : Expr L.ζ L.ps.length k,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e' A' ∧
        ExprProjTeleOK L.E L.B L.nodes e' A' ∧
        (L.E[Γ] ⊢ A.subst sub ≡ A'.subst sub : .sort u) := by
  induction hun with
  | done _ _ =>
    intro e e' A u hr hr' hden hpt hty
    obtain ⟨hden', hpt'⟩ := exprDenotes_rawTerm_eq hr hr' hden hpt
    exact ⟨A, hden', hpt', hty⟩
  | @unary nm us a r' hmem _ ih =>
    intro e e' A u hr hr' hden hpt hty
    cases hr with | app hce hrf hra =>
    cases hrf with | const hcf =>
    obtain ⟨f', a', rfl, hdf, hda⟩ := exprDenotes_app_inv hce hden
    obtain ⟨occ, rc, ls, t, hres, hco, -, hdt, rfl⟩ := exprDenotes_const_inv hcf hdf
    obtain ⟨-, hpta⟩ := exprProjTeleOK_app_inv hce hpt
    obtain ⟨rc', hco', heq⟩ := hG.unary_eq nm hmem occ hres
    rw [hco] at hco'; cases hco'
    have hstep := unary_unannotates_step (heq Γ ls t (a'.subst sub) u hΓ hdt) hty
    obtain ⟨A', hden', hpt', hrest⟩ := ih hra hr' hda hpta hstep.right
    exact ⟨A', hden', hpt', hstep.trans hrest⟩
  | @binary nm us x y r' hmem _ ih =>
    intro e e' A u hr hr' hden hpt hty
    cases hr with | app hce hrfa hry =>
    cases hrfa with | app hcfa hrf hrx =>
    cases hrf with | const hcf =>
    obtain ⟨fa', y', rfl, hdfa, hdy⟩ := exprDenotes_app_inv hce hden
    obtain ⟨f', x', rfl, hdf, hdx⟩ := exprDenotes_app_inv hcfa hdfa
    obtain ⟨occ, rc, ls, t, hres, hco, -, hdt, rfl⟩ := exprDenotes_const_inv hcf hdf
    obtain ⟨hptfa, -⟩ := exprProjTeleOK_app_inv hce hpt
    obtain ⟨-, hptx⟩ := exprProjTeleOK_app_inv hcfa hptfa
    obtain ⟨rc', hco', heq⟩ := hG.binary_eq nm hmem occ hres
    rw [hco] at hco'; cases hco'
    have hstep := binary_unannotates_step (heq Γ ls t (x'.subst sub) (y'.subst sub) u hΓ hdt) hty
    obtain ⟨A', hden', hpt', hrest⟩ := ih hrx hr' hdx hptx hstep.right
    exact ⟨A', hden', hpt', hstep.trans hrest⟩

/-- Stripping leading gadget annotations never increases `RawTerm.maxBound`. -/
theorem unannotates_maxBound_le {unary binary : List (Option U32)} {r r' : RawTerm}
    (hun : Unannotates unary binary r r') : r'.maxBound ≤ r.maxBound := by
  induction hun with
  | done _ _ => exact Nat.le_refl _
  | unary _ _ ih => simp only [RawTerm.maxBound]; omega
  | binary _ _ ih => simp only [RawTerm.maxBound]; omega

private def wkUnder1 {ζ : Sigs} {ℓ : Nat} (B : Expr ζ ℓ 1) (n : Nat) : Expr ζ ℓ (n + 1) :=
  B.rename (Ren.lift (Fin.elim0 : Ren 0 n))

private theorem wkClosed_lam_var0 {ζ : Sigs} {ℓ : Nat} (u0 : Level ℓ) (n : Nat) :
    (Expr.lam (.sort u0) (.var ⟨0, Nat.zero_lt_one⟩) : Expr ζ ℓ 0).wkClosed (n := n) =
      .lam (.sort u0) (.var ⟨n, Nat.lt_succ_self n⟩) := by
  rw [Expr.wkClosed_eq_rename]
  rfl

private theorem wkClosed_forallE_sort {ζ : Sigs} {ℓ : Nat} (u0 u1 : Level ℓ) (n : Nat) :
    (Expr.forallE (.sort u0) (.sort u1) : Expr ζ ℓ 0).wkClosed (n := n) =
      .forallE (.sort u0) (.sort u1) := by
  rw [Expr.wkClosed_eq_rename]
  rfl

private theorem wkClosed_bin_lam {ζ : Sigs} {ℓ : Nat} (u0 : Level ℓ) (B : Expr ζ ℓ 1) (n : Nat) :
    (Expr.lam (.sort u0) (.lam B (.var ⟨0, by decide⟩)) : Expr ζ ℓ 0).wkClosed (n := n) =
      .lam (.sort u0) (.lam (wkUnder1 B n) (.var ⟨n, by omega⟩)) := by
  rw [Expr.wkClosed_eq_rename]
  rfl

private theorem wkClosed_bin_pi {ζ : Sigs} {ℓ : Nat} (u0 : Level ℓ) (B : Expr ζ ℓ 1) (n : Nat) :
    (Expr.forallE (.sort u0) (.forallE B (.sort u0)) : Expr ζ ℓ 0).wkClosed (n := n) =
      .forallE (.sort u0) (.forallE (wkUnder1 B n) (.sort u0)) := by
  rw [Expr.wkClosed_eq_rename]
  rfl

private theorem inst_last_var {ζ : Sigs} {ℓ n : Nat} (a : Expr ζ ℓ n) :
    (Expr.var (Fin.last n)).inst a = a := by
  exact Subst.extend_last Subst.id a

private theorem inst_lam_previous_var {ζ : Sigs} {ℓ n : Nat} (b : Expr ζ ℓ (n + 1))
    (a : Expr ζ ℓ n) :
    (Expr.lam b (.var (Fin.last n).castSucc)).inst a = .lam (b.inst a) a.wk := by
  change Expr.lam (b.inst a) ((Subst.id.extend a).lift (Fin.last n).castSucc) = _
  rw [Subst.lift_castSucc, Subst.extend_last]

/-- Canonical unary gadget (`λ (α : Sort u), α`) satisfies `GadgetsSound.unary_eq` via `Defeq.beta`. -/
theorem unary_gadget_beta {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ m : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 m} (hΓ : E[Γ] ⊢ ok)
    {t : Expr ζ ℓ 0} {u0 u : Level ℓ} {A : Expr ζ ℓ m}
    (htEq : E[.nil] ⊢ t ≡ .lam (.sort u0) (.var ⟨0, Nat.zero_lt_one⟩) :
      .forallE (.sort u0) (.sort u0))
    (happ : E[Γ] ⊢ .app t.wkClosed A : .sort u) :
    E[Γ] ⊢ .app t.wkClosed A ≡ A : .sort u := by
  obtain ⟨dom, cod, hf, hA, _⟩ := Defeq.app_inv happ
  have htEqΓ : E[Γ] ⊢ t.wkClosed ≡ .lam (.sort u0) (.var ⟨m, Nat.lt_succ_self m⟩) :
      .forallE (.sort u0) (.sort u0) := by
    have h := htEq.wkClosed (Γ := Γ)
    rwa [wkClosed_lam_var0, wkClosed_forallE_sort] at h
  have hpiEq : E[Γ] ⊢ .forallE dom cod ≡ .forallE (.sort u0) (.sort u0) typ :=
    Defeq.uniqTy hE hΓ hf htEqΓ.left
  have ⟨hdomEq, _⟩ := TypeEq.forallE_inj hE hΓ hpiEq
  have hAu0 : E[Γ] ⊢ A : .sort u0 := TypeEq.conv hdomEq hA
  have hsort : E[Γ] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  have hsort1 : E[Γ.snoc (.sort u0)] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  have hv0 : E[Γ.snoc (.sort u0)] ⊢ .var (Fin.last m) : .sort u0 := by
    have hv := Defeq.var (E := E) (Γ := Γ.snoc (.sort u0)) (v := Fin.last m)
      (by rw [Metalean.Ctx.get_last]; exact hsort1)
    rwa [Metalean.Ctx.get_last] at hv
  have instLast := inst_last_var A
  have hbeta : E[Γ] ⊢ .app (.lam (.sort u0) (.var (Fin.last m))) A ≡ A : .sort u0 := by
    have h := Defeq.beta hsort hsort1 hv0 hAu0 hsort (by rwa [instLast])
    rwa [instLast] at h
  have happEq : E[Γ] ⊢ .app t.wkClosed A ≡ .app (.lam (.sort u0) (.var (Fin.last m))) A :
      .sort u0 :=
    Defeq.appDF hsort hsort1 htEqΓ hAu0 hsort
  have hres0 : E[Γ] ⊢ .app t.wkClosed A ≡ A : .sort u0 := happEq.trans hbeta
  exact TypeEq.conv (Defeq.uniqTy hE hΓ hres0.left happ) hres0

/-- Canonical binary gadget (`λ (α : Sort u) (_ : B), α`) satisfies `GadgetsSound.binary_eq` via
two steps of `Defeq.beta`. -/
theorem binary_gadget_beta {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ m : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 m} (hΓ : E[Γ] ⊢ ok)
    {t : Expr ζ ℓ 0} {B : Expr ζ ℓ 1} {u0 u : Level ℓ} {A y : Expr ζ ℓ m}
    (htEq : E[.nil] ⊢ t ≡ .lam (.sort u0) (.lam B (.var ⟨0, by decide⟩)) :
      .forallE (.sort u0) (.forallE B (.sort u0)))
    (happ2 : E[Γ] ⊢ .app (.app t.wkClosed A) y : .sort u) :
    E[Γ] ⊢ .app (.app t.wkClosed A) y ≡ A : .sort u := by
  obtain ⟨dom2, cod2, hf1, hy, _⟩ := Defeq.app_inv happ2
  obtain ⟨dom1, cod1, hf0, hA, _⟩ := Defeq.app_inv hf1
  let Bm : Expr ζ ℓ (m + 1) := wkUnder1 B m
  have htEqΓ : E[Γ] ⊢ t.wkClosed ≡ .lam (.sort u0) (.lam Bm (.var (Fin.last m).castSucc)) :
      .forallE (.sort u0) (.forallE Bm (.sort u0)) := by
    have h := htEq.wkClosed (Γ := Γ)
    rwa [wkClosed_bin_lam, wkClosed_bin_pi] at h
  have hpi1 : E[Γ] ⊢ .forallE dom1 cod1 ≡ .forallE (.sort u0) (.forallE Bm (.sort u0)) typ :=
    Defeq.uniqTy hE hΓ hf0 htEqΓ.left
  have ⟨hdom1, _⟩ := TypeEq.forallE_inj hE hΓ hpi1
  have hAu0 : E[Γ] ⊢ A : .sort u0 := TypeEq.conv hdom1 hA
  have hsort0 : E[Γ] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  have hsort1 : E[Γ.snoc (.sort u0)] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  have hsort2 : E[(Γ.snoc (.sort u0)).snoc Bm] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  obtain ⟨_, hPiTy0⟩ := htEqΓ.left.regular
  obtain ⟨_, ⟨_, hPiBTy0⟩⟩ := Defeq.forallE_inv hPiTy0
  obtain ⟨⟨uB, hBTy⟩, _⟩ := Defeq.forallE_inv hPiBTy0
  have hPiBTy : E[Γ.snoc (.sort u0)] ⊢ .forallE Bm (.sort u0) : .sort (uB.imax (.succ u0)) :=
    .forallEDF hBTy hsort2 hsort2
  have hBTyA : E[Γ] ⊢ Bm.inst A : .sort uB := hBTy.substitution (SubstWF.inst hΓ hAu0)
  have hPiBInst : E[Γ] ⊢ (Expr.forallE Bm (.sort u0)).inst A : .sort (uB.imax (.succ u0)) :=
    hPiBTy.substitution (SubstWF.inst hΓ hAu0)
  have hv0 : E[(Γ.snoc (.sort u0)).snoc Bm] ⊢ .var (Fin.last m).castSucc : .sort u0 := by
    have hv := Defeq.var (E := E) (Γ := (Γ.snoc (.sort u0)).snoc Bm) (v := (Fin.last m).castSucc)
      (by rw [Metalean.Ctx.get_castSucc, Metalean.Ctx.get_last]; exact hsort2)
    rwa [Metalean.Ctx.get_castSucc, Metalean.Ctx.get_last] at hv
  have hlamBody : E[Γ.snoc (.sort u0)] ⊢ .lam Bm (.var (Fin.last m).castSucc) : .forallE Bm (.sort u0) :=
    .lamDF hBTy hsort2 hsort2 hv0 hv0
  have hsortB : E[Γ.snoc (Bm.inst A)] ⊢ .sort u0 : .sort (.succ u0) := .sortDF
  have hAwk : E[Γ.snoc (Bm.inst A)] ⊢ A.wk : .sort u0 :=
    hAu0.wk (Bm.inst A)
  have hlamBodyInst : E[Γ] ⊢ .lam (Bm.inst A) A.wk : .forallE (Bm.inst A) (.sort u0) :=
    .lamDF hBTyA hsortB hsortB hAwk hAwk
  have happ1Eq : E[Γ] ⊢ .app t.wkClosed A ≡ .app (.lam (.sort u0) (.lam Bm (.var (Fin.last m).castSucc))) A :
      .forallE (Bm.inst A) (.sort u0) :=
    Defeq.appDF hsort0 hPiBTy htEqΓ hAu0 hPiBInst
  have hbodyInst := inst_lam_previous_var Bm A
  have hbeta1 : E[Γ] ⊢ .app (.lam (.sort u0) (.lam Bm (.var (Fin.last m).castSucc))) A ≡
      .lam (Bm.inst A) A.wk : .forallE (Bm.inst A) (.sort u0) := by
    have h := Defeq.beta hsort0 hPiBTy hlamBody hAu0 hPiBInst
      (by rw [hbodyInst]; exact hlamBodyInst)
    rwa [hbodyInst] at h
  have hf1Eq : E[Γ] ⊢ .app t.wkClosed A ≡ .lam (Bm.inst A) A.wk :
      .forallE (Bm.inst A) (.sort u0) := happ1Eq.trans hbeta1
  have hpi2 : E[Γ] ⊢ .forallE dom2 cod2 ≡ .forallE (Bm.inst A) (.sort u0) typ :=
    Defeq.uniqTy hE hΓ hf1 hf1Eq.left
  have ⟨hdom2, _⟩ := TypeEq.forallE_inj hE hΓ hpi2
  have hyB : E[Γ] ⊢ y : Bm.inst A := TypeEq.conv hdom2 hy
  have happ2Eq : E[Γ] ⊢ .app (.app t.wkClosed A) y ≡ .app (.lam (Bm.inst A) A.wk) y : .sort u0 :=
    Defeq.appDF hBTyA hsortB hf1Eq hyB hsort0
  have hbeta2 : E[Γ] ⊢ .app (.lam (Bm.inst A) A.wk) y ≡ A : .sort u0 := by
    have h := Defeq.beta hBTyA hsortB hAwk hyB hsort0 (by rw [Expr.inst_wk]; exact hAu0)
    rwa [Expr.inst_wk] at h
  have hres0 : E[Γ] ⊢ .app (.app t.wkClosed A) y ≡ A : .sort u0 := happ2Eq.trans hbeta2
  exact TypeEq.conv (Defeq.uniqTy hE hΓ hres0.left happ2) hres0

/-! ### 2. `OpenedRun` → `LocalsOK` & `TeleSteps` / `FormerCert` → `E₀` `TeleWF` -/

/-- Substituting a free variable `.free xi` at de Bruijn depth `d` lowers `maxBound` by 1. -/
theorem maxBound_substOne_free (xi : U32) :
    ∀ (r : RawTerm) (d : Nat), r.maxBound ≤ d + 1 → (r.substOne (.free xi) d).maxBound ≤ d
  | .bound idx, d, hmb => by
    simp only [RawTerm.maxBound] at hmb
    simp only [RawTerm.substOne, RawTerm.substBlock]
    by_cases hlt : idx < d
    · simp only [hlt, ↓reduceIte, RawTerm.maxBound]; omega
    · have heq : idx = d := by omega
      subst heq
      simp [RawTerm.shift, RawTerm.maxBound]
  | .free _, _, _ => Nat.zero_le _
  | .sort _, _, _ => Nat.zero_le _
  | .const _ _, _, _ => Nat.zero_le _
  | .natLit _, _, _ => Nat.zero_le _
  | .strLit _, _, _ => Nat.zero_le _
  | .app f a, d, hmb => by
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.maxBound, Nat.max_le]
    exact ⟨maxBound_substOne_free xi f d hmb.1, maxBound_substOne_free xi a d hmb.2⟩
  | .lam t b, d, hmb => by
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    have hb := maxBound_substOne_free xi b (d + 1) (by omega)
    simp only [RawTerm.substOne, RawTerm.substBlock] at hb ⊢
    simp only [RawTerm.maxBound, Nat.max_le]
    exact ⟨maxBound_substOne_free xi t d hmb.1, by omega⟩
  | .pi t b, d, hmb => by
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    have hb := maxBound_substOne_free xi b (d + 1) (by omega)
    simp only [RawTerm.substOne, RawTerm.substBlock] at hb ⊢
    simp only [RawTerm.maxBound, Nat.max_le]
    exact ⟨maxBound_substOne_free xi t d hmb.1, by omega⟩
  | .letE t v b, d, hmb => by
    simp only [RawTerm.maxBound, Nat.max_le] at hmb
    have hb := maxBound_substOne_free xi b (d + 1) (by omega)
    simp only [RawTerm.substOne, RawTerm.substBlock] at hb ⊢
    simp only [RawTerm.maxBound, Nat.max_le]
    exact ⟨maxBound_substOne_free xi t d hmb.1, maxBound_substOne_free xi v d hmb.2.1, by omega⟩
  | .proj _ _ s, d, hmb => by
    simp only [RawTerm.maxBound] at hmb
    simp only [RawTerm.substOne, RawTerm.substBlock, RawTerm.maxBound]
    exact maxBound_substOne_free xi s d hmb

/-- Filtering and masking a `LocalTable` to keep only locals whose indices satisfy `F_ok` (dropping
earlier recursive fields) produces a `LocalTableSubClosed` witness for
`Stage1Bridge.replays_strengthen_stage1`. -/
noncomputable def filterMaskLocalTable (W₀ : World) (S_new : U32 → Bool)
    (F_ok : Nat → Prop) [DecidablePred F_ok] (T : LocalTable) : LocalTable :=
  fun c lid =>
    match T c lid with
    | some l => if F_ok l.index then some (maskLocal W₀ S_new F_ok l) else none
    | none => none

theorem localTableSubClosed_of_filterMask {W₀ : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    [DecidablePred F_ok] {c : Nat} {T : LocalTable}
    (hcleanTy : ∀ lid l, T c lid = some l → F_ok l.index → CleanVal W₀ S_new F_ok l.ty)
    (hcleanVal : ∀ lid l e, T c lid = some l → F_ok l.index → l.value = some e →
      CleanTerm W₀ S_new F_ok e) :
    LocalTableSubClosed W₀ S_new F_ok c (filterMaskLocalTable W₀ S_new F_ok T) T where
  index_closed := fun lid l hl hfi => by simp [filterMaskLocalTable, hl, hfi]
  clean_ty := hcleanTy
  clean_val := hcleanVal

/-- Reflexive `KnownClean` when `S_new = fun _ => false`. -/
theorem knownClean_false (W : World) : KnownClean W (fun _ => false) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Reflexive `StringKnownClean` when `S_new = fun _ => false`. -/
theorem stringKnownClean_false (W : World) : StringKnownClean W (fun _ => false) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl⟩

/-- Reflexive `WorldSubClosed W W (fun _ => false)` for worlds whose installed declaration types
and bodies have no free variables (`CTermFrees`): lets `Stage1Bridge.derives_strengthen_stage1`
and `whnfCert_strengthen_stage1` drop unused/future checker locals from `T` in any world `W`. -/
theorem worldSubClosed_refl (W : World)
    (hTyNoFree : ∀ n d, W.decl n = some d → ∀ i, ¬ CTermFrees W.node d.ty i)
    (hDefNoFree : ∀ n d val hints, W.decl n = some d → d.Safe → d.kind = .Definition val hints →
      ∀ i, ¬ CTermFrees W.node val i)
    (hRecNoFree : ∀ n d np ni nm nmin rules k ind r, W.decl n = some d →
      d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val →
      ∀ i, ¬ CTermFrees W.node r.rhs i) :
    WorldSubClosed W W (fun _ => false) where
  node_eq := rfl
  srcLevel_eq := rfl
  level_eq := rfl
  known_eq := rfl
  natOp_eq := rfl
  authorized_clean := fun _ _ => Iff.rfl
  decl_clean := fun _ _ => rfl
  decl_new := fun _ h => by cases h
  row_closed := fun _ _ _ _ _ => rfl
  decl_ty_clean := fun n d hd =>
    ⟨fun _ _ => rfl, fun i hi => (hTyNoFree n d hd i hi).elim,
      fun _ => stringKnownClean_false W⟩
  decl_def_clean := fun n d val hints hd hs hk =>
    ⟨fun _ _ => rfl, fun i hi => (hDefNoFree n d val hints hd hs hk i hi).elim,
      fun _ => stringKnownClean_false W⟩
  decl_rec_clean := fun n d np ni nm nmin rules k ind r hd hk hmem =>
    ⟨fun _ _ => rfl, fun i hi => (hRecNoFree n d np ni nm nmin rules k ind r hd hk hmem i hi).elim,
      fun _ => stringKnownClean_false W⟩

mutual
/-- Strong cleanliness where EVERY captured cell (used or avoided) is clean in `(S_new, F_ok)`.
Every local type evaluated before future binders exist satisfies `AllCleanVal`, which ensures
`maskVal W S_new F_ok v = v` identically as `F_ok` grows. -/
def AllCleanHead (W : World) (S_new : U32 → Bool) (F_ok : Nat → Prop) : CHead → Prop
  | .rigid _ ty => AllCleanVal W S_new F_ok ty
  | .loc _ idx ty val => F_ok idx ∧ AllCleanVal W S_new F_ok ty ∧ (∀ e, val = some e → CleanTerm W S_new F_ok e)
  | .const n _ _ => S_new n = false
  | .proj owner _ recv => S_new owner = false ∧ AllCleanVal W S_new F_ok recv
  | .stuck fn => AllCleanVal W S_new F_ok fn
  | .letVal v ty => AllCleanVal W S_new F_ok v ∧ AllCleanVal W S_new F_ok ty

def AllCleanVal (W : World) (S_new : U32 → Bool) (F_ok : Nat → Prop) : CVal → Prop
  | .neutral h args => AllCleanHead W S_new F_ok h ∧ AllCleanSpine W S_new F_ok args
  | .lam d σ b => CleanTerm W S_new F_ok d ∧ CleanTerm W S_new F_ok b ∧ AllCleanEnv W S_new F_ok σ
  | .pi d σ b => CleanTerm W S_new F_ok d ∧ CleanTerm W S_new F_ok b ∧ AllCleanEnv W S_new F_ok σ
  | .lamType d σ b => AllCleanVal W S_new F_ok d ∧ CleanTerm W S_new F_ok b ∧ AllCleanEnv W S_new F_ok σ
  | .sort _ => True
  | .nat _ => True
  | .str _ => StringKnownClean W S_new
  | .unused => True

def AllCleanSpine (W : World) (S_new : U32 → Bool) (F_ok : Nat → Prop) : List CVal → Prop
  | [] => True
  | a :: rest => AllCleanVal W S_new F_ok a ∧ AllCleanSpine W S_new F_ok rest

def AllCleanCells (W : World) (S_new : U32 → Bool) (F_ok : Nat → Prop) : List (Option CVal) → Prop
  | [] => True
  | none :: cs => AllCleanCells W S_new F_ok cs
  | some a :: cs => AllCleanVal W S_new F_ok a ∧ AllCleanCells W S_new F_ok cs

def AllCleanEnv (W : World) (S_new : U32 → Bool) (F_ok : Nat → Prop) : CEnv → Prop
  | .mk _ cs => AllCleanCells W S_new F_ok cs
end

mutual
theorem allCleanHead_toCleanHead {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} :
    ∀ {h : CHead}, AllCleanHead W S_new F_ok h → CleanHead W S_new F_ok h
  | .rigid _ _, h => allCleanVal_toCleanVal h
  | .loc _ _ _ _, ⟨h1, h2, h3⟩ => ⟨h1, allCleanVal_toCleanVal h2, h3⟩
  | .const _ _ _, h => h
  | .proj _ _ _, ⟨h1, h2⟩ => ⟨h1, allCleanVal_toCleanVal h2⟩
  | .stuck _, h => allCleanVal_toCleanVal h
  | .letVal _ _, ⟨hv, hty⟩ => ⟨allCleanVal_toCleanVal hv, allCleanVal_toCleanVal hty⟩

theorem allCleanVal_toCleanVal {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} :
    ∀ {v : CVal}, AllCleanVal W S_new F_ok v → CleanVal W S_new F_ok v
  | .neutral _ _, ⟨h1, h2⟩ => ⟨allCleanHead_toCleanHead h1, allCleanSpine_toCleanSpine h2⟩
  | .lam _ (.mk _ _) _, ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, allCleanCells_toCleanCellsFor _ _ h3, allCleanCells_toCleanCellsFor _ _ h3⟩
  | .pi _ (.mk _ _) _, ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, allCleanCells_toCleanCellsFor _ _ h3, allCleanCells_toCleanCellsFor _ _ h3⟩
  | .lamType _ (.mk _ _) _, ⟨h1, h2, h3⟩ =>
      ⟨allCleanVal_toCleanVal h1, h2, allCleanCells_toCleanCellsFor _ _ h3⟩
  | .sort _, _ => trivial
  | .nat _, _ => trivial
  | .str _, h => h
  | .unused, _ => trivial

theorem allCleanSpine_toCleanSpine {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} :
    ∀ {xs : List CVal}, AllCleanSpine W S_new F_ok xs → CleanSpine W S_new F_ok xs
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨allCleanVal_toCleanVal h1, allCleanSpine_toCleanSpine h2⟩

theorem allCleanCells_toCleanCellsFor {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    (P : Nat → Prop) : ∀ (k : Nat) {cs : List (Option CVal)},
      AllCleanCells W S_new F_ok cs → CleanCellsFor W S_new F_ok P k cs
  | _, [], _ => trivial
  | k, none :: _, h => allCleanCells_toCleanCellsFor P (k + 1) h
  | k, some _ :: _, ⟨h1, h2⟩ => ⟨fun _ => allCleanVal_toCleanVal h1, allCleanCells_toCleanCellsFor P (k + 1) h2⟩
end

mutual
theorem allCleanHead_mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) : ∀ {h : CHead}, AllCleanHead W S_new F₁ h → AllCleanHead W S_new F₂ h
  | .rigid _ _, h => allCleanVal_mono_free hsub h
  | .loc _ _ _ _, ⟨h1, h2, h3⟩ =>
      ⟨hsub _ h1, allCleanVal_mono_free hsub h2, fun e he => (h3 e he).mono_free hsub⟩
  | .const _ _ _, h => h
  | .proj _ _ _, ⟨h1, h2⟩ => ⟨h1, allCleanVal_mono_free hsub h2⟩
  | .stuck _, h => allCleanVal_mono_free hsub h
  | .letVal _ _, ⟨hv, hty⟩ => ⟨allCleanVal_mono_free hsub hv, allCleanVal_mono_free hsub hty⟩

theorem allCleanVal_mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) : ∀ {v : CVal}, AllCleanVal W S_new F₁ v → AllCleanVal W S_new F₂ v
  | .neutral _ _, ⟨h1, h2⟩ => ⟨allCleanHead_mono_free hsub h1, allCleanSpine_mono_free hsub h2⟩
  | .lam _ _ _, ⟨h1, h2, h3⟩ => ⟨h1.mono_free hsub, h2.mono_free hsub, allCleanEnv_mono_free hsub h3⟩
  | .pi _ _ _, ⟨h1, h2, h3⟩ => ⟨h1.mono_free hsub, h2.mono_free hsub, allCleanEnv_mono_free hsub h3⟩
  | .lamType _ _ _, ⟨h1, h2, h3⟩ =>
      ⟨allCleanVal_mono_free hsub h1, h2.mono_free hsub, allCleanEnv_mono_free hsub h3⟩
  | .sort _, _ => trivial
  | .nat _, _ => trivial
  | .str _, h => h
  | .unused, _ => trivial

theorem allCleanSpine_mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) : ∀ {xs : List CVal}, AllCleanSpine W S_new F₁ xs → AllCleanSpine W S_new F₂ xs
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨allCleanVal_mono_free hsub h1, allCleanSpine_mono_free hsub h2⟩

theorem allCleanCells_mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) : ∀ {cs : List (Option CVal)},
      AllCleanCells W S_new F₁ cs → AllCleanCells W S_new F₂ cs
  | [], _ => trivial
  | none :: cs, h => allCleanCells_mono_free (cs := cs) hsub h
  | some _ :: cs, ⟨h1, h2⟩ => ⟨allCleanVal_mono_free hsub h1, allCleanCells_mono_free (cs := cs) hsub h2⟩

theorem allCleanEnv_mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) : ∀ {σ : CEnv}, AllCleanEnv W S_new F₁ σ → AllCleanEnv W S_new F₂ σ
  | .mk _ cs, h => allCleanCells_mono_free (cs := cs) hsub h
end

mutual
theorem maskHead_eq_of_allClean {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} :
    ∀ {h : CHead}, AllCleanHead W S_new F_ok h → maskHead W S_new F_ok h = h
  | .rigid _ _, h => congrArg (CHead.rigid _) (maskVal_eq_of_allClean h)
  | .loc _ _ _ _, ⟨_, h2, _⟩ => congrArg (fun t => CHead.loc _ _ t _) (maskVal_eq_of_allClean h2)
  | .const _ _ _, _ => rfl
  | .proj _ _ _, ⟨_, h2⟩ => congrArg (CHead.proj _ _) (maskVal_eq_of_allClean h2)
  | .stuck _, h => congrArg CHead.stuck (maskVal_eq_of_allClean h)
  | .letVal _ _, ⟨hv, hty⟩ => congrArg₂ CHead.letVal (maskVal_eq_of_allClean hv) (maskVal_eq_of_allClean hty)

theorem maskVal_eq_of_allClean {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} :
    ∀ {v : CVal}, AllCleanVal W S_new F_ok v → maskVal W S_new F_ok v = v
  | .neutral _ _, ⟨h1, h2⟩ =>
      congrArg₂ CVal.neutral (maskHead_eq_of_allClean h1) (maskSpine_eq_of_allClean h2)
  | .lam _ ⟨_, _⟩ _, ⟨_, _, h3⟩ =>
      congrArg (fun cs => CVal.lam _ ⟨_, cs⟩ _) (maskCells_eq_of_allClean h3)
  | .pi _ ⟨_, _⟩ _, ⟨_, _, h3⟩ =>
      congrArg (fun cs => CVal.pi _ ⟨_, cs⟩ _) (maskCells_eq_of_allClean h3)
  | .lamType _ ⟨_, _⟩ _, ⟨h1, _, h3⟩ =>
      congrArg₂ (fun d cs => CVal.lamType d ⟨_, cs⟩ _)
        (maskVal_eq_of_allClean h1) (maskCells_eq_of_allClean h3)
  | .sort _, _ => rfl
  | .nat _, _ => rfl
  | .str _, _ => rfl
  | .unused, _ => rfl

theorem maskSpine_eq_of_allClean {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} :
    ∀ {xs : List CVal}, AllCleanSpine W S_new F_ok xs → maskSpine W S_new F_ok xs = xs
  | [], _ => rfl
  | _ :: _, ⟨h1, h2⟩ =>
      congrArg₂ List.cons (maskVal_eq_of_allClean h1) (maskSpine_eq_of_allClean h2)

theorem maskCells_eq_of_allClean {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} :
    ∀ {cs : List (Option CVal)}, AllCleanCells W S_new F_ok cs → maskCells W S_new F_ok cs = cs
  | [], _ => rfl
  | none :: cs, h => congrArg (List.cons none) (maskCells_eq_of_allClean (cs := cs) h)
  | some a :: cs, ⟨h1, h2⟩ => by
      classical
      have hc : CleanVal W S_new F_ok a := allCleanVal_toCleanVal h1
      simp only [maskCells, decide_eq_true_iff.mpr hc, ↓reduceIte,
        maskVal_eq_of_allClean h1, maskCells_eq_of_allClean (cs := cs) h2]
end

/-- Every free variable in an expression denoted under `φ` maps to `some _` in `φ`, so whenever
`φ` agrees with `ρ.loc`, `CleanTerm W (fun _ => false) (fun idx => (ρ.loc idx).isSome) e` holds
automatically. -/
theorem cleanTerm_of_exprDenotes_free {W : World} {L : LogicalWorld}
    {F : Nat → Prop}
    (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {k m : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m}
    {φ : U32 → Option (Var k)} {e : U32} {e' : Expr L.ζ L.ps.length k}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e')
    (hφF : ∀ fv v, φ fv = some v → F fv.val) :
    CleanTerm W (fun _ => false) F e := by
  refine ⟨fun _ _ => rfl, ?_, fun _ => stringKnownClean_false W⟩
  intro idx hfree
  have haux : ∀ {e0 : U32} {idx0 : Nat}, CTermFrees W.node e0 idx0 →
      ∀ {k0 m0 : Nat} {Ξ0 : Leap.EndStatement.LocalContext L.ζ L.ps.length k0 m0}
        {φ0 : U32 → Option (Var k0)} {r0 : Expr L.ζ L.ps.length k0},
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ0 φ0 e0 r0 →
        (∀ fv v, φ0 fv = some v → F fv.val) → F idx0 := by
    intro e0 idx0 hf
    induction hf with
    | free hc =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | free hc' hφ =>
        rw [← hnd, hc] at hc'; cases hc'
        exact hF0 _ _ hφ
      | bound _ hc' | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _ | pi hc' _ _
      | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | projRecv hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | proj hc' _ _ _ _ _ _ hrec _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
        exact ih hrec hF0
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
      | pi hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | appL hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | app hc' h1 _ => rw [← hnd, hc] at hc'; cases hc'; exact ih h1 hF0
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | lam hc' _ _ | pi hc' _ _
      | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | appR hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | app hc' _ h2 => rw [← hnd, hc] at hc'; cases hc'; exact ih h2 hF0
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | lam hc' _ _ | pi hc' _ _
      | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | lamDom hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | lam hc' h1 _ => rw [← hnd, hc] at hc'; cases hc'; exact ih h1 hF0
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | pi hc' _ _
      | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | lamBody hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | lam hc' _ h2 =>
        rw [← hnd, hc] at hc'; cases hc'
        exact ih h2 fun fv v hfv => by
          cases h0 : φ0 fv with
          | none => simp [liftFree, h0] at hfv
          | some v0 => exact hF0 fv v0 h0
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | pi hc' _ _
      | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | piDom hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | pi hc' h1 _ => rw [← hnd, hc] at hc'; cases hc'; exact ih h1 hF0
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
      | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | piBody hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | pi hc' _ h2 =>
        rw [← hnd, hc] at hc'; cases hc'
        exact ih h2 fun fv v hfv => by
          cases h0 : φ0 fv with
          | none => simp [liftFree, h0] at hfv
          | some v0 => exact hF0 fv v0 h0
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
      | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | letTy hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | letE hc' h1 _ _ => rw [← hnd, hc] at hc'; cases hc'; exact ih h1 hF0
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
      | pi hc' _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | letVal hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | letE hc' _ h2 _ => rw [← hnd, hc] at hc'; cases hc'; exact ih h2 hF0
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
      | pi hc' _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | letBody hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd hF0
      cases hd with
      | letE hc' _ _ h3 =>
        rw [← hnd, hc] at hc'; cases hc'
        exact ih h3 fun fv v hfv => by
          cases h0 : φ0 fv with
          | none => simp [liftFree, h0] at hfv
          | some v0 => exact hF0 fv v0 h0
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
      | pi hc' _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
  exact haux hfree hden hφF

/-! #### CleanVal Monotonicity, Masking Invariants, Outer Padding, and `repC_maskVal_iff` -/

private theorem cleanSpine_mono_step {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop} {n : Nat}
    (ih : ∀ {v : CVal}, sizeOf v ≤ n → CleanVal W S_new F₁ v → CleanVal W S_new F₂ v) :
    ∀ {xs : List CVal}, sizeOf xs ≤ n → CleanSpine W S_new F₁ xs → CleanSpine W S_new F₂ xs
  | [], _, _ => trivial
  | x :: xs, hle, ⟨h1, h2⟩ =>
      ⟨ih (by simp [sizeOf] at hle ⊢; omega) h1,
       cleanSpine_mono_step ih (by simp [sizeOf] at hle ⊢; omega) h2⟩

private theorem cleanCellsFor_mono_step {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    {P : Nat → Prop} {n : Nat}
    (ih : ∀ {v : CVal}, sizeOf v ≤ n → CleanVal W S_new F₁ v → CleanVal W S_new F₂ v) :
    ∀ {k : Nat} (cs : List (Option CVal)), sizeOf cs ≤ n →
      CleanCellsFor W S_new F₁ P k cs → CleanCellsFor W S_new F₂ P k cs
  | _, [], _, _ => trivial
  | _, none :: cs, hle, h =>
      cleanCellsFor_mono_step ih cs (by simp [sizeOf] at hle ⊢; omega) h
  | _, some x :: cs, hle, ⟨h1, h2⟩ =>
      ⟨fun hp => ih (by simp [sizeOf] at hle ⊢; omega) (h1 hp),
       cleanCellsFor_mono_step ih cs (by simp [sizeOf] at hle ⊢; omega) h2⟩

private theorem cleanHead_mono_step {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop} {n : Nat}
    (hsub : ∀ i, F₁ i → F₂ i)
    (ih : ∀ {v : CVal}, sizeOf v ≤ n → CleanVal W S_new F₁ v → CleanVal W S_new F₂ v) :
    ∀ {h : CHead}, sizeOf h ≤ n → CleanHead W S_new F₁ h → CleanHead W S_new F₂ h
  | .rigid _ _, hle, h => ih (by simp [sizeOf] at hle ⊢; omega) h
  | .loc _ _ _ _, hle, ⟨h1, h2, h3⟩ =>
      ⟨hsub _ h1, ih (by simp [sizeOf] at hle ⊢; omega) h2, fun e he => (h3 e he).mono_free hsub⟩
  | .const _ _ _, _, h => h
  | .proj _ _ _, hle, ⟨h1, h2⟩ => ⟨h1, ih (by simp [sizeOf] at hle ⊢; omega) h2⟩
  | .stuck _, hle, h => ih (by simp [sizeOf] at hle ⊢; omega) h
  | .letVal _ _, hle, ⟨hv, hty⟩ =>
      ⟨ih (by simp [sizeOf] at hle ⊢; omega) hv, ih (by simp [sizeOf] at hle ⊢; omega) hty⟩

private theorem cleanVal_mono_free_aux {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) :
    ∀ (n : Nat) {v : CVal}, sizeOf v ≤ n → CleanVal W S_new F₁ v → CleanVal W S_new F₂ v
  | 0, v, hle, _ => by cases v <;> simp [sizeOf] at hle
  | n + 1, .neutral _ _, hle, ⟨h1, h2⟩ =>
      ⟨cleanHead_mono_step hsub (cleanVal_mono_free_aux hsub n) (by simp [sizeOf] at hle ⊢; omega) h1,
       cleanSpine_mono_step (cleanVal_mono_free_aux hsub n) (by simp [sizeOf] at hle ⊢; omega) h2⟩
  | n + 1, .lam _ (.mk _ cs) _, hle, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1.mono_free hsub, h2.mono_free hsub,
       cleanCellsFor_mono_step (cleanVal_mono_free_aux hsub n) cs (by simp [sizeOf] at hle ⊢; omega) h3,
       cleanCellsFor_mono_step (cleanVal_mono_free_aux hsub n) cs (by simp [sizeOf] at hle ⊢; omega) h4⟩
  | n + 1, .pi _ (.mk _ cs) _, hle, ⟨h1, h2, h3, h4⟩ =>
      ⟨h1.mono_free hsub, h2.mono_free hsub,
       cleanCellsFor_mono_step (cleanVal_mono_free_aux hsub n) cs (by simp [sizeOf] at hle ⊢; omega) h3,
       cleanCellsFor_mono_step (cleanVal_mono_free_aux hsub n) cs (by simp [sizeOf] at hle ⊢; omega) h4⟩
  | n + 1, .lamType _ (.mk _ cs) _, hle, ⟨h1, h2, h3⟩ =>
      ⟨cleanVal_mono_free_aux hsub n (by simp [sizeOf] at hle ⊢; omega) h1,
       h2.mono_free hsub,
       cleanCellsFor_mono_step (cleanVal_mono_free_aux hsub n) cs (by simp [sizeOf] at hle ⊢; omega) h3⟩
  | _ + 1, .sort _, _, _ => trivial
  | _ + 1, .nat _, _, _ => trivial
  | _ + 1, .str _, _, h => h
  | _ + 1, .unused, _, _ => trivial

theorem cleanVal_mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) {v : CVal} (hv : CleanVal W S_new F₁ v) : CleanVal W S_new F₂ v :=
  cleanVal_mono_free_aux hsub (sizeOf v) (Nat.le_refl _) hv

theorem cleanHead_mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) {h : CHead} (hh : CleanHead W S_new F₁ h) : CleanHead W S_new F₂ h :=
  cleanHead_mono_step hsub (fun _ hv => cleanVal_mono_free hsub hv) (Nat.le_refl _) hh

theorem cleanSpine_mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) {xs : List CVal} (hxs : CleanSpine W S_new F₁ xs) : CleanSpine W S_new F₂ xs :=
  cleanSpine_mono_step (fun _ hv => cleanVal_mono_free hsub hv) (Nat.le_refl _) hxs

theorem cleanCellsFor_mono_free {W : World} {S_new : U32 → Bool} {F₁ F₂ : Nat → Prop}
    (hsub : ∀ i, F₁ i → F₂ i) {P : Nat → Prop} {k : Nat} (cs : List (Option CVal))
    (hcs : CleanCellsFor W S_new F₁ P k cs) : CleanCellsFor W S_new F₂ P k cs :=
  cleanCellsFor_mono_step (fun _ hv => cleanVal_mono_free hsub hv) cs (Nat.le_refl _) hcs

mutual
theorem maskHead_below {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} {k : Nat} :
    ∀ {h : CHead}, h.Below k → (maskHead W S_new F_ok h).Below k
  | .rigid _ _, .rigid hlt hty => .rigid hlt (maskVal_below hty)
  | .loc _ _ _ _, .loc hty => .loc (maskVal_below hty)
  | .const _ _ _, .const => .const
  | .proj _ _ _, .proj hr => .proj (maskVal_below hr)
  | .stuck _, .stuck hf => .stuck (maskVal_below hf)
  | .letVal _ _, .letVal hv hty => .letVal (maskVal_below hv) (maskVal_below hty)

theorem maskVal_below {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} {k : Nat} :
    ∀ {v : CVal}, v.Below k → (maskVal W S_new F_ok v).Below k
  | .neutral _ _, .neutral hh ha =>
      .neutral (maskHead_below hh) (maskSpine_below ha)
  | .lam _ (.mk _ _) _, .lam (.mk hcs) => .lam (.mk (maskCells_below hcs))
  | .pi _ (.mk _ _) _, .pi (.mk hcs) => .pi (.mk (maskCells_below hcs))
  | .lamType _ (.mk _ _) _, .lamType hd (.mk hcs) =>
      .lamType (maskVal_below hd) (.mk (maskCells_below hcs))
  | .sort _, .sort => .sort
  | .nat _, .nat => .nat
  | .str _, .str => .str
  | .unused, .unused => .unused

theorem maskSpine_below {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} {k : Nat} :
    ∀ {xs : List CVal}, (∀ a ∈ xs, a.Below k) →
      ∀ a ∈ maskSpine W S_new F_ok xs, a.Below k
  | [], _, _, ha => by cases ha
  | x :: xs, h, a, ha => by
      simp only [maskSpine, List.mem_cons] at ha
      rcases ha with rfl | hmem
      · exact maskVal_below (h x List.mem_cons_self)
      · exact maskSpine_below (fun y hy => h y (List.mem_cons_of_mem _ hy)) a hmem

theorem maskCells_below {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} {k : Nat} :
    ∀ {cs : List (Option CVal)}, (∀ a, some a ∈ cs → a.Below k) →
      ∀ a, some a ∈ maskCells W S_new F_ok cs → a.Below k
  | [], _, _, ha => by cases ha
  | none :: cs, h, a, ha => by
      simp only [maskCells, List.mem_cons] at ha
      rcases ha with h1 | hmem
      · cases h1
      · exact maskCells_below (fun b hb => h b (List.mem_cons_of_mem _ hb)) a hmem
  | some x :: cs, h, a, ha => by
      simp only [maskCells, List.mem_cons] at ha
      rcases ha with h1 | hmem
      · split at h1
        · cases Option.some.inj h1
          exact maskVal_below (h x List.mem_cons_self)
        · cases h1
      · exact maskCells_below (fun b hb => h b (List.mem_cons_of_mem _ hb)) a hmem
end

mutual
theorem cHeadNames_of_maskHead {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {node : U32 → Option expr_ast.Node} {c : U32} :
    ∀ {h : CHead}, CHeadNames node (maskHead W S_new F_ok h) c → CHeadNames node h c
  | .rigid _ _, hnm => by cases hnm with | rigid h1 => exact .rigid (cValNames_of_maskVal h1)
  | .loc _ _ _ _, hnm => by
      cases hnm with
      | locTy h1 => exact .locTy (cValNames_of_maskVal h1)
      | locVal h1 => exact .locVal h1
  | .const _ _ _, hnm => hnm
  | .proj _ _ _, hnm => by
      cases hnm with
      | projOwner => exact .projOwner
      | projRecv h1 => exact .projRecv (cValNames_of_maskVal h1)
  | .stuck _, hnm => by
      cases hnm with
      | stuck h1 => exact .stuck (cValNames_of_maskVal h1)
  | .letVal _ _, hnm => by
      cases hnm with
      | letVal h1 => exact .letVal (cValNames_of_maskVal h1)
      | letTy h1 => exact .letTy (cValNames_of_maskVal h1)

theorem cValNames_of_maskVal {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {node : U32 → Option expr_ast.Node} {c : U32} :
    ∀ {v : CVal}, CValNames node (maskVal W S_new F_ok v) c → CValNames node v c
  | .neutral _ _, hnm => by
      cases hnm with
      | neuHead h1 => exact .neuHead (cHeadNames_of_maskHead h1)
      | neuSpine hmem h1 =>
        obtain ⟨b, hb, hbnm⟩ := cSpineNames_of_maskSpine hmem h1
        exact .neuSpine hb hbnm
  | .lam _ (.mk _ _) _, hnm => by
      cases hnm with
      | lamDom h1 => exact .lamDom h1
      | lamBody h1 => exact .lamBody h1
      | lamEnv h1 =>
        cases h1 with | cell hmem h2 =>
        obtain ⟨b, hb, hbnm⟩ := cCellsNames_of_maskCells hmem h2
        exact .lamEnv (.cell hb hbnm)
  | .pi _ (.mk _ _) _, hnm => by
      cases hnm with
      | piDom h1 => exact .piDom h1
      | piBody h1 => exact .piBody h1
      | piEnv h1 =>
        cases h1 with | cell hmem h2 =>
        obtain ⟨b, hb, hbnm⟩ := cCellsNames_of_maskCells hmem h2
        exact .piEnv (.cell hb hbnm)
  | .lamType _ (.mk _ _) _, hnm => by
      cases hnm with
      | lamTypeDom h1 => exact .lamTypeDom (cValNames_of_maskVal h1)
      | lamTypeBody h1 => exact .lamTypeBody h1
      | lamTypeEnv h1 =>
        cases h1 with | cell hmem h2 =>
        obtain ⟨b, hb, hbnm⟩ := cCellsNames_of_maskCells hmem h2
        exact .lamTypeEnv (.cell hb hbnm)
  | .sort _, hnm => by cases hnm
  | .nat _, hnm => by cases hnm
  | .str _, hnm => by cases hnm
  | .unused, hnm => by cases hnm

theorem cSpineNames_of_maskSpine {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {node : U32 → Option expr_ast.Node} {c : U32} :
    ∀ {xs : List CVal} {a : CVal},
      a ∈ maskSpine W S_new F_ok xs → CValNames node a c → ∃ b ∈ xs, CValNames node b c
  | [], _, hmem, _ => by cases hmem
  | x :: xs, a, hmem, hnm => by
      simp only [maskSpine, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact ⟨x, List.mem_cons_self, cValNames_of_maskVal hnm⟩
      · obtain ⟨b, hb, hbnm⟩ := cSpineNames_of_maskSpine hrest hnm
        exact ⟨b, List.mem_cons_of_mem _ hb, hbnm⟩

theorem cCellsNames_of_maskCells {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {node : U32 → Option expr_ast.Node} {c : U32} :
    ∀ {cs : List (Option CVal)} {a : CVal},
      some a ∈ maskCells W S_new F_ok cs → CValNames node a c → ∃ b, some b ∈ cs ∧ CValNames node b c
  | [], _, hmem, _ => by cases hmem
  | none :: cs, a, hmem, hnm => by
      simp only [maskCells, List.mem_cons] at hmem
      rcases hmem with h1 | hrest
      · cases h1
      · obtain ⟨b, hb, hbnm⟩ := cCellsNames_of_maskCells hrest hnm
        exact ⟨b, List.mem_cons_of_mem _ hb, hbnm⟩
  | some x :: cs, a, hmem, hnm => by
      simp only [maskCells, List.mem_cons] at hmem
      rcases hmem with h1 | hrest
      · split at h1
        · cases Option.some.inj h1
          exact ⟨x, List.mem_cons_self, cValNames_of_maskVal hnm⟩
        · cases h1
      · obtain ⟨b, hb, hbnm⟩ := cCellsNames_of_maskCells hrest hnm
        exact ⟨b, List.mem_cons_of_mem _ hb, hbnm⟩
end

/-- Every declaration name of a denoting term resolves in the binding table. -/
theorem resolve_of_exprDenotes_names {W : World} {L : LogicalWorld}
    (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {k m : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m}
    {φ : U32 → Option (Var k)} {e : U32} {e' : Expr L.ζ L.ps.length k}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e')
    {c : U32} (hcn : CTermNames W.node e c) : ∃ occ, L.B.resolve c = some occ := by
  have haux : ∀ {e0 c0 : U32}, CTermNames W.node e0 c0 →
      ∀ {k0 m0 : Nat} {Ξ0 : Leap.EndStatement.LocalContext L.ζ L.ps.length k0 m0}
        {φ0 : U32 → Option (Var k0)} {r0 : Expr L.ζ L.ps.length k0},
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ0 φ0 e0 r0 →
        ∃ occ, L.B.resolve c0 = some occ := by
    intro e0 c0 hf
    induction hf with
    | const hc =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | const hc' hres _ _ _ => rw [← hnd, hc] at hc'; cases hc'; exact ⟨_, hres⟩
      | bound _ hc' | free hc' _ | sort hc' _ | app hc' _ _ | lam hc' _ _ | pi hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | projOwner hc =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | proj hc' hres _ _ _ _ _ _ _ _ _ => rw [← hnd, hc] at hc'; cases hc'; exact ⟨_, hres⟩
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _ | pi hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | projRecv hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | proj hc' _ _ _ _ _ _ hrec _ _ _ => rw [← hnd, hc] at hc'; cases hc'; exact ih hrec
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _ | pi hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | appL hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | app hc' h1 _ => rw [← hnd, hc] at hc'; cases hc'; exact ih h1
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | lam hc' _ _ | pi hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | appR hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | app hc' _ h2 => rw [← hnd, hc] at hc'; cases hc'; exact ih h2
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | lam hc' _ _ | pi hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | lamDom hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | lam hc' h1 _ => rw [← hnd, hc] at hc'; cases hc'; exact ih h1
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | pi hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | lamBody hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | lam hc' _ h2 => rw [← hnd, hc] at hc'; cases hc'; exact ih h2
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | pi hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | piDom hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | pi hc' h1 _ => rw [← hnd, hc] at hc'; cases hc'; exact ih h1
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | piBody hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | pi hc' _ h2 => rw [← hnd, hc] at hc'; cases hc'; exact ih h2
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | letTy hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | letE hc' h1 _ _ => rw [← hnd, hc] at hc'; cases hc'; exact ih h1
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _ | pi hc' _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | letVal hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | letE hc' _ h2 _ => rw [← hnd, hc] at hc'; cases hc'; exact ih h2
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _ | pi hc' _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
    | letBody hc _ ih =>
      intro k0 m0 Ξ0 φ0 r0 hd
      cases hd with
      | letE hc' _ _ h3 => rw [← hnd, hc] at hc'; cases hc'; exact ih h3
      | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _ | pi hc' _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [← hnd, hc] at hc'; cases hc'
  exact haux hcn hden

/-- A string reachable in the term DAG is a literal at the string gate. -/
theorem CTermHasStr.termHasLit {node : U32 → Option expr_ast.Node} {e : U32}
    (lit : CTermHasStr node e) : TermHasLit node strGate e := by
  induction lit with
  | str cell => exact .str rfl cell
  | projRecv cell _ ih => exact .projRecv cell ih
  | appL cell _ ih => exact .appL cell ih
  | appR cell _ ih => exact .appR cell ih
  | lamDom cell _ ih => exact .lamDom cell ih
  | lamBody cell _ ih => exact .lamBody cell ih
  | piDom cell _ ih => exact .piDom cell ih
  | piBody cell _ ih => exact .piBody cell ih
  | letTy cell _ ih => exact .letTy cell ih
  | letVal cell _ ih => exact .letVal cell ih
  | letBody cell _ ih => exact .letBody cell ih

/-- A natural number reachable in the term DAG is a literal at the natural number gate. -/
theorem CTermHasNat.termHasLit {node : U32 → Option expr_ast.Node} {e : U32}
    (lit : CTermHasNat node e) : TermHasLit node ⟨true, false⟩ e := by
  induction lit with
  | nat cell => exact .nat rfl cell
  | projRecv cell _ ih => exact .projRecv cell ih
  | appL cell _ ih => exact .appL cell ih
  | appR cell _ ih => exact .appR cell ih
  | lamDom cell _ ih => exact .lamDom cell ih
  | lamBody cell _ ih => exact .lamBody cell ih
  | piDom cell _ ih => exact .piDom cell ih
  | piBody cell _ ih => exact .piBody cell ih
  | letTy cell _ ih => exact .letTy cell ih
  | letVal cell _ ih => exact .letVal cell ih
  | letBody cell _ ih => exact .letBody cell ih

private theorem former_sort_clean {W : World} {S : U32 → Bool} {F : Nat → Prop} {s l : U32}
    (cell : W.node s = some (.«Sort» l)) : CleanTerm W S F s := by
  refine ⟨fun _ h => ?_, fun _ h => ?_, fun h => ?_⟩ <;> cases h <;> simp_all only [reduceCtorEq, Option.some.injEq]

/-- Full inference of a term containing a string literal requires the string type schema. -/
theorem Replays.inferFull_stringSchema {W : World} {T : LocalTable} {Δ : Ctx} {e : U32}
    {τ : CVal} (h : Replays W T Δ (.infer .full CEnv.empty e τ))
    (lit : TermHasLit W.node strGate e) : ∃ i, W.StringTypeSchema i := by
  rcases Derives.inferFullLit (g := strGate) h.derives_current lit with ⟨eq, -⟩ | ⟨-, schema⟩
  · cases eq
  · exact schema

private theorem whnf_input_string_clean {W : World} {T : LocalTable} {Δ : Ctx} {e w : U32}
    {S : U32 → Bool} (h : WhnfCert W T Δ e w)
    (guard : (∃ i, W.StringTypeSchema i) → StringKnownClean W S) :
    CTermHasStr W.node e → StringKnownClean W S := by
  obtain ⟨_, _, _, _, _, _, inf, -⟩ := h
  exact fun lit => guard (inf.inferFull_stringSchema lit.termHasLit)

/-- A denoting term whose bound frees are allowed by `F`, whose resolved names avoid `S`, is clean
for `S` when a reachable string literal implies the string builtins avoid `S`. -/
theorem cleanTerm_of_exprDenotes {W : World} {L : LogicalWorld} {F : Nat → Prop} {S : U32 → Bool}
    (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {k m : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m}
    {φ : U32 → Option (Var k)} {e : U32} {e' : Expr L.ζ L.ps.length k}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e')
    (hφF : ∀ fv v, φ fv = some v → F fv.val)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false) (hStr : CTermHasStr W.node e → StringKnownClean W S) :
    CleanTerm W S F e :=
  ⟨fun c hc => by
    obtain ⟨occ, h⟩ := resolve_of_exprDenotes_names hnd hden hc
    exact hRes c occ h, (cleanTerm_of_exprDenotes_free hnd hden hφF).2.1, hStr⟩

mutual
/-- The names of a masked clean head avoid `S`. -/
theorem cHeadNames_maskHead_clean {W : World} {S : U32 → Bool} {F : Nat → Prop} {c : U32} :
    ∀ {h : CHead}, CleanHead W S F h → CHeadNames W.node (maskHead W S F h) c → S c = false
  | .rigid _ _, hc, hnm => by cases hnm with | rigid h1 => exact cValNames_maskVal_clean hc h1
  | .loc _ _ _ _, hc, hnm => by
      cases hnm with
      | locTy h1 => exact cValNames_maskVal_clean hc.2.1 h1
      | locVal h1 => exact (hc.2.2 _ rfl).1 _ h1
  | .const _ _ _, hc, hnm => by cases hnm; exact hc
  | .proj _ _ _, hc, hnm => by
      cases hnm with
      | projOwner => exact hc.1
      | projRecv h1 => exact cValNames_maskVal_clean hc.2 h1
  | .stuck _, hc, hnm => by
      cases hnm with
      | stuck h1 => exact cValNames_maskVal_clean hc h1
  | .letVal _ _, hc, hnm => by
      cases hnm with
      | letVal h1 => exact cValNames_maskVal_clean hc.1 h1
      | letTy h1 => exact cValNames_maskVal_clean hc.2 h1

/-- The names of a masked clean value avoid `S`: masking drops every captured cell that is not clean. -/
theorem cValNames_maskVal_clean {W : World} {S : U32 → Bool} {F : Nat → Prop} {c : U32} :
    ∀ {v : CVal}, CleanVal W S F v → CValNames W.node (maskVal W S F v) c → S c = false
  | .neutral _ _, hc, hnm => by
      cases hnm with
      | neuHead h1 => exact cHeadNames_maskHead_clean hc.1 h1
      | neuSpine hmem h1 => exact cSpineNames_maskSpine_clean hc.2 hmem h1
  | .lam _ (.mk _ _) _, hc, hnm => by
      cases hnm with
      | lamDom h1 => exact hc.1.1 _ h1
      | lamBody h1 => exact hc.2.1.1 _ h1
      | lamEnv h1 => cases h1 with | cell hmem h2 => exact cCellsNames_maskCells_clean hmem h2
  | .pi _ (.mk _ _) _, hc, hnm => by
      cases hnm with
      | piDom h1 => exact hc.1.1 _ h1
      | piBody h1 => exact hc.2.1.1 _ h1
      | piEnv h1 => cases h1 with | cell hmem h2 => exact cCellsNames_maskCells_clean hmem h2
  | .lamType _ (.mk _ _) _, hc, hnm => by
      cases hnm with
      | lamTypeDom h1 => exact cValNames_maskVal_clean hc.1 h1
      | lamTypeBody h1 => exact hc.2.1.1 _ h1
      | lamTypeEnv h1 => cases h1 with | cell hmem h2 => exact cCellsNames_maskCells_clean hmem h2
  | .sort _, _, hnm => by cases hnm
  | .nat _, _, hnm => by cases hnm
  | .str _, _, hnm => by cases hnm
  | .unused, _, hnm => by cases hnm

theorem cSpineNames_maskSpine_clean {W : World} {S : U32 → Bool} {F : Nat → Prop} {c : U32} :
    ∀ {xs : List CVal} {a : CVal}, CleanSpine W S F xs → a ∈ maskSpine W S F xs →
      CValNames W.node a c → S c = false
  | [], _, _, hmem, _ => by cases hmem
  | x :: xs, a, hc, hmem, hnm => by
      simp only [maskSpine, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact cValNames_maskVal_clean hc.1 hnm
      · exact cSpineNames_maskSpine_clean hc.2 hrest hnm

theorem cCellsNames_maskCells_clean {W : World} {S : U32 → Bool} {F : Nat → Prop} {c : U32} :
    ∀ {cs : List (Option CVal)} {a : CVal}, some a ∈ maskCells W S F cs → CValNames W.node a c → S c = false
  | [], _, hmem, _ => by cases hmem
  | none :: cs, a, hmem, hnm => by
      simp only [maskCells, List.mem_cons] at hmem
      rcases hmem with h1 | hrest
      · cases h1
      · exact cCellsNames_maskCells_clean hrest hnm
  | some x :: cs, a, hmem, hnm => by
      simp only [maskCells, List.mem_cons] at hmem
      rcases hmem with h1 | hrest
      · split at h1
        · rename_i hx
          cases Option.some.inj h1
          exact cValNames_maskVal_clean (@of_decide_eq_true _ (Classical.propDecidable _) hx) hnm
        · cases h1
      · exact cCellsNames_maskCells_clean hrest hnm
end

theorem maskSpine_getElem {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop} :
    ∀ (xs : List CVal) (i : Nat) (hi : i < xs.length),
      (maskSpine W S_new F_ok xs)[i]'(by rw [maskSpine_length]; exact hi) =
        maskVal W S_new F_ok (xs[i]'hi)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => maskSpine_getElem xs i (Nat.lt_of_succ_lt_succ hi)

/-- Every expression denoted at depth `k` avoids all bound indices `j ≥ k`. -/
theorem avoids_of_exprDenotes_ge {W : World} {L : LogicalWorld}
    (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {ps : List U32} {hnodup : ps.Nodup} {k m : Nat}
    {Ξ : Leap.EndStatement.LocalContext L.ζ ps.length k m} {φ : U32 → Option (Var k)}
    {e : U32} {t : Expr L.ζ ps.length k}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps hnodup Ξ φ e t) :
    ∀ j, k ≤ j → Avoids W e j := by
  induction hden with
  | bound hlt hc =>
    intro j hj
    exact .bound (by rw [hnd]; exact hc) (by omega)
  | free hc _ => intro j _; exact .free (by rw [hnd]; exact hc)
  | sort hc _ => intro j _; exact .sort (by rw [hnd]; exact hc)
  | const hc _ _ _ _ => intro j _; exact .const (by rw [hnd]; exact hc)
  | natLit hc _ => intro j _; exact .nat (by rw [hnd]; exact hc)
  | strLit hc _ => intro j _; exact .str (by rw [hnd]; exact hc)
  | app hc _ _ ih1 ih2 => intro j hj; exact .app (by rw [hnd]; exact hc) (ih1 j hj) (ih2 j hj)
  | lam hc _ _ ih1 ih2 =>
    intro j hj; exact .lam (by rw [hnd]; exact hc) (ih1 j hj) (ih2 (j + 1) (by omega))
  | pi hc _ _ ih1 ih2 =>
    intro j hj; exact .pi (by rw [hnd]; exact hc) (ih1 j hj) (ih2 (j + 1) (by omega))
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro j hj; exact .letE (by rw [hnd]; exact hc) (ih1 j hj) (ih2 j hj) (ih3 (j + 1) (by omega))
  | proj hc _ _ _ _ _ _ _ _ _ _ ih =>
    intro j hj; exact .proj (by rw [hnd]; exact hc) (ih j hj)

/-- Prepend one dummy outermost variable `(.sort .zero)` to a `LocalTele`. -/
private def padOneTele {ζ : Sigs} {ℓ : Nat} :
    {n m : Nat} → Leap.EndStatement.LocalContext ζ ℓ n m → Leap.EndStatement.LocalContext ζ ℓ (n + 1) (m + 1)
  | _, _, .nil => LocalContext.nil.snocVar (.sort .zero)
  | _, _, .snocVar Ξ A => (padOneTele Ξ).snocVar (A.wkFrom 0)
  | _, _, .snocLet Ξ A v => (padOneTele Ξ).snocLet (A.wkFrom 0) (v.wkFrom 0)

private theorem padOne_letSubst {ζ : Sigs} {ℓ : Nat} :
    ∀ {n m : Nat} (Ξ : Leap.EndStatement.LocalContext ζ ℓ n m) (v : Var n),
      (padOneTele Ξ).letSubst (Ren.wkFrom 0 v) = (Ξ.letSubst v).wkFrom 0
  | _, _, .nil, v => Fin.elim0 v
  | n + 1, m + 1, .snocVar Ξ A, v => by
    cases v using Fin.lastCases with
    | last =>
      have h1 : Ren.wkFrom 0 (Fin.last n) = Fin.last (n + 1) := by
        apply Fin.ext; simp [Ren.wkFrom, Fin.last]
      rw [h1]
      simp only [padOneTele, LocalContext.letSubst, Subst.lift_last, Expr.wkFrom_var,
        Nat.not_lt_zero, ↓reduceIte]
      exact congrArg Expr.var (Fin.ext (by simp [Fin.last]))
    | cast v0 =>
      have h1 : Ren.wkFrom 0 v0.castSucc = (Ren.wkFrom 0 v0).castSucc := by
        apply Fin.ext; simp [Ren.wkFrom]
      rw [h1]
      simp only [padOneTele, LocalContext.letSubst, Subst.lift_castSucc]
      rw [padOne_letSubst Ξ v0, Expr.wk_wkFrom (Nat.zero_le _)]
  | n + 1, m, .snocLet Ξ A t, v => by
    cases v using Fin.lastCases with
    | last =>
      have h1 : Ren.wkFrom 0 (Fin.last n) = Fin.last (n + 1) := by
        apply Fin.ext; simp [Ren.wkFrom, Fin.last]
      rw [h1]
      simp only [padOneTele, LocalContext.letSubst, Subst.extend_last]
      rw [Expr.wkFrom, Expr.rename_subst, Expr.subst_wkFrom]
      congr 1; funext w; exact padOne_letSubst Ξ w
    | cast v0 =>
      have h1 : Ren.wkFrom 0 v0.castSucc = (Ren.wkFrom 0 v0).castSucc := by
        apply Fin.ext; simp [Ren.wkFrom]
      rw [h1]
      simp only [padOneTele, LocalContext.letSubst, Subst.extend_castSucc]
      exact padOne_letSubst Ξ v0

private theorem expr_wkFrom0_subst_padOne {ζ : Sigs} {ℓ n m : Nat}
    (Ξ : Leap.EndStatement.LocalContext ζ ℓ n m) (e : Expr ζ ℓ n) :
    (e.wkFrom 0).subst (padOneTele Ξ).letSubst = (e.subst Ξ.letSubst).wkFrom 0 := by
  rw [Expr.wkFrom, Expr.rename_subst, Expr.subst_wkFrom]
  congr 1; funext w; exact padOne_letSubst Ξ w

private theorem padOne_toCtx {ζ : Sigs} {ℓ : Nat} :
    ∀ {n m : Nat} (Ξ : Leap.EndStatement.LocalContext ζ ℓ n m),
      (padOneTele Ξ).toCtx = Metalean.Ctx.insert .nil (.sort .zero) Ξ.toCtx
  | _, _, .nil => rfl
  | _, _, .snocVar Ξ A => by
    simp only [padOneTele, LocalContext.toCtx, padOne_toCtx Ξ,
      expr_wkFrom0_subst_padOne Ξ A, Metalean.Ctx.insert, Metalean.Ctx.wkFrom]
    rfl
  | _, _, .snocLet Ξ A v => by
    simp only [padOneTele, LocalContext.toCtx, padOne_toCtx Ξ]

private theorem liftFree_shiftOne {n : Nat} (φ : U32 → Option (Var n)) :
    (fun fv => (liftFree φ fv).map (Ren.wkFrom 0)) =
      liftFree (fun fv => (φ fv).map (Ren.wkFrom 0)) := by
  funext fv
  simp only [liftFree]
  cases φ fv with
  | none => rfl
  | some v =>
    simp only [Option.map_some, Option.some.injEq]
    apply Fin.ext; simp [Ren.wkFrom]

private theorem padOne_ind_type {ζ : Sigs} {ℓ n m : Nat} {ι : IndSig}
    (Ξ : Leap.EndStatement.LocalContext ζ ℓ n m) (η : Head ζ (.inductive ι)) (sort : Fin ι.nsorts)
    (ls : Fin ι.nlevels → Level ℓ) (ps : Fin ι.nparams → Expr ζ ℓ n)
    (empty : IsEmpty (Fin (ι.nindices sort))) :
    (Expr.ind η sort ls (fun p => (ps p).subst Ξ.letSubst) empty.elim).wkFrom 0 =
      Expr.ind η sort ls (fun p => ((ps p).wkFrom 0).subst (padOneTele Ξ).letSubst) empty.elim := by
  have params := funext fun p => (expr_wkFrom0_subst_padOne Ξ (ps p)).symm
  have indices : (fun i => (empty.elim i : Expr ζ ℓ m).wkFrom 0) = empty.elim :=
    funext empty.elim
  exact congrArg₂ (Expr.ind η sort ls) params indices

private theorem exprDenotes_padOne {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e t) :
    ExprDenotes E K B nodes levels ps hnodup (padOneTele Ξ)
      (fun fv => (φ fv).map (Ren.wkFrom 0)) e (t.wkFrom 0) := by
  induction h with
  | bound hlt hc =>
    rename_i n0 m0 Ξ0 φ0 e0 idx
    have hvar : (Expr.var ⟨n0 - 1 - idx.val, by omega⟩ : Expr ζ ps.length n0).wkFrom 0 =
        .var ⟨n0 + 1 - 1 - idx.val, by omega⟩ := by
      rw [Expr.wkFrom_var]
      simp only [Nat.not_lt_zero, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp; omega
    rw [hvar]
    exact .bound (by omega) hc
  | free hc hφ =>
    rw [Expr.wkFrom_var]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact .free hc (by simp [hφ, Ren.wkFrom])
  | sort hc hu => exact .sort hc hu
  | const hc hres hco hls hden =>
    rw [Expr.wkFrom, Expr.wkClosed_rename]
    exact .const hc hres hco hls hden
  | natLit hc hl =>
    rw [Expr.wkFrom, Expr.wkClosed_rename]
    exact .natLit hc hl
  | strLit hc hl =>
    rw [Expr.wkFrom, Expr.wkClosed_rename]
    exact .strLit hc hl
  | app hc _ _ ih1 ih2 => exact .app hc ih1 ih2
  | lam hc _ _ ih1 ih2 =>
    rw [Expr.wkFrom_lam (Nat.zero_le _)]
    exact .lam hc ih1 (by simpa only [padOneTele, liftFree_shiftOne] using ih2)
  | pi hc _ _ ih1 ih2 =>
    rw [Expr.wkFrom_forallE (Nat.zero_le _)]
    exact .pi hc ih1 (by simpa only [padOneTele, liftFree_shiftOne] using ih2)
  | @letE n0 m0 Ξ0 φ0 e0 t0 v0 b0 t' v' b' hc _ _ _ ih1 ih2 ih3 =>
    have hlet : (Expr.letE t' v' b' : Expr ζ ps.length n0).wkFrom 0 =
        .letE (t'.wkFrom 0) (v'.wkFrom 0) (b'.wkFrom 0) := by
      simp [Expr.wkFrom, Ren.wkFrom_lift 0 (Nat.zero_le _)]
    rw [hlet]
    exact .letE hc ih1 ih2 (by simpa only [padOneTele, liftFree_shiftOne] using ih3)
  | proj hc hres hco hdec huniq hlt hfld hs hty hst hgp ih =>
    rename_i ι η n0 m0 Ξ0 φ0 e0 owner idx s s' occ sSort c hi ls v ps_raw fieldIdx d
    rw [Expr.wkFrom, Metalean.Checker.Value.canonicalProjTerm_rename]
    refine .proj hc hres hco hdec huniq hlt hfld ih ?_ hst hgp
    have hwk := DefeqR.wkFrom (Γ₀ := .nil) (Δ := Ξ0.toCtx) (.sort .zero)
      (by rw [Tele.nil_append]; exact hty)
    rw [← padOne_toCtx Ξ0, ← expr_wkFrom0_subst_padOne Ξ0 s',
      padOne_ind_type Ξ0 η sSort ls ps_raw hi] at hwk
    exact hwk

private theorem exprProjTeleOK_padOne {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {ℓ n : Nat}
    {e : U32} {t : Expr ζ ℓ n}
    (h : ExprProjTeleOK E B nodes e t) :
    ExprProjTeleOK E B nodes e (t.wkFrom 0) := by
  induction h with
  | bound hc => rw [Expr.wkFrom_var]; simp only [Nat.not_lt_zero, ↓reduceIte]; exact .bound hc
  | free hc => rw [Expr.wkFrom_var]; simp only [Nat.not_lt_zero, ↓reduceIte]; exact .free hc
  | sort hc => exact .sort hc
  | const hc => exact .const hc
  | natLit hc => exact .natLit hc
  | strLit hc => exact .strLit hc
  | app hc _ _ ih1 ih2 => exact .app hc ih1 ih2
  | lam hc _ _ ih1 ih2 => rw [Expr.wkFrom_lam (Nat.zero_le _)]; exact .lam hc ih1 ih2
  | pi hc _ _ ih1 ih2 => rw [Expr.wkFrom_forallE (Nat.zero_le _)]; exact .pi hc ih1 ih2
  | @letE ℓ0 n0 e0 t0 v0 b0 t' v' b' hc _ _ _ ih1 ih2 ih3 =>
    have hlet : (Expr.letE t' v' b' : Expr ζ ℓ0 n0).wkFrom 0 =
        .letE (t'.wkFrom 0) (v'.wkFrom 0) (b'.wkFrom 0) := by
      simp [Expr.wkFrom, Ren.wkFrom_lift 0 (Nat.zero_le _)]
    rw [hlet]; exact .letE hc ih1 ih2 ih3
  | proj hc hres hco hdec huniq hlt hfld _ hpp ih =>
    rw [Expr.wkFrom, Metalean.Checker.Value.canonicalProjTerm_rename]
    exact .proj hc hres hco hdec huniq hlt hfld ih hpp

private def padSubstOne {ζ : Sigs} {ℓ k n : Nat} (sub : Subst ζ ℓ k n) : Subst ζ ℓ (k + 1) n :=
  fun v => if h : v.val = 0 then .sort .zero else sub ⟨v.val - 1, by omega⟩

private theorem padSubstOne_wkFrom0 {ζ : Sigs} {ℓ k n : Nat}
    (sub : Subst ζ ℓ k n) (v : Var k) :
    padSubstOne sub (Ren.wkFrom 0 v) = sub v := by
  simp [padSubstOne, Ren.wkFrom]

private theorem padSubstOne_envTyped {ζ : Sigs} {E : Env ζ} {ℓ k n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} {sub : Subst ζ ℓ k n}
    (h : Metalean.Checker.Value.EnvTyped E Γ sub) :
    Metalean.Checker.Value.EnvTyped E Γ (padSubstOne sub) := by
  intro v
  dsimp only [padSubstOne]
  split
  · exact ⟨.sort .one, .sortDF⟩
  · exact h _

private theorem padSubstOne_subst_wkFrom0 {ζ : Sigs} {ℓ k n : Nat}
    (sub : Subst ζ ℓ k n) (e : Expr ζ ℓ k) :
    (e.wkFrom 0).subst (padSubstOne sub) = e.subst sub := by
  rw [Expr.wkFrom, Expr.rename_subst]
  exact congrArg (fun σ => e.subst σ) (funext (padSubstOne_wkFrom0 sub))

private theorem padSubstOne_lift_subst_wkFrom0 {ζ : Sigs} {ℓ k n : Nat}
    (sub : Subst ζ ℓ k n) (e : Expr ζ ℓ (k + 1)) :
    (e.wkFrom 0).subst (padSubstOne sub).lift = e.subst sub.lift := by
  rw [Expr.wkFrom, Expr.rename_subst]
  refine congrArg (fun σ => e.subst σ) (funext fun v => ?_)
  change (padSubstOne sub).lift (Ren.wkFrom 0 v) = sub.lift v
  cases v using Fin.lastCases with
  | last =>
    have h1 : Ren.wkFrom 0 (Fin.last k) = Fin.last (k + 1) := by
      apply Fin.ext; simp [Ren.wkFrom, Fin.last]
    rw [h1, Subst.lift_last, Subst.lift_last]
  | cast v0 =>
    have h1 : Ren.wkFrom 0 v0.castSucc = (Ren.wkFrom 0 v0).castSucc := by
      apply Fin.ext; simp [Ren.wkFrom]
    rw [h1, Subst.lift_castSucc, Subst.lift_castSucc, padSubstOne_wkFrom0]

private theorem lam_pad_exists {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {ps₀ : List U32} {hnd₀ : ps₀.Nodup} {dom body : U32}
    {k m : Nat} {Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m}
    {φ : U32 → Option (Var k)} {ls : Param ps₀.length → Level L.ps.length}
    {sub : Subst L.ζ L.ps.length k n} {d : Expr L.ζ ps₀.length k} {b : Expr L.ζ ps₀.length (k + 1)}
    (hEnvTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hFree : FreeMapSound ρ.loc φ sub)
    (hdD : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ dom d)
    (hdP : ExprProjTeleOK L.E L.B L.nodes dom d)
    (hbD : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ (Ξ.snocVar d) (liftFree φ) body b)
    (hbP : ExprProjTeleOK L.E L.B L.nodes body b) :
    ∀ p : Nat,
      ∃ (Ξ' : Leap.EndStatement.LocalContext L.ζ ps₀.length (k + p) (m + p))
        (φ' : U32 → Option (Var (k + p)))
        (sub' : Subst L.ζ L.ps.length (k + p) n)
        (d' : Expr L.ζ ps₀.length (k + p))
        (b' : Expr L.ζ ps₀.length (k + p + 1)),
        Metalean.Checker.Value.EnvTyped L.E Γ sub' ∧
        FreeMapSound ρ.loc φ' sub' ∧
        (∀ i (hi : i < k), sub' ⟨(k + p) - 1 - i, by omega⟩ = sub ⟨k - 1 - i, by omega⟩) ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ' φ' dom d' ∧
        ExprProjTeleOK L.E L.B L.nodes dom d' ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ (Ξ'.snocVar d') (liftFree φ') body b' ∧
        ExprProjTeleOK L.E L.B L.nodes body b' ∧
        (d'{ls}).subst sub' = (d{ls}).subst sub ∧
        (b'{ls}).subst sub'.lift = (b{ls}).subst sub.lift := by
  intro p
  induction p with
  | zero => exact ⟨Ξ, φ, sub, d, b, hEnvTy, hFree, fun _ _ => rfl, hdD, hdP, hbD, hbP, rfl, rfl⟩
  | succ p ih =>
    obtain ⟨Ξ', φ', sub', d', b', hET', hF', hSub', hdD', hdP', hbD', hbP', hEqD, hEqB⟩ := ih
    refine ⟨padOneTele Ξ', fun fv => (φ' fv).map (Ren.wkFrom 0), padSubstOne sub', d'.wkFrom 0, b'.wkFrom 0,
      padSubstOne_envTyped hET', ?_, ?_,
      exprDenotes_padOne hdD', exprProjTeleOK_padOne hdP',
      by simpa only [padOneTele, liftFree_shiftOne] using exprDenotes_padOne hbD',
      exprProjTeleOK_padOne hbP', ?_, ?_⟩
    · intro fv v hfv
      dsimp only at hfv
      cases h0 : φ' fv with
      | none => rw [h0] at hfv; cases hfv
      | some w =>
        rw [h0] at hfv; simp only [Option.map_some, Option.some.injEq] at hfv
        subst hfv; rw [padSubstOne_wkFrom0]; exact hF' fv w h0
    · intro i hi
      have hne : (k + (p + 1)) - 1 - i ≠ 0 := by omega
      have hsub1 : padSubstOne sub' ⟨(k + (p + 1)) - 1 - i, by omega⟩ =
          sub' ⟨(k + p) - 1 - i, by omega⟩ := by
        simp only [padSubstOne, hne, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hsub1, hSub' i hi]
    · have h1 : (d'.wkFrom 0){ls} = (d'{ls}).wkFrom 0 := by simp [Expr.wkFrom]
      rw [h1, padSubstOne_subst_wkFrom0, hEqD]
    · have h1 : (b'.wkFrom 0){ls} = (b'{ls}).wkFrom 0 := by simp [Expr.wkFrom]
      rw [h1, padSubstOne_lift_subst_wkFrom0, hEqB]

private theorem lamType_pad_exists {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {ps₀ : List U32} {hnd₀ : ps₀.Nodup} {body : U32}
    {k m' : Nat} {Ξ' : Leap.EndStatement.LocalContext L.ζ ps₀.length (k + 1) m'}
    {φ : U32 → Option (Var k)} {ls : Param ps₀.length → Level L.ps.length}
    {sub : Subst L.ζ L.ps.length k n} {b : Expr L.ζ ps₀.length (k + 1)}
    (hEnvTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hFree : FreeMapSound ρ.loc φ sub)
    (hbD : ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ' (liftFree φ) body b)
    (hbP : ExprProjTeleOK L.E L.B L.nodes body b) :
    ∀ p : Nat,
      ∃ (Ξ'' : Leap.EndStatement.LocalContext L.ζ ps₀.length (k + p + 1) (m' + p))
        (φ' : U32 → Option (Var (k + p)))
        (sub' : Subst L.ζ L.ps.length (k + p) n)
        (b' : Expr L.ζ ps₀.length (k + p + 1)),
        Metalean.Checker.Value.EnvTyped L.E Γ sub' ∧
        FreeMapSound ρ.loc φ' sub' ∧
        (∀ i (hi : i < k), sub' ⟨(k + p) - 1 - i, by omega⟩ = sub ⟨k - 1 - i, by omega⟩) ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ'' (liftFree φ') body b' ∧
        ExprProjTeleOK L.E L.B L.nodes body b' ∧
        (b'{ls}).subst sub'.lift = (b{ls}).subst sub.lift := by
  intro p
  induction p with
  | zero => exact ⟨Ξ', φ, sub, b, hEnvTy, hFree, fun _ _ => rfl, hbD, hbP, rfl⟩
  | succ p ih =>
    obtain ⟨Ξ'', φ', sub', b', hET', hF', hSub', hbD', hbP', hEqB⟩ := ih
    refine ⟨padOneTele Ξ'', fun fv => (φ' fv).map (Ren.wkFrom 0), padSubstOne sub', b'.wkFrom 0,
      padSubstOne_envTyped hET', ?_, ?_,
      by simpa only [liftFree_shiftOne] using exprDenotes_padOne hbD',
      exprProjTeleOK_padOne hbP', ?_⟩
    · intro fv v hfv
      dsimp only at hfv
      cases h0 : φ' fv with
      | none => rw [h0] at hfv; cases hfv
      | some w =>
        rw [h0] at hfv; simp only [Option.map_some, Option.some.injEq] at hfv
        subst hfv; rw [padSubstOne_wkFrom0]; exact hF' fv w h0
    · intro i hi
      have hne : (k + (p + 1)) - 1 - i ≠ 0 := by omega
      have hsub1 : padSubstOne sub' ⟨(k + (p + 1)) - 1 - i, by omega⟩ =
          sub' ⟨(k + p) - 1 - i, by omega⟩ := by
        simp only [padSubstOne, hne, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hsub1, hSub' i hi]
    · have h1 : (b'.wkFrom 0){ls} = (b'{ls}).wkFrom 0 := by simp [Expr.wkFrom]
      rw [h1, padSubstOne_lift_subst_wkFrom0, hEqB]

private theorem cEnv_cell_lt_len {σ : CEnv} {j : Nat} {v : CVal} (hc : σ.cell j = some v) :
    j < σ.cells.length := by
  cases σ with | mk s cs =>
  simp only [CEnv.cell, CEnv.cells] at hc ⊢
  cases h : cs[j]? with
  | none => rw [h] at hc; cases hc
  | some _ => exact (List.getElem?_eq_some_iff.mp h).1

private theorem cEnv_cell_mem {σ : CEnv} {j : Nat} {v : CVal} (hc : σ.cell j = some v) :
    some v ∈ σ.cells := by
  cases σ with | mk s cs =>
  simp only [CEnv.cell, CEnv.cells] at hc ⊢
  cases h : cs[j]? with
  | none => rw [h] at hc; cases hc
  | some oc =>
    rw [h] at hc
    cases oc with
    | none => cases hc
    | some w =>
      cases Option.some.inj hc
      exact List.mem_of_getElem? h

private theorem maskEnv_cell_some_inv {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {σ : CEnv} {j : Nat} {w : CVal}
    (hc : (maskEnv W S_new F_ok σ).cell j = some w) :
    ∃ v, σ.cell j = some v ∧ CleanVal W S_new F_ok v ∧ w = maskVal W S_new F_ok v := by
  rw [maskEnv_cell_apply] at hc
  cases h0 : σ.cell j with
  | none => rw [h0] at hc; cases hc
  | some v =>
    simp only [h0] at hc
    split at hc
    · rename_i hdec
      cases Option.some.inj hc
      exact ⟨v, rfl, (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hdec, rfl⟩
    · cases hc

private theorem cleanEnvFor_cell {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {e : U32} {σ : CEnv} (h : CleanEnvFor W S_new F_ok e σ) {i : Nat} {v : CVal}
    (hc : σ.cell i = some v) (hna : ¬ Avoids W e i) :
    CleanVal W S_new F_ok v := by
  cases σ with | mk s cs =>
  have h1 := (cleanCellsFor_iff.mp h) i v
  simp only [CEnv.cell, CEnv.cells] at hc
  cases hg : cs[i]? with
  | none => rw [hg] at hc; cases hc
  | some oc =>
    rw [hg] at hc
    cases oc with
    | none => cases hc
    | some w =>
      cases Option.some.inj hc
      exact h1 hg (by simpa using hna)

private theorem cleanEnvForBody_cell {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {b : U32} {σ : CEnv} (h : CleanEnvForBody W S_new F_ok b σ) {i : Nat} {v : CVal}
    (hc : σ.cell i = some v) (hna : ¬ Avoids W b (i + 1)) :
    CleanVal W S_new F_ok v := by
  cases σ with | mk s cs =>
  have h1 := (cleanCellsFor_iff.mp h) i v
  simp only [CEnv.cell, CEnv.cells] at hc
  cases hg : cs[i]? with
  | none => rw [hg] at hc; cases hc
  | some oc =>
    rw [hg] at hc
    cases oc with
    | none => cases hc
    | some w =>
      cases Option.some.inj hc
      exact h1 hg (by simpa using hna)

mutual
theorem cHeadRep_maskHead_of_cHeadRep {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} :
    ∀ {h : CHead} {t : Expr L.ζ L.ps.length n},
      CHeadRep W L Γ ρ h t → CleanHead W S_new F_ok h →
      CHeadRep W L Γ ρ (maskHead W S_new F_ok h) t
  | _, _, .rigid hrig hty, hc => .rigid hrig (repC_maskVal_of_repC hty hc)
  | _, _, .loc hloc hty he, hc => .loc hloc (repC_maskVal_of_repC hty hc.2.1) he
  | _, _, .const hres hco hls hden, _ => .const hres hco hls hden
  | _, _, .proj hres hco hdec huniq hlt hfld hrec hty hst hgp hpp, hc =>
      .proj hres hco hdec huniq hlt hfld (repC_maskVal_of_repC hrec hc.2) hty hst hgp hpp
  | _, _, .stuck hfn, hc => .stuck (repC_maskVal_of_repC hfn hc)
  | _, _, .letVal hv hty he, hc => .letVal (repC_maskVal_of_repC hv hc.1) (repC_maskVal_of_repC hty hc.2) he

theorem repC_maskVal_of_repC {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} :
    ∀ {v : CVal} {t : Expr L.ζ L.ps.length n},
      RepC W L Γ ρ v t → CleanVal W S_new F_ok v →
      RepC W L Γ ρ (maskVal W S_new F_ok v) t
  | _, _, .sort hlv, _ => .sort hlv
  | _, _, .nat hlit, _ => .nat hlit
  | _, _, .str hnd hlit, _ => .str hnd hlit
  | _, _, .neutral hrH hlen hrA, ⟨hcH, hcS⟩ =>
      .neutral (cHeadRep_maskHead_of_cHeadRep hrH hcH) (by rw [maskSpine_length]; exact hlen) fun i hi => by
        rw [maskSpine_length] at hi
        rw [maskSpine_getElem _ i hi]
        exact repC_maskVal_of_repC (hrA i hi) ((cleanSpine_iff.mp hcS) _ (List.getElem_mem hi))
  | _, _, .lam vals hsub hET hFree hbd hcell hvals hdD hdP hbD hbP, ⟨_, _, hcD, hcB⟩ =>
      .lam (fun i => maskVal W S_new F_ok (vals i))
        (by rw [maskEnv_subst]; exact hsub) hET hFree
        (fun j w hw => by obtain ⟨v, hv, _, _⟩ := maskEnv_cell_some_inv hw; exact hbd j v hv)
        (fun i hi hna => by
          have hc0 := hcell i hi hna
          have hcv : CleanVal W S_new F_ok (vals ⟨i, hi⟩) := by
            rcases hna with hd | hb
            · exact cleanEnvFor_cell hcD hc0 hd
            · exact cleanEnvForBody_cell hcB hc0 hb
          exact maskEnv_cell_some hc0 hcv)
        (fun i hi hna => by
          have hc0 := hcell i hi hna
          have hcv : CleanVal W S_new F_ok (vals ⟨i, hi⟩) := by
            rcases hna with hd | hb
            · exact cleanEnvFor_cell hcD hc0 hd
            · exact cleanEnvForBody_cell hcB hc0 hb
          exact repC_maskVal_of_repC (hvals i hi hna) hcv)
        hdD hdP hbD hbP
  | _, _, .pi vals hsub hET hFree hbd hcell hvals hdD hdP hbD hbP, ⟨_, _, hcD, hcB⟩ =>
      .pi (fun i => maskVal W S_new F_ok (vals i))
        (by rw [maskEnv_subst]; exact hsub) hET hFree
        (fun j w hw => by obtain ⟨v, hv, _, _⟩ := maskEnv_cell_some_inv hw; exact hbd j v hv)
        (fun i hi hna => by
          have hc0 := hcell i hi hna
          have hcv : CleanVal W S_new F_ok (vals ⟨i, hi⟩) := by
            rcases hna with hd | hb
            · exact cleanEnvFor_cell hcD hc0 hd
            · exact cleanEnvForBody_cell hcB hc0 hb
          exact maskEnv_cell_some hc0 hcv)
        (fun i hi hna => by
          have hc0 := hcell i hi hna
          have hcv : CleanVal W S_new F_ok (vals ⟨i, hi⟩) := by
            rcases hna with hd | hb
            · exact cleanEnvFor_cell hcD hc0 hd
            · exact cleanEnvForBody_cell hcB hc0 hb
          exact repC_maskVal_of_repC (hvals i hi hna) hcv)
        hdD hdP hbD hbP
  | _, _, .lamType vals hrD hsub hET hFree hbd hcell hvals hbD hbP hty, ⟨hcDom, _, hcB⟩ =>
      .lamType (fun i => maskVal W S_new F_ok (vals i)) (repC_maskVal_of_repC hrD hcDom)
        (by rw [maskEnv_subst]; exact hsub) hET hFree
        (fun j w hw => by obtain ⟨v, hv, _, _⟩ := maskEnv_cell_some_inv hw; exact hbd j v hv)
        (fun i hi hna => maskEnv_cell_some (hcell i hi hna) (cleanEnvForBody_cell hcB (hcell i hi hna) hna))
        (fun i hi hna => repC_maskVal_of_repC (hvals i hi hna) (cleanEnvForBody_cell hcB (hcell i hi hna) hna))
        hbD hbP hty
end

private theorem sizeOf_lt_of_cEnv_cell {σ : CEnv} {j : Nat} {v : CVal} (hc : σ.cell j = some v) :
    sizeOf v < sizeOf σ := by
  have hmem := cEnv_cell_mem hc
  have h1 : sizeOf (some v) < sizeOf σ.cells := List.sizeOf_lt_of_mem hmem
  cases σ with | mk s cs =>
  simp only [CEnv.cells] at h1
  have h2 : sizeOf v < sizeOf (some v) := by simp
  have h3 : sizeOf cs < sizeOf (CEnv.mk s cs) := by simp [CEnv.mk.sizeOf_spec]
  omega

private theorem captured_slots_of_mask {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {L : LogicalWorld} {n k padded : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {ρ : VarMap L.ζ L.ps.length n} {σ : CEnv} {sub : Subst L.ζ L.ps.length k n}
    {sub' : Subst L.ζ L.ps.length padded n} {vals : Fin k → CVal} {needed : Nat → Prop}
    (bound : ∀ i, needed i → i < k)
    (cell : ∀ i (hi : i < k), needed i → (maskEnv W S_new F_ok σ).cell i = some (vals ⟨i, hi⟩))
    (reads : ∀ i (hi : i < k), needed i → RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩))
    (preserved : ∀ i (hi : i < k) (hi' : i < padded),
      sub' ⟨padded - 1 - i, by omega⟩ = sub ⟨k - 1 - i, by omega⟩)
    (unmask : ∀ v, sizeOf v < sizeOf σ → CleanVal W S_new F_ok v →
      ∀ {t}, RepC W L Γ ρ (maskVal W S_new F_ok v) t → RepC W L Γ ρ v t) :
    (∀ i, i < padded → needed i → σ.cell i = some ((σ.cell i).getD .unused)) ∧
    (∀ i (hi : i < padded), needed i → RepC W L Γ ρ ((σ.cell i).getD .unused)
      (sub' ⟨padded - 1 - i, by omega⟩)) := by
  constructor
  · intro i hi hneed
    obtain ⟨v, atCell, -, -⟩ := maskEnv_cell_some_inv (cell i (bound i hneed) hneed)
    simp only [atCell, Option.getD_some]
  · intro i hi hneed
    have below := bound i hneed
    obtain ⟨v, atCell, clean, masked⟩ := maskEnv_cell_some_inv (cell i below hneed)
    have read := reads i below hneed
    rw [masked] at read
    rw [preserved i below hi, atCell]
    exact unmask v (sizeOf_lt_of_cEnv_cell atCell) clean read

private theorem sizeOf_lt_lamType_env (dom : CVal) (σ : CEnv) (body : U32) :
    sizeOf σ < sizeOf (CVal.lamType dom σ body) := by
  rw [CVal.lamType.sizeOf_spec]
  omega

private theorem repC_unmask_lamType {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {L : LogicalWorld} (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {dom : CVal} {σ : CEnv} {body : U32} {t : Expr L.ζ L.ps.length n}
    (unmaskDomain : ∀ {D}, RepC W L Γ ρ (maskVal W S_new F_ok dom) D → RepC W L Γ ρ dom D)
    (unmaskCell : ∀ v, sizeOf v < sizeOf σ → CleanVal W S_new F_ok v →
      ∀ {term}, RepC W L Γ ρ (maskVal W S_new F_ok v) term → RepC W L Γ ρ v term)
    (hr : RepC W L Γ ρ (maskVal W S_new F_ok (.lamType dom σ body)) t) :
    RepC W L Γ ρ (.lamType dom σ body) t := by
  cases hr with
  | @lamType _ _ _ ps₀ hnd₀ k m' Ξ' φ ls sub D b B vals hrD hsub hET hFree hbd hcell hvals hbD hbP hty =>
    obtain ⟨Ξ'', φ', sub', b', hET', hF', hSub', hbD', hbP', hEqB⟩ :=
      lamType_pad_exists hET hFree hbD hbP σ.cells.length
    have neededBelow : ∀ i, ¬ Avoids W body (i + 1) → i < k := by
      intro i needed
      by_contra hge
      exact needed (avoids_of_exprDenotes_ge hnd hbD (i + 1) (by omega))
    obtain ⟨cell, reads⟩ := captured_slots_of_mask neededBelow hcell hvals (fun i hi hi' => hSub' i hi)
      unmaskCell
    have domain := unmaskDomain hrD
    have bodyType := hEqB.symm ▸ hty
    refine .lamType (fun i => (σ.cell i.val).getD .unused)
      domain
      (by rw [← maskEnv_subst (W₀ := W) (S_new := S_new) (F_ok := F_ok)]; exact hsub)
      hET' hF'
      (fun j v hv => Nat.lt_of_lt_of_le (cEnv_cell_lt_len hv) (Nat.le_add_left _ _))
      cell reads
      hbD' hbP' bodyType

private theorem repC_unmask_lam {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {L : LogicalWorld} (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {dom body : U32} {σ : CEnv} {t : Expr L.ζ L.ps.length n}
    (unmaskCell : ∀ v, sizeOf v < sizeOf σ → CleanVal W S_new F_ok v →
      ∀ {term}, RepC W L Γ ρ (maskVal W S_new F_ok v) term → RepC W L Γ ρ v term)
    (hr : RepC W L Γ ρ (maskVal W S_new F_ok (.lam dom σ body)) t) :
    RepC W L Γ ρ (.lam dom σ body) t := by
  cases hr with
  | @lam _ _ _ ps₀ hnd₀ k m Ξ φ ls sub d b vals hsub hET hFree hbd hcell hvals hdD hdP hbD hbP =>
    obtain ⟨Ξ', φ', sub', d', b', hET', hF', hSub', hdD', hdP', hbD', hbP', hEqD, hEqB⟩ :=
      lam_pad_exists hET hFree hdD hdP hbD hbP σ.cells.length
    have neededBelow : ∀ i, (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) → i < k := by
      intro i needed
      by_contra hge
      have ge := Nat.le_of_not_lt hge
      rcases needed with domain | body
      · exact domain (avoids_of_exprDenotes_ge hnd hdD i ge)
      · exact body (avoids_of_exprDenotes_ge hnd hbD (i + 1) (by omega))
    obtain ⟨cell, reads⟩ := captured_slots_of_mask neededBelow hcell hvals (fun i hi hi' => hSub' i hi)
      unmaskCell
    rw [← hEqD, ← hEqB]
    refine .lam (fun i => (σ.cell i.val).getD .unused)
      (by rw [← maskEnv_subst (W₀ := W) (S_new := S_new) (F_ok := F_ok)]; exact hsub)
      hET' hF'
      (fun j v hv => Nat.lt_of_lt_of_le (cEnv_cell_lt_len hv) (Nat.le_add_left _ _))
      cell reads
      hdD' hdP' hbD' hbP'

private theorem repC_unmask_pi {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {L : LogicalWorld} (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {dom body : U32} {σ : CEnv} {t : Expr L.ζ L.ps.length n}
    (unmaskCell : ∀ v, sizeOf v < sizeOf σ → CleanVal W S_new F_ok v →
      ∀ {term}, RepC W L Γ ρ (maskVal W S_new F_ok v) term → RepC W L Γ ρ v term)
    (hr : RepC W L Γ ρ (maskVal W S_new F_ok (.pi dom σ body)) t) :
    RepC W L Γ ρ (.pi dom σ body) t := by
  cases hr with
  | @pi _ _ _ ps₀ hnd₀ k m Ξ φ ls sub d b vals hsub hET hFree hbd hcell hvals hdD hdP hbD hbP =>
    obtain ⟨Ξ', φ', sub', d', b', hET', hF', hSub', hdD', hdP', hbD', hbP', hEqD, hEqB⟩ :=
      lam_pad_exists hET hFree hdD hdP hbD hbP σ.cells.length
    have neededBelow : ∀ i, (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) → i < k := by
      intro i needed
      by_contra hge
      have ge := Nat.le_of_not_lt hge
      rcases needed with domain | body
      · exact domain (avoids_of_exprDenotes_ge hnd hdD i ge)
      · exact body (avoids_of_exprDenotes_ge hnd hbD (i + 1) (by omega))
    obtain ⟨cell, reads⟩ := captured_slots_of_mask neededBelow hcell hvals (fun i hi hi' => hSub' i hi)
      unmaskCell
    rw [← hEqD, ← hEqB]
    refine .pi (fun i => (σ.cell i.val).getD .unused)
      (by rw [← maskEnv_subst (W₀ := W) (S_new := S_new) (F_ok := F_ok)]; exact hsub)
      hET' hF'
      (fun j v hv => Nat.lt_of_lt_of_le (cEnv_cell_lt_len hv) (Nat.le_add_left _ _))
      cell reads
      hdD' hdP' hbD' hbP'

mutual
/-- Unmasking a `CHeadRep` witness: when `h` satisfies `CleanHead`, any reading of `maskHead h`
is also a reading of `h` itself (via outer dummy-variable padding on captured closure environments). -/
theorem cHeadRep_of_maskHead {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {L : LogicalWorld} (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} :
    ∀ (h : CHead) {t : Expr L.ζ L.ps.length n},
      CleanHead W S_new F_ok h →
      CHeadRep W L Γ ρ (maskHead W S_new F_ok h) t →
      CHeadRep W L Γ ρ h t
  | .rigid lvl ty, _, hc, hr => by
    cases hr with
    | rigid hrig hty => exact .rigid hrig (repC_of_maskVal hnd ty hc hty)
  | .loc lid idx ty val, _, hc, hr => by
    cases hr with
    | loc hloc hty he => exact .loc hloc (repC_of_maskVal hnd ty hc.2.1 hty) he
  | .const cname us cls, _, _, hr => hr
  | .proj owner field recv, _, hc, hr => by
    cases hr with
    | proj hres hco hdec huniq hlt hfld hrec hty hst hgp hpp =>
      exact .proj hres hco hdec huniq hlt hfld (repC_of_maskVal hnd recv hc.2 hrec) hty hst hgp hpp
  | .stuck fn, _, hc, hr => by
    cases hr with
    | stuck hfn => exact .stuck (repC_of_maskVal hnd fn hc hfn)
  | .letVal v ty, _, hc, hr => by
    cases hr with
    | letVal hv hty he => exact .letVal (repC_of_maskVal hnd v hc.1 hv) (repC_of_maskVal hnd ty hc.2 hty) he
termination_by h => sizeOf h

/-- Unmasking a `RepC` witness: when `v` satisfies `CleanVal`, any reading of `maskVal v` is also a
reading of `v` itself (via outer dummy-variable padding on captured closure environments). -/
theorem repC_of_maskVal {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {L : LogicalWorld} (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} :
    ∀ (v : CVal) {t : Expr L.ζ L.ps.length n},
      CleanVal W S_new F_ok v →
      RepC W L Γ ρ (maskVal W S_new F_ok v) t →
      RepC W L Γ ρ v t
  | .sort _, _, _, hr => hr
  | .nat _, _, _, hr => hr
  | .str _, _, _, hr => hr
  | .unused, _, _, hr => hr
  | .neutral h args, _, ⟨hcH, hcS⟩, hr => by
    cases hr with
    | @neutral _ _ _ args' hrH hlen hrA =>
      have hlen' : args.length = args'.length := by
        rw [← maskSpine_length (W₀ := W) (S_new := S_new) (F_ok := F_ok)]; exact hlen
      refine .neutral (cHeadRep_of_maskHead hnd h hcH hrH) hlen' ?_
      intro i hi
      have hmem : args[i]'hi ∈ args := List.getElem_mem hi
      have _ : sizeOf (args[i]'hi) < sizeOf args := List.sizeOf_lt_of_mem hmem
      have hrAi := hrA i (by rw [maskSpine_length]; exact hi)
      rw [maskSpine_getElem args i hi] at hrAi
      exact repC_of_maskVal hnd (args[i]'hi) ((cleanSpine_iff.mp hcS) _ hmem) hrAi
  | .lam dom σ body, _, _, hr =>
    repC_unmask_lam hnd (fun v smaller clean {term} read => repC_of_maskVal hnd v (t := term) clean read) hr
  | .pi dom σ body, _, _, hr =>
    repC_unmask_pi hnd (fun v smaller clean {term} read => repC_of_maskVal hnd v (t := term) clean read) hr
  | .lamType dom σ body, _, ⟨hcDom, _, _⟩, hr =>
    repC_unmask_lamType hnd
      (fun read => repC_of_maskVal hnd dom hcDom read)
      (fun v smaller clean {t} read => by
        have sizeBound := Nat.lt_trans smaller (sizeOf_lt_lamType_env dom σ body)
        exact repC_of_maskVal hnd v (t := t) clean read) hr
termination_by v => sizeOf v
decreasing_by
  all_goals first | exact sizeBound | decreasing_tactic
end

/-- `RepC` is invariant under `maskVal` for any `CleanVal` value (replaces `AllCleanVal`). -/
theorem repC_maskVal_iff {W : World} {S_new : U32 → Bool} {F_ok : Nat → Prop}
    {L : LogicalWorld} (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {v : CVal} {t : Expr L.ζ L.ps.length n} (hc : CleanVal W S_new F_ok v) :
    RepC W L Γ ρ (maskVal W S_new F_ok v) t ↔ RepC W L Γ ρ v t :=
  ⟨repC_of_maskVal hnd v hc, fun hr => repC_maskVal_of_repC hr hc⟩

/-- The local names of an `S`-masked table of `S`-clean locals avoid `S`. -/
theorem cCtxNames_filterMask_clean {W : World} {S : U32 → Bool} {F : Nat → Prop} [DecidablePred F]
    {T : LocalTable} {Δ : Ctx} {c : U32}
    (hCleanT : ∀ lid l, T Δ.context lid = some l → F l.index →
      CleanVal W S F l.ty ∧ (∀ eVal, l.value = some eVal → CleanTerm W S F eVal))
    (h : CCtxNames W.node { Δ with locals := filterMaskLocalTable W S F T Δ.context } c) : S c = false := by
  obtain ⟨lid, l', hl', hnm⟩ := h
  simp only [filterMaskLocalTable] at hl'
  cases hl : T Δ.context lid with
  | none => rw [hl] at hl'; cases hl'
  | some l =>
    rw [hl] at hl'
    by_cases hf : F l.index
    · simp only [hf, ↓reduceIte, Option.some.injEq] at hl'
      subst hl'
      obtain ⟨hcTy, hcVal⟩ := hCleanT lid l hl hf
      rcases hnm with htyNm | ⟨e, he, hvalNm⟩
      · exact cValNames_maskVal_clean hcTy htyNm
      · exact (hcVal e he).1 _ hvalNm
    · simp [hf] at hl'

/-- From `LocalsPartialOK` on the full ghost table `T` plus `CleanVal` on active slots,
filtering `T` to the currently opened locals `F := fun idx => (ρ.loc idx).isSome` produces BOTH
a `LocalTableSubClosed` witness for `Stage1Bridge` AND a genuine `LocalsOK` witness! -/
theorem localsOK_filterMask_of_partialOK {W : World} {S : U32 → Bool} {L : LogicalWorld} {T : LocalTable} {Δ : Ctx}
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal)) :
    let F : Nat → Prop := fun idx => (ρ.loc idx).isSome
    let T_F := filterMaskLocalTable W S F T
    LocalTableSubClosed (maskWorld W S) S F Δ.context T_F T ∧
    LocalsOK W L Γ ρ (T_F Δ.context) := by
  let F : Nat → Prop := fun idx => (ρ.loc idx).isSome
  let T_F := filterMaskLocalTable W S F T
  have hSub : LocalTableSubClosed (maskWorld W S) S F Δ.context T_F T :=
    ⟨fun lid l hl hfi => by simp [T_F, filterMaskLocalTable, hl, hfi, maskLocal_maskWorld],
      fun lid l hl hf => cleanVal_maskWorld.mpr (hCleanT lid l hl hf).1,
      fun lid l e hl hf hv => (hCleanT lid l hl hf).2 e hv⟩
  refine ⟨hSub, ?_, ?_⟩
  · intro lid l' hl'
    simp only [filterMaskLocalTable] at hl'
    cases hl : T Δ.context lid with
    | none => rw [hl] at hl'; cases hl'
    | some l =>
      rw [hl] at hl'
      by_cases hf : (ρ.loc l.index).isSome = true
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hl'
        subst hl'
        exact Option.isSome_iff_exists.mp hf
      · simp [hf] at hl'
  · intro lid l' e hl' he
    simp only [filterMaskLocalTable] at hl'
    cases hl : T Δ.context lid with
    | none => rw [hl] at hl'; cases hl'
    | some l =>
      rw [hl] at hl'
      by_cases hf : (ρ.loc l.index).isSome = true
      · simp only [hf, ↓reduceIte, Option.some.injEq] at hl'
        subst hl'
        obtain ⟨hb0, ⟨T_ty, hRep, heTy⟩, hVal⟩ := hPart lid l e hl he
        exact ⟨maskVal_below hb0, ⟨T_ty, repC_maskVal_of_repC hRep (hCleanT lid l hl hf).1, heTy⟩, hVal⟩
      · simp [hf] at hl'

/-! ### Readings depend on the world only through its nodes -/

mutual
theorem cHeadRep_node_congr {W₁ W₂ : World} (hn : W₁.node = W₂.node)
    {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} :
    ∀ {h : CHead} {t : Expr L.ζ L.ps.length n}, CHeadRep W₁ L Γ ρ h t → CHeadRep W₂ L Γ ρ h t
  | _, _, .rigid hrig hty => .rigid hrig (repC_node_congr hn hty)
  | _, _, .loc hloc hty he => .loc hloc (repC_node_congr hn hty) he
  | _, _, .const hres hco hls hden => .const hres hco hls hden
  | _, _, .proj hres hco hdec huniq hlt hfld hrec hty hst hgp hpp =>
      .proj hres hco hdec huniq hlt hfld (repC_node_congr hn hrec) hty hst hgp hpp
  | _, _, .stuck hfn => .stuck (repC_node_congr hn hfn)
  | _, _, .letVal hv hty he => .letVal (repC_node_congr hn hv) (repC_node_congr hn hty) he

theorem repC_node_congr {W₁ W₂ : World} (hn : W₁.node = W₂.node)
    {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} :
    ∀ {v : CVal} {t : Expr L.ζ L.ps.length n}, RepC W₁ L Γ ρ v t → RepC W₂ L Γ ρ v t
  | _, _, .sort hlv => .sort hlv
  | _, _, .nat hlit => .nat hlit
  | _, _, .str hnd hlit => .str (hn ▸ hnd) hlit
  | _, _, .neutral hrH hlen hrA =>
      .neutral (cHeadRep_node_congr hn hrH) hlen fun i hi => repC_node_congr hn (hrA i hi)
  | _, _, .lam vals hsub hET hFree hbd hcell hvals hdD hdP hbD hbP =>
      .lam vals hsub hET hFree hbd
        (fun i hi hna => hcell i hi (by simpa only [avoids_world_eq hn] using hna))
        (fun i hi hna => repC_node_congr hn (hvals i hi (by simpa only [avoids_world_eq hn] using hna)))
        hdD hdP hbD hbP
  | _, _, .pi vals hsub hET hFree hbd hcell hvals hdD hdP hbD hbP =>
      .pi vals hsub hET hFree hbd
        (fun i hi hna => hcell i hi (by simpa only [avoids_world_eq hn] using hna))
        (fun i hi hna => repC_node_congr hn (hvals i hi (by simpa only [avoids_world_eq hn] using hna)))
        hdD hdP hbD hbP
  | _, _, .lamType vals hrD hsub hET hFree hbd hcell hvals hbD hbP hty =>
      .lamType vals (repC_node_congr hn hrD) hsub hET hFree hbd
        (fun i hi hna => hcell i hi (by simpa only [avoids_world_eq hn] using hna))
        (fun i hi hna => repC_node_congr hn (hvals i hi (by simpa only [avoids_world_eq hn] using hna)))
        hbD hbP hty
end

theorem LocalsPartialOK.node_congr {W₁ W₂ : World} (hn : W₁.node = W₂.node) {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} {M : Nat → Option LocalCode}
    (h : LocalsPartialOK W₁ L Γ ρ M) : LocalsPartialOK W₂ L Γ ρ M := fun lid l e hl he => by
  obtain ⟨hb, ⟨T, hR, hT⟩, hv⟩ := h lid l e hl he
  exact ⟨hb, ⟨T, repC_node_congr hn hR, hT⟩, fun eVal hev => by
    obtain ⟨hav, rest⟩ := hv eVal hev
    exact ⟨fun j => (avoids_world_eq hn).mp (hav j), rest⟩⟩

theorem LocalsOK.node_congr {W₁ W₂ : World} (hn : W₁.node = W₂.node) {L : LogicalWorld} {n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n} {M : Nat → Option LocalCode}
    (h : LocalsOK W₁ L Γ ρ M) : LocalsOK W₂ L Γ ρ M :=
  ⟨h.1, LocalsPartialOK.node_congr hn h.2⟩

theorem GenKnownMatch.maskWorld {W : World} {g : GenContextC} (S : U32 → Bool) (h : GenKnownMatch W g) :
    GenKnownMatch (maskWorld W S) g :=
  ⟨h.nat, h.nat_zero, h.nat_succ, h.string, h.string_of_list, h.char_, h.char_of_nat, h.list, h.list_nil,
    h.list_cons, h.bool_true, h.bool_false, h.eager_reduce, h.and_⟩

theorem cFootprint_of_maskWorld {W : World} {g : GenContextC} {K : U32 → Prop} {S : U32 → Bool} {n : U32}
    (h : CFootprint (maskWorld W S) g K n) : CFootprint W g K n := by
  induction h with
  | ofKey hk => exact .ofKey hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ he ih => exact .step ih (he.transfer (fun _ h => (maskWorld_decl_some h).2) (fun _ _ h => h))

theorem maskWorld_decl_of_clean {W : World} {S : U32 → Bool} {n : U32} (hn : S n = false) :
    (maskWorld W S).decl n = W.decl n := by
  simp [maskWorld, hn]

/-- Agreement with the world carries to its `S`-masked world when every resolved name lies outside `S`. -/
theorem WorldAgreesC.mask {W : World} {g : GenContextC} {S : U32 → Bool} {L : LogicalWorld}
    (hL : WorldAgreesC W g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false) :
    WorldAgreesC (maskWorld W S) g (fun c => S c = false) L where
  declSound n d occ hd hres := hL.declSound n d occ (maskWorld_decl_some hd).2 hres
  resolveSafe n occ hres := by
    obtain ⟨d, hd, hs⟩ := hL.resolveSafe n occ hres
    exact ⟨d, by rw [maskWorld_decl_of_clean (hRes n occ hres)]; exact hd, hs⟩
  resolvesSafeFoot n d hfoot hd hs :=
    hL.resolvesSafeFoot n d (cFootprint_of_maskWorld hfoot) (maskWorld_decl_some hd).2 hs
  spellingsAgree sp hsp := by
    have h := hL.spellingsAgree sp hsp
    cases hg : g.resolve sp with
    | none => simpa [hg] using h
    | some n =>
      simp only [hg] at h ⊢
      cases hS : S n with
      | false => rw [maskWorld_decl_of_clean hS]; exact h
      | true =>
        have hnone : (maskWorld W S).decl n = none := by simp [maskWorld, hS]
        rw [hnone]
        cases hd : W.decl n with
        | none => rw [hd] at h; exact h
        | some d =>
          rw [hd] at h
          simp only at h
          split at h
          · obtain ⟨occ, hres, _⟩ := h
            rw [hRes n occ hres] at hS; cases hS
          · exact h
  knownMatch := GenKnownMatch.maskWorld S hL.knownMatch
  nodesAgree := hL.nodesAgree
  nodesAgreeInv := hL.nodesAgreeInv
  ctorCoordKind := fun n d occ {_} η sSort c hd hres hco =>
    hL.ctorCoordKind n d occ η sSort c (maskWorld_decl_some hd).2 hres hco
  srcLevelsAgree := hL.srcLevelsAgree
  levelsAgree := hL.levelsAgree
  reservedBuiltins := by
    obtain ⟨h1, h2, h3, h4⟩ := hL.reservedBuiltins
    exact ⟨fun n d hn hd hs => h1 n d hn (maskWorld_decl_some hd).2 hs,
      fun n d hn hd hs => h2 n d hn (maskWorld_decl_some hd).2 hs,
      fun n d hn hd hs => h3 n d hn (maskWorld_decl_some hd).2 hs,
      fun n d hn hd hs => h4 n d hn (maskWorld_decl_some hd).2 hs⟩
  nativeSound cname op x y r occ rc hcls hop hauth hnr hres hco := by
    have hS := hRes cname occ hres
    have hcls' : W.ClassIs cname .Definition := by
      simpa [World.ClassIs, World.cls, maskWorld_decl_of_clean hS] using hcls
    have hnr' : NativeResult W op x y r := by
      have hNamed : ∀ {b : U32} {k : Option U32}, (maskWorld W S).ReservedSafe k b →
          (maskWorld W S).Named b List.nil r → W.ReservedSafe k b ∧ W.Named b List.nil r := by
        intro b k hrs hnm
        obtain ⟨hk, d, hd, hs⟩ := hrs
        have hSb := (maskWorld_decl_some hd).1
        refine ⟨⟨hk, d, (maskWorld_decl_some hd).2, hs⟩, ?_⟩
        obtain ⟨c, hc, hv⟩ := hnm
        exact ⟨c, by simpa [World.ClassFits, World.cls, maskWorld_decl_of_clean hSb] using hc, hv⟩
      cases op <;> simp only [NativeResult] at hnr ⊢
      all_goals first
        | exact hnr
        | (split at hnr <;> split <;> first
            | (obtain ⟨b, hrs, hnm⟩ := hnr; obtain ⟨h1, h2⟩ := hNamed hrs hnm; exact ⟨b, h1, h2⟩)
            | omega
            | (rename_i h1 h2; exact absurd h2 h1))
    exact hL.nativeSound cname op x y r occ rc hcls' hop hauth hnr' hres hco
  propProjMotiveOK := hL.propProjMotiveOK

/-- A fresh binder local's slot, read in a logical world agreeing with the world with `S` masked out:
the local's type, evaluated from a clean type expression that denotes `A_slot`, is clean and reads as a
type equal to the binder domain `A`. -/
theorem binderLocal_of_open_eval {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    {tyExpr : U32} (hStr : CTermHasStr W.node tyExpr → StringKnownClean W S)
    (hkm : GenKnownMatch W g)
    (L : LogicalWorld)
    (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {φ : U32 → Option (Var n)}
    (hΓ : L.E[Γ] ⊢ ok)
    (hβ : RigidDomBelow ρ.rigid 0)
    (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hFree : FreeMapAgrees ρ.loc φ Subst.id)
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    {A A_slot : Expr L.ζ L.ps.length n} {u_slot : Level L.ps.length}
    {l : LocalCode}
    (hEval : Replays W T Δ (.eval CEnv.empty tyExpr l.ty))
    (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (havTy : ∀ i, Avoids W tyExpr i)
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ tyExpr A_slot)
    (hpt : ExprProjTeleOK L.E L.B L.nodes tyExpr A_slot)
    (hty : L.E[Γ] ⊢ A_slot : .sort u_slot)
    (hEq : L.E[Γ] ⊢ A ≡ A_slot typ) :
    CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
    ∃ T_slot, RepC W L Γ ρ l.ty T_slot ∧ (L.E[Γ] ⊢ A ≡ T_slot typ) := by
  let F : Nat → Prop := fun idx => (ρ.loc idx).isSome
  let T_F := filterMaskLocalTable W S F T
  obtain ⟨hTSub, hLocOK⟩ := localsOK_filterMask_of_partialOK hPart hCleanT
  have hCleanTy : CleanTerm W S F tyExpr :=
    cleanTerm_of_exprDenotes hnd hden (fun fv v hfv => by
      have h1 := hFree.1 fv v hfv
      simp [F, h1]) hRes hStr
  obtain ⟨hCleanOut0, hEval'⟩ := replays_strengthen_stage1 hSubW hKn hTSub hEval
    ⟨cleanEnvFor_empty _ _ _ _, hCleanTy⟩
  have hCleanOut : CleanVal W S F l.ty := cleanVal_maskWorld.mp hCleanOut0
  have hEval'' : Derives (maskWorld W S) { Δ with locals := T_F Δ.context }
      (.eval CEnv.empty tyExpr (maskVal W S F l.ty)) := by
    have h0 := hEval'.derives_current
    simpa [T_F, F, maskForm, maskEnv, maskCells, CEnv.empty, maskVal_maskWorld] using h0
  have hMEv := derives_sound (GenKnownMatch.maskWorld S hkm) hEval''
  have hL_ev : WorldAgreesC (maskWorld W S) g
      (Form.inputNames (maskWorld W S) { Δ with locals := T_F Δ.context }
        (.eval CEnv.empty tyExpr (maskVal W S F l.ty))) L :=
    hL.of_sub fun _ hc => by
      rcases hc with h1 | h2 | h3
      · exact cCtxNames_filterMask_clean hCleanT h1
      · exact (CEnvNames.empty_cells h2).elim
      · exact hCleanTy.1 _ h3
  have hFreeSound : FreeMapSound ρ.loc φ Subst.id :=
    fun fv v hfv => hFree.1 fv v hfv
  have hEnvTy : Metalean.Checker.Value.EnvTyped L.E Γ Subst.id := fun v => ⟨Γ.get v, hΓ.var v⟩
  have havTy' : ∀ i, Avoids (maskWorld W S) tyExpr i :=
    fun i => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havTy i)
  have hCEnv : CEnvRepOn (maskWorld W S) L Γ ρ CEnv.empty L.ps L.hnodup n Level.param Subst.id
      (fun i => ¬ Avoids (maskWorld W S) tyExpr i) := by
    refine ⟨?_, hEnvTy, fun _ _ hc => by simp [CEnv.empty, CEnv.cell, CEnv.cells] at hc,
      fun i _ hna => (hna (havTy' i)).elim⟩
    intro _ _ hm i; dsimp only [CEnv.empty, CEnv.subst]; rw [Level.eval_param]; exact hm i
  have hAty : L.E[Γ] ⊢ (A_slot{(Level.param : Param L.ps.length → Level L.ps.length)}).subst Subst.id :
      .sort u_slot := by
    simpa [Expr.subst_id] using hty
  obtain ⟨_, T_slot, hRepMask, hEqSlot⟩ :=
    hMEv.2 L hL_ev 0 Γ ρ L.ps L.hnodup n (varTele Γ) φ Level.param Subst.id A_slot hΓ
      hβ (LocalsPartialOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLocOK.2)
      (CEnv.Below.mk (fun _ h => by cases h)) hFreeSound hCEnv hden hpt ⟨.sort u_slot, hAty⟩
  have hEq' : L.E[Γ] ⊢ A_slot ≡ T_slot : .sort u_slot := by
    simpa [Expr.subst_id] using hEqSlot (.sort u_slot) hAty
  exact ⟨hCleanOut, T_slot,
    repC_of_maskVal hnd l.ty hCleanOut (repC_node_congr (W₁ := maskWorld W S) (W₂ := W) rfl hRepMask),
    hEq.trans (TypeEq.ofDefEq hEq')⟩

theorem freeMapAgrees_snocVar {ζ : Sigs} {ℓ n : Nat} {ρ : VarMap ζ ℓ n}
    {φ : U32 → Option (Var n)} {xi : U32}
    (hFree : FreeMapAgrees ρ.loc φ Subst.id) (hfresh : φ xi = none) :
    FreeMapAgrees (ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc (extendFree φ xi) Subst.id := by
  refine ⟨fun fv v hfv => ?_, fun fv e he => ?_⟩
  · simp only [extendFree] at hfv
    by_cases hxi : fv = xi
    · subst hxi
      simp only [↓reduceIte, Option.some.injEq] at hfv
      subst hfv
      simp [VarMap.extendLoc, Subst.id, Fin.last]
    · simp only [hxi, ↓reduceIte, liftFree] at hfv
      obtain ⟨v0, hφ, rfl⟩ := Option.map_eq_some_iff.mp hfv
      have hne : fv.val ≠ xi.val := fun h => hxi (UScalar.eq_of_val_eq h)
      have hloc := hFree.1 fv v0 hφ
      rw [show (ρ.wk.extendLoc xi.val (.var (Fin.last n))).loc fv.val =
          (ρ.loc fv.val).map Expr.wk by simp only [VarMap.extendLoc, VarMap.wk, hne, ↓reduceIte], hloc]
      exact congrArg (fun w => some (Expr.var w)) (Ren.wkFrom_of_lt v0 v0.isLt)
  · simp only [VarMap.extendLoc, VarMap.wk] at he
    by_cases hxi : fv.val = xi.val
    · have hEq : fv = xi := UScalar.eq_of_val_eq hxi
      subst hEq
      simp only [↓reduceIte, Option.some.injEq] at he
      subst he
      exact ⟨Fin.last n, by simp [extendFree, Fin.last], rfl⟩
    · simp only [hxi, ↓reduceIte] at he
      obtain ⟨e0, hr, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨v0, hφv, he0⟩ := hFree.2 fv e0 hr
      have hne : fv ≠ xi := fun h => hxi (congrArg UScalar.val h)
      refine ⟨v0.castSucc, by simp only [extendFree, hne, ↓reduceIte, liftFree, hφv, Option.map_some], ?_⟩
      exact (congrArg Expr.var (Ren.wkFrom_of_lt v0 v0.isLt)).symm.trans (congrArg Expr.wk he0)

theorem rigidDomBelow_snocVar {ζ : Sigs} {ℓ n d : Nat} {ρ : VarMap ζ ℓ n}
    (hβ : RigidDomBelow ρ.rigid d) (xi : Nat) :
    RigidDomBelow (ρ.wk.extendLoc xi (.var (Fin.last n))).rigid d := fun k hne => by
  apply hβ k
  intro hnone
  apply hne
  simp [VarMap.extendLoc, VarMap.wk, hnone]

/-- Prepending a single well-typed domain `A` to a well-formed telescope `Δ_rest` over `Γ.snoc A`
yields a well-formed telescope `((.nil : Ctx ..).snoc A) ++ Δ_rest` over `Γ`. -/
theorem teleWF_cons {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
    {P : Level ℓ → Prop} {Γ : Metalean.Ctx ζ ℓ 0 n} {A : Expr ζ ℓ n} {uA : Level ℓ}
    {Δ_rest : Metalean.Ctx ζ ℓ (n + 1) m}
    (hPA : P uA) (hA : E[Γ] ⊢ A : .sort uA) (hrest : TeleWF E P (Γ.snoc A) Δ_rest) :
    TeleWF E P Γ (((.nil : Metalean.Ctx ζ ℓ n n).snoc A) ++ Δ_rest) := by
  induction Δ_rest with
  | nil => exact .snoc .nil ⟨uA, hPA, hA⟩
  | snoc Δ' B ih =>
    cases hrest with
    | snoc hΔ' hB =>
      obtain ⟨uB, hPB, hB⟩ := hB
      exact .snoc (ih hΔ') ⟨uB, hPB, by
        change E[Γ ++ (((.nil : Metalean.Ctx _ _ _ _).snoc A) ++ Δ')] ⊢ B : .sort uB
        rw [← Tele.append_assoc]; exact hB⟩

/-- `Tele.castEnd` preserves `TeleWF`. -/
theorem teleWF_castEnd {ζ : Sigs} {E : Env ζ} {ℓ n m m' : Nat} (h : m = m')
    {P : Level ℓ → Prop} {Γ : Metalean.Ctx ζ ℓ 0 n} {Δ : Metalean.Ctx ζ ℓ n m}
    (hwf : TeleWF E P Γ Δ) : TeleWF E P Γ (Δ.castEnd h) := by
  subst h; exact hwf

/-- `Ctx.pi` distributes over prepending a single binder `A`. -/
theorem ctx_pi_cons {ζ : Sigs} {ℓ n m : Nat} (A : Expr ζ ℓ n)
    (Δ_rest : Metalean.Ctx ζ ℓ (n + 1) m) (e : Expr ζ ℓ m) :
    (((.nil : Metalean.Ctx ζ ℓ n n).snoc A) ++ Δ_rest).pi e = .forallE A (Δ_rest.pi e) := by
  rw [Metalean.Ctx.pi, Tele.foldr_append]
  rfl

theorem envTyped_id {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    Metalean.Checker.Value.EnvTyped E Γ Subst.id :=
  fun v => ⟨Γ.get v, hΓ.var v⟩

/-- Any `.infer .full σ e τ` derivation guarantees that `e` avoids every bound index `i` where
`σ.cell i = none` (in particular, for `σ = CEnv.empty`, `∀ i, Avoids W e i` unconditionally!). -/
theorem avoids_of_infer_full {W : World} {Δ : Ctx} {σ : CEnv} {e : U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) :
    ∀ i, σ.cell i = none → Avoids W e i := by
  have hpush : ∀ (σ₀ : CEnv) (v : CVal) (i : Nat), σ₀.cell i = none →
      (σ₀.push v).cell (i + 1) = none := fun σ₀ v i h0 => by
    cases σ₀; simpa [CEnv.push, CEnv.cell, CEnv.cells] using h0
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ e τ with
  | inferBound h1 h2 _ =>
    cases hf; intro i hnone
    exact .bound h1 fun heq => by subst heq; rw [h2] at hnone; cases hnone
  | inferFree h1 _ _ => cases hf; intro _ _; exact .free h1
  | inferSort h1 _ _ => cases hf; intro _ _; exact .sort h1
  | inferConst h1 _ _ _ _ _ => cases hf; intro _ _; exact .const h1
  | inferNat h1 _ _ => cases hf; intro _ _; exact .nat h1
  | inferStr h1 _ => cases hf; intro _ _; exact .str h1
  | appFullUses h1 _ _ _ _ _ _ _ _ _ ih1 _ _ ih4 _ _ _ _ =>
    cases hf; intro i hnone
    exact .app h1 (ih1 rfl i hnone) (ih4 rfl i hnone)
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ ih1 _ _ ih4 _ _ _ =>
    cases hf; intro i hnone
    exact .app h1 (ih1 rfl i hnone) (ih4 rfl i hnone)
  | appFullLamClosed h1 h2 _ _ _ _ _ _ _ _ _ _ ih1 _ _ ih4 ih5 _ _ =>
    cases hf; intro i hnone
    exact .app h1 (.lam h2 (ih1 rfl i hnone) (ih4 rfl (i + 1) (hpush _ _ i hnone))) (ih5 rfl i hnone)
  | inferAgree hagr hr hd ih =>
    rename_i σ' _ _
    cases hf; intro i hnone
    have hnone' : σ'.cell i = none := by
      cases hc : σ'.cell i with
      | none => rfl
      | some v => have hcontra := hr.2 i v hc; rw [hnone] at hcontra; cases hcontra
    exact ih rfl i hnone'
  | lamFull h1 _ _ _ _ _ _ _ _ ih1 _ _ ih4 =>
    cases hf; intro i hnone
    exact .lam h1 (ih1 rfl i hnone) (ih4 rfl (i + 1) (hpush _ _ i hnone))
  | inferPi h1 _ _ _ _ _ _ _ ih1 _ _ ih4 _ =>
    cases hf; intro i hnone
    exact .pi h1 (ih1 rfl i hnone) (ih4 rfl (i + 1) (hpush _ _ i hnone))
  | letFull h1 _ _ _ _ _ _ _ _ ih1 _ ih3 _ _ _ _ ih8 =>
    cases hf; intro i hnone
    exact .letE h1 (ih1 rfl i hnone) (ih3 rfl i hnone) (ih8 rfl (i + 1) (hpush _ _ i hnone))
  | inferProj h1 _ _ _ ih1 _ _ =>
    cases hf; intro i hnone
    exact .proj h1 (ih1 rfl i hnone)
  | _ => cases hf

theorem avoids_of_replays_infer_empty {W : World} {T : LocalTable} {Δ : Ctx} {e : U32} {τ : CVal}
    (h : Replays W T Δ (.infer .full CEnv.empty e τ)) :
    ∀ i, Avoids W e i := fun i =>
  avoids_of_infer_full h.derives_current i (by simp [CEnv.empty, CEnv.cell, CEnv.cells])

/-! ### 2b. Telescope Splitting, Active-Prefix Strengthening, and `TeleSteps` / `FormerCert` → `TeleWF` -/

/-- Helper to split a telescope `Δ : Ctx ζ ℓ 0 m` at `m = p + q`. -/
def splitTele0Aux {ζ : Sigs} {ℓ p : Nat} :
    {q m : Nat} → m = p + q → Metalean.Ctx ζ ℓ 0 m →
      Metalean.Ctx ζ ℓ 0 p × Metalean.Ctx ζ ℓ p (p + q)
  | 0, _, hm, Δ => (Δ.castEnd (by omega), .nil)
  | q + 1, _, hm, .nil => absurd hm (by omega)
  | q + 1, _, hm, .snoc Δ' B =>
    have h' : _ = p + q := Nat.succ.inj hm
    let p' := splitTele0Aux h' Δ'
    (p'.1, p'.2.snoc (h' ▸ B))

/-- Split a telescope `Δ : Ctx ζ ℓ 0 (p + q)` into its prefix `Δ₁ : Ctx ζ ℓ 0 p` and
suffix `Δ₂ : Ctx ζ ℓ p (p + q)`. -/
def splitTele0 {ζ : Sigs} {ℓ p q : Nat} (Δ : Metalean.Ctx ζ ℓ 0 (p + q)) :
    Metalean.Ctx ζ ℓ 0 p × Metalean.Ctx ζ ℓ p (p + q) :=
  splitTele0Aux rfl Δ

private theorem splitTele0Aux_append {ζ : Sigs} {ℓ p : Nat} :
    ∀ {q m : Nat} (hm : m = p + q) (Δ : Metalean.Ctx ζ ℓ 0 m),
      (splitTele0Aux hm Δ).1 ++ (splitTele0Aux hm Δ).2 = Δ.castEnd hm
  | 0, _, hm, Δ => by cases hm; rfl
  | q + 1, _, hm, .nil => absurd hm (by omega)
  | q + 1, _, hm, .snoc Δ' B => by
    have h' : _ = p + q := Nat.succ.inj hm
    subst h'
    simp only [splitTele0Aux]
    exact congrArg (fun d => Tele.snoc d B) (splitTele0Aux_append rfl Δ')

theorem splitTele0_append {ζ : Sigs} {ℓ p q : Nat} (Δ : Metalean.Ctx ζ ℓ 0 (p + q)) :
    (splitTele0 Δ).1 ++ (splitTele0 Δ).2 = Δ :=
  splitTele0Aux_append rfl Δ

private theorem splitTele0Aux_fst_append_left {ζ : Sigs} {ℓ n : Nat}
    (Γ : Metalean.Ctx ζ ℓ 0 n) :
    ∀ {m q : Nat} (hm : m = n + q) (Δ : Metalean.Ctx ζ ℓ n m),
      (splitTele0Aux (p := n) hm (Γ ++ Δ)).1 = Γ
  | _, 0, hm, .nil => by cases hm; rfl
  | _, 0, hm, .snoc Δ' _ => by
      have : _ < _ := Nat.lt_succ_of_le (Tele.le Δ')
      omega
  | _, q + 1, hm, .nil => by omega
  | _, q + 1, hm, .snoc Δ' B => by
      have h' : _ = n + q := Nat.succ.inj hm
      simpa [splitTele0Aux] using splitTele0Aux_fst_append_left Γ h' Δ'

private theorem splitTele0Aux_fst_castEnd {ζ : Sigs} {ℓ p q m₁ m₂ : Nat}
    (h12 : m₁ = m₂) (hm : m₂ = p + q) (Δ : Metalean.Ctx ζ ℓ 0 m₁) :
    (splitTele0Aux (p := p) hm (Δ.castEnd h12)).1 =
      (splitTele0Aux (p := p) (h12.trans hm) Δ).1 := by
  subst h12; rfl

private theorem splitTele0_fst_append_eq {ζ : Sigs} {ℓ p n m : Nat}
    (Γ : Metalean.Ctx ζ ℓ 0 n) (Δ : Metalean.Ctx ζ ℓ n m)
    (h1 : m = p + (m - p)) :
    (splitTele0 (p := p) (q := m - p) ((Γ ++ Δ).castEnd h1)).1 =
      (splitTele0Aux (p := p) h1 (Γ ++ Δ)).1 := by
  unfold splitTele0
  exact splitTele0Aux_fst_castEnd h1 rfl (Γ ++ Δ)

private theorem splitTele0Aux_fst_append_tail {ζ : Sigs} {ℓ p n : Nat}
    (hn : p ≤ n) (Γ : Metalean.Ctx ζ ℓ 0 n) :
    ∀ {m q : Nat} (hm : m = p + q) (Δ : Metalean.Ctx ζ ℓ n m),
      (splitTele0Aux (p := p) hm (Γ ++ Δ)).1 =
        (splitTele0Aux (p := p) (q := n - p) (by omega) Γ).1
  | _, q, hm, .nil => by
      have hq : q = n - p := by omega
      subst hq; rfl
  | _, 0, hm, .snoc Δ' _ => by
      have := Tele.le Δ'
      omega
  | _, q + 1, hm, .snoc Δ' B => by
      have h' : _ = p + q := Nat.succ.inj hm
      simpa [splitTele0Aux] using splitTele0Aux_fst_append_tail hn Γ h' Δ'

private theorem entry_castEnd {ζ : Sigs} {ℓ a m₁ m₂ p : Nat} (h : m₁ = m₂)
    (Δ : Metalean.Ctx ζ ℓ a m₁) (ha : a ≤ p) (hp : p < m₂) :
    Metalean.Ctx.entry (Δ.castEnd h) ha hp =
      Metalean.Ctx.entry Δ ha (h ▸ hp) := by
  subst h; rfl

private theorem entry_append_left {ζ : Sigs} {ℓ a b p : Nat}
    (Γ : Metalean.Ctx ζ ℓ 0 a) (Δ : Metalean.Ctx ζ ℓ a b) (hp : p < a) :
    Metalean.Ctx.entry (Γ ++ Δ) (Nat.zero_le p) (Nat.lt_of_lt_of_le hp (Tele.le Δ)) =
      Metalean.Ctx.entry Γ (Nat.zero_le p) hp := by
  induction Δ with
  | nil => rfl
  | snoc Δ' B ih =>
    have hlt : p < _ := Nat.lt_of_lt_of_le hp (Tele.le Δ')
    rw [show Γ ++ Tele.snoc Δ' B = Tele.snoc (Γ ++ Δ') B from rfl,
      Metalean.Ctx.entry_snoc_of_lt _ _ _ _ hlt]
    exact ih

theorem teleWF_ctxWF {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} {P : Level ℓ → Prop}
    {Γ : Metalean.Ctx ζ ℓ 0 a} {Δ : Metalean.Ctx ζ ℓ a b}
    (hΓ : E[Γ] ⊢ ok) (hΔ : TeleWF E P Γ Δ) : E[Γ ++ Δ] ⊢ ok := by
  induction Δ with
  | nil => exact hΓ
  | snoc Δ' B ih =>
    cases hΔ with
    | snoc hpre hB =>
      obtain ⟨u, _, hBu⟩ := hB
      exact .snoc (ih hpre) ⟨u, hBu⟩

theorem typeEq_pi_cod {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} {P : Level ℓ → Prop}
    {Γ : Metalean.Ctx ζ ℓ 0 a} {Δ : Metalean.Ctx ζ ℓ a b}
    {A B : Expr ζ ℓ b}
    (hΔ : TeleWF E P Γ Δ) (hAB : E[Γ ++ Δ] ⊢ A ≡ B typ) :
    E[Γ] ⊢ Δ.pi A ≡ Δ.pi B typ := by
  induction Δ with
  | nil => exact hAB
  | snoc Δ' T ih =>
    cases hΔ with
    | snoc hpre hT =>
      obtain ⟨uT, _, hTu⟩ := hT
      have hStep : E[Γ ++ Δ'] ⊢ .forallE T A ≡ .forallE T B typ := by
        induction hAB with
        | single h =>
          obtain ⟨u, hAB'⟩ := h
          exact .single ⟨uT.imax u, .forallEDF hTu hAB' hAB'⟩
        | tail _ h ih' =>
          obtain ⟨u, hBC⟩ := h
          exact ih'.trans (.single ⟨uT.imax u, .forallEDF hTu hBC hBC⟩)
      exact ih hpre hStep

theorem castEnd_pi_sort {ζ : Sigs} {ℓ a b b' : Nat} (h : b = b')
    (Δ : Metalean.Ctx ζ ℓ a b) (u : Level ℓ) :
    Metalean.Ctx.pi (.sort u) (Δ.castEnd h) = Δ.pi (.sort u) := by
  subst h; rfl

theorem teleWF_append_iff {ζ : Sigs} {E : Env ζ} {ℓ a b c : Nat}
    {P : Level ℓ → Prop} {Γ : Metalean.Ctx ζ ℓ 0 a}
    {Δ₁ : Metalean.Ctx ζ ℓ a b} {Δ₂ : Metalean.Ctx ζ ℓ b c} :
    TeleWF E P Γ (Δ₁ ++ Δ₂) ↔ TeleWF E P Γ Δ₁ ∧ TeleWF E P (Γ ++ Δ₁) Δ₂ := by
  induction Δ₂ with
  | nil => exact ⟨fun h => ⟨h, .nil⟩, fun ⟨h, _⟩ => h⟩
  | snoc Δ' B ih =>
    constructor
    · intro h
      cases h with
      | snoc hpre hB =>
        obtain ⟨h1, h2⟩ := ih.mp hpre
        obtain ⟨u, hPu, hBu⟩ := hB
        refine ⟨h1, .snoc h2 ⟨u, hPu, ?_⟩⟩
        change E[(Γ ++ Δ₁) ++ Δ'] ⊢ B : .sort u
        rwa [Tele.append_assoc]
    · rintro ⟨h1, h2⟩
      cases h2 with
      | snoc h2' hB =>
        obtain ⟨u, hPu, hBu⟩ := hB
        refine .snoc (ih.mpr ⟨h1, h2'⟩) ⟨u, hPu, ?_⟩
        change E[Γ ++ (Δ₁ ++ Δ')] ⊢ B : .sort u
        rwa [← Tele.append_assoc]

theorem ctx_pi_append {ζ : Sigs} {ℓ a b c : Nat}
    (Δ₁ : Metalean.Ctx ζ ℓ a b) (Δ₂ : Metalean.Ctx ζ ℓ b c) (e : Expr ζ ℓ c) :
    (Δ₁ ++ Δ₂).pi e = Δ₁.pi (Δ₂.pi e) := by
  simp only [Metalean.Ctx.pi, Tele.foldr_append]

/-- `LvlEval` transfers directly to `RawUnivEval` across any two level-arena maps that agree on all
`U32` handles. -/
theorem rawUnivEval_of_lvlEval_eq {src₁ src₂ : Nat → Option level_ast.Univ}
    (heq : ∀ u : U32, src₁ u.val = src₂ u.val) {l : U32} {u : Lvl}
    (h : LvlEval src₁ l u) : RawUnivEval src₂ l u := by
  induction h with
  | zero hc => exact .zero (by rw [← heq]; exact hc)
  | param hc => exact .param (by rw [← heq]; exact hc)
  | succ hc _ ih => exact .succ (by rw [← heq]; exact hc) ih
  | max hc _ _ ih1 ih2 => exact .max (by rw [← heq]; exact hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (by rw [← heq]; exact hc) ih1 ih2

/-- Per-prefix correspondence between a telescope binder list `xs` and a `Metalean` telescope
`Δ_out : Ctx L.ζ L.ps.length n (n + xs.length)` extending `(Γ, φ)`: for every depth
`n ≤ p ≤ n + xs.length`, the `p`-prefix `Δ_pre` of `Γ ++ Δ_out` has `(φ_p, ρ_p)` with
`RigidDomBelow ρ_p.rigid d`, `LocalsPartialOK`, and `FreeMapAgrees`, assigning each earlier opened
binder `j < p - n` to `.var ⟨n + j, _⟩`, and (for `p < n + xs.length`) denoting `(xs[p - n]).2`
directly to `Metalean.Ctx.entry (Γ ++ Δ_out) (Nat.zero_le p) hlt`. -/
def TelePrefixesMatch {W : World} {T : LocalTable} {Δ : Ctx} (S : U32 → Bool)
    (L : LogicalWorld) (nodes : Nat → Option expr_ast.Node) (d : Nat)
    {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
    (φ : U32 → Option (Var n)) (xs : List (U32 × U32))
    (Δ_out : Metalean.Ctx L.ζ L.ps.length n (n + xs.length)) : Prop :=
  ∀ (p : Nat) (hn : n ≤ p) (hp : p ≤ n + xs.length),
    let Δ_pre : Metalean.Ctx L.ζ L.ps.length 0 p :=
      (splitTele0 (p := p) (q := n + xs.length - p) ((Γ ++ Δ_out).castEnd (by omega))).1
    ∃ (φ_p : U32 → Option (Var p)) (ρ_p : VarMap L.ζ L.ps.length p),
      RigidDomBelow ρ_p.rigid d ∧
      LocalsPartialOK W L Δ_pre ρ_p (T Δ.context) ∧
      (∀ lid l, T Δ.context lid = some l → (ρ_p.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ_p.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ_p.loc idx).isSome) eVal)) ∧
      FreeMapAgrees ρ_p.loc φ_p Subst.id ∧
      (∀ (j : Nat) (hj : j < p - n) (xj : U32),
        nodes (xs[j]'(by omega)).1.val = some (.Free xj) →
        φ_p xj = some ⟨n + j, by omega⟩ ∧ ρ_p.loc xj.val = some (.var ⟨n + j, by omega⟩)) ∧
      (∀ (fv : U32),
        (∀ (j : Nat) (hj : j < p - n), nodes (xs[j]'(by omega)).1.val ≠ some (.Free fv)) →
        φ_p fv = (φ fv).map (fun v => ⟨v.val, by omega⟩)) ∧
      (∀ (hlt : p < n + xs.length),
        (∀ i, Avoids W (xs[p - n]'(by omega)).2 i) ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Δ_pre) φ_p
          (xs[p - n]'(by omega)).2 (Metalean.Ctx.entry (Γ ++ Δ_out) (Nat.zero_le p) hlt) ∧
        ExprProjTeleOK L.E L.B L.nodes (xs[p - n]'(by omega)).2
          (Metalean.Ctx.entry (Γ ++ Δ_out) (Nat.zero_le p) hlt))

theorem typeEq_wk {ζ : Sigs} {E : Env ζ} {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (D : Expr ζ ℓ n) {t₁ t₂ : Expr ζ ℓ n}
    (h : E[Γ] ⊢ t₁ ≡ t₂ typ) :
    E[Γ.snoc D] ⊢ t₁.wk ≡ t₂.wk typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    obtain ⟨u, hdef⟩ := h
    exact TypeEq.ofDefEq (hdef.wk D)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem liftFreeN_extendFree_ne {k m : Nat} {φ : U32 → Option (Var m)} {xi fv : U32}
    (hne : fv ≠ xi) :
    liftFreeN k (extendFree φ xi) fv =
      (liftFreeN (k + 1) φ fv).map (fun v => v.cast (by omega)) := by
  rw [liftFreeN_apply, liftFreeN_apply]
  simp only [extendFree, hne, ↓reduceIte, liftFree]
  cases h : φ fv with
  | none => rfl
  | some v => simp

private theorem telePrefixesMatch_prepend {W : World} {T : LocalTable} {Δ : Ctx}
    {S : U32 → Bool} {L : LogicalWorld} {cells : Nat → Option expr_ast.Node}
    {n d : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {φ : U32 → Option (Var n)}
    {ρ : VarMap L.ζ L.ps.length n} {x a xi : U32} {A : Expr L.ζ L.ps.length n}
    {xs' : List (U32 × U32)} {Δ_pre : Metalean.Ctx L.ζ L.ps.length n (n + 1 + xs'.length)}
    {Δ_rest : Metalean.Ctx L.ζ L.ps.length (n + 1) (n + 1 + xs'.length)}
    (hAppPre : Γ ++ Δ_pre = Γ.snoc A ++ Δ_rest)
    (hβ : RigidDomBelow ρ.rigid d) (hPart : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    (hFree : FreeMapAgrees ρ.loc φ Subst.id)
    (havA : ∀ i, Avoids W a i)
    (hAD : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ a A)
    (hAP : ExprProjTeleOK L.E L.B L.nodes a A)
    (hxiCell : cells x.val = some (.Free xi))
    (hxiNotInRest : ∀ j (hj : j < xs'.length), cells (xs'[j]'hj).1.val ≠ some (.Free xi))
    (hPrefRest : TelePrefixesMatch (W := W) (T := T) (Δ := Δ) S L cells d
      (Γ.snoc A) (extendFree φ xi) xs' Δ_rest) :
  ∀ (p : Nat) (hn : n ≤ p) (hp : p ≤ n + 1 + xs'.length),
            let Δ_p : Metalean.Ctx L.ζ L.ps.length 0 p :=
              (splitTele0 (p := p) (q := n + 1 + xs'.length - p) ((Γ ++ Δ_pre).castEnd (by omega))).1
            ∃ (φ_p : U32 → Option (Var p)) (ρ_p : VarMap L.ζ L.ps.length p),
              RigidDomBelow ρ_p.rigid d ∧
              LocalsPartialOK W L Δ_p ρ_p (T Δ.context) ∧
              (∀ lid l, T Δ.context lid = some l → (ρ_p.loc l.index).isSome →
                CleanVal W S (fun idx => (ρ_p.loc idx).isSome) l.ty ∧
                (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ_p.loc idx).isSome) eVal)) ∧
              FreeMapAgrees ρ_p.loc φ_p Subst.id ∧
              (∀ (j : Nat) (hj : j < p - n) (xj : U32),
                cells (((x, a) :: xs')[j]'(by simp; omega)).1.val = some (.Free xj) →
                φ_p xj = some ⟨n + j, by omega⟩ ∧ ρ_p.loc xj.val = some (.var ⟨n + j, by omega⟩)) ∧
              (∀ (fv : U32),
                (∀ (j : Nat) (hj : j < p - n),
                  cells (((x, a) :: xs')[j]'(by simp; omega)).1.val ≠ some (.Free fv)) →
                φ_p fv = (φ fv).map (fun v => ⟨v.val, by omega⟩)) ∧
              (∀ (hlt : p < n + 1 + xs'.length),
                (∀ i, Avoids W (((x, a) :: xs')[p - n]'(by simp; omega)).2 i) ∧
                ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Δ_p) φ_p
                  (((x, a) :: xs')[p - n]'(by simp; omega)).2
                  (Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le p) hlt) ∧
                ExprProjTeleOK L.E L.B L.nodes (((x, a) :: xs')[p - n]'(by simp; omega)).2
                  (Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le p) hlt)) := by
  intro p hn hp
  by_cases hpn : p = n
  · subst hpn
    have hΔp : (splitTele0 (p := p) (q := p + 1 + xs'.length - p)
        ((Γ ++ Δ_pre).castEnd (by omega))).1 = Γ := by
      rw [splitTele0_fst_append_eq]
      exact splitTele0Aux_fst_append_left Γ (by omega) Δ_pre
    refine ⟨φ, ρ, hβ, by rw [hΔp]; exact hPart, hCleanT, hFree, fun _ hj => by omega,
      fun fv _ => by cases φ fv <;> rfl, fun hlt => ?_⟩
    have hEntry0 : Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le p) hlt = A := by
      rw [hAppPre]
      have hlt1 : p < p + 1 := Nat.lt_succ_self p
      rw [entry_append_left (Γ.snoc A) Δ_rest hlt1]
      exact Metalean.Ctx.entry_snoc_self Γ A (Nat.zero_le p) hlt1
    simpa [hΔp, hEntry0] using And.intro havA (And.intro hAD hAP)
  · have hn1 : n + 1 ≤ p := by omega
    obtain ⟨φ_p, ρ_p, hβ_p, hP_p, hC_p, hF_p, hM_p, hO_p, hD_p⟩ := hPrefRest p hn1 hp
    have hΔpEq : (splitTele0 (p := p) (q := n + 1 + xs'.length - p)
        ((Γ ++ Δ_pre).castEnd (by omega))).1 =
        (splitTele0 (p := p) (q := n + 1 + xs'.length - p)
          ((Γ.snoc A ++ Δ_rest).castEnd (by omega))).1 := by
      rw [hAppPre]
    refine ⟨φ_p, ρ_p, hβ_p, hΔpEq ▸ hP_p, hC_p, hF_p, ?_, ?_, ?_⟩
    · intro j hj xj hcj
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hcj
        rw [hxiCell] at hcj; cases hcj
        have hnotR : ∀ j' (hj' : j' < p - (n + 1)),
            cells (xs'[j']'(by omega)).1.val ≠ some (.Free xi) :=
          fun j' _ => hxiNotInRest j' (by omega)
        have hφxi : φ_p xi = some ⟨n + 0, by omega⟩ := by
          rw [hO_p xi hnotR]
          have h1 : extendFree φ xi xi = some ⟨n, Nat.lt_succ_self n⟩ := by simp [extendFree]
          rw [h1]; exact congrArg some (Fin.ext (by dsimp))
        have hρxi : ρ_p.loc xi.val = some (.var ⟨n + 0, by omega⟩) := by
          simpa [Subst.id] using hF_p.1 xi ⟨n + 0, by omega⟩ hφxi
        exact ⟨hφxi, hρxi⟩
      | succ j' =>
        obtain ⟨h1, h2⟩ := hM_p j' (by omega) xj hcj
        refine ⟨?_, ?_⟩
        · rw [h1]; exact congrArg some (Fin.ext (by dsimp; omega))
        · rw [h2]; exact congrArg (fun v => some (Expr.var v)) (Fin.ext (by dsimp; omega))
    · intro fv hnot
      have hne : fv ≠ xi := fun heq => hnot 0 (by omega) (heq ▸ hxiCell)
      have hnotR : ∀ j' (hj' : j' < p - (n + 1)),
          cells (xs'[j']'(by omega)).1.val ≠ some (.Free fv) :=
        fun j' hj' => hnot (j' + 1) (by omega)
      rw [hO_p fv hnotR]
      simp only [extendFree, hne, ↓reduceIte, liftFree]
      cases φ fv <;> simp
    · intro hlt
      have hIdx : (((x, a) :: xs')[p - n]'(by simp; omega)).2 =
          (xs'[p - (n + 1)]'(by omega)).2 := by
        have hpn1 : p - n = (p - (n + 1)) + 1 := by omega
        simp [hpn1]
      rw [hIdx]
      have hEnt : Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le p) hlt =
          Metalean.Ctx.entry (Γ.snoc A ++ Δ_rest) (Nat.zero_le p) hlt := by
        rw [hAppPre]
      rw [hΔpEq, hEnt]
      exact hD_p hlt

/-- **Telescope-walk soundness (`TeleStepsClean` → `Metalean.TeleWF` + `TypeEq` + `TelePrefixesMatch`):**
maintains `LocalsPartialOK` on the ghost local table `T`, strengthens each genuine `WhnfCert` step
to the active-prefix table `filterMaskLocalTable W S (fun idx => (ρ.loc idx).isSome) T`
via `Stage1Bridge.whnfCert_strengthen_stage1`, and exports the per-prefix `(φ_p, ρ_p)` and
`ExprDenotes` correspondence (`TelePrefixesMatch`) for mutual parameters and `CtorCert`. -/
theorem teleSteps_to_teleWF {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx}
    {nodes : scope_backend.Storage}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : (∃ e, W.StringTypeSchema e) → StringKnownClean W S)
    (hkm : GenKnownMatch W g)
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hnd : ∀ u : U32, W.node u = termCell nodes u.val)
    (hLnd : L.nodes = termCell nodes)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (P_ctx : ∀ {m : Nat}, Metalean.Ctx L.ζ L.ps.length 0 m → (U32 → Option (Var m)) → Prop)
    {w tyF : U32} {xs : List (U32 × U32)}
    (hts : TeleStepsClean W T Δ (termCell nodes) w xs tyF) :
    ∀ {n d : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (φ : U32 → Option (Var n)) (w' : Expr L.ζ L.ps.length n) (uw : Level L.ps.length),
      L.E[Γ] ⊢ ok →
      P_ctx Γ φ →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ (T Δ.context) →
      FreeMapAgrees ρ.loc φ Subst.id →
      (∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal →
          CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal)) →
      (∀ i, Avoids W w i) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γ) φ w w' →
      ExprProjTeleOK L.E L.B L.nodes w w' →
      (L.E[Γ] ⊢ w' : .sort uw) →
      (∀ (k : Nat) (hk : k < xs.length),
        ∃ xi : U32, termCell nodes (xs[k]'hk).1.val = some (.Free xi) ∧
          φ xi = none ∧
          (∀ (j : Nat) (hj : j < k),
            ∀ xj, termCell nodes (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) → xj ≠ xi)) →
      (∀ (k : Nat) (hk : k < xs.length) (xi : U32),
        termCell nodes (xs[k]'hk).1.val = some (.Free xi) →
        ∀ {m : Nat} (_hm : m = n + k) (Γk : Metalean.Ctx L.ζ L.ps.length 0 m) (ρk : VarMap L.ζ L.ps.length m)
          (φk : U32 → Option (Var m)) (Ak : Expr L.ζ L.ps.length m) (uk : Level L.ps.length),
          L.E[Γk] ⊢ ok →
          P_ctx Γk φk →
          RigidDomBelow ρk.rigid d →
          LocalsPartialOK W L Γk ρk (T Δ.context) →
          FreeMapAgrees ρk.loc φk Subst.id →
          (∀ lid l, T Δ.context lid = some l → (ρk.loc l.index).isSome →
            CleanVal W S (fun idx => (ρk.loc idx).isSome) l.ty ∧
            (∀ eVal, l.value = some eVal →
              CleanTerm W S (fun idx => (ρk.loc idx).isSome) eVal)) →
          (∀ idx, (ρ.loc idx).isSome → (ρk.loc idx).isSome) →
          (∀ (j : Nat) (hj : j < k) (xj : U32),
            termCell nodes (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
            (ρk.loc xj.val).isSome) →
          ρk.loc xi.val = none →
          (∀ i, Avoids W (xs[k]'hk).2 i) →
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γk) φk (xs[k]'hk).2 Ak →
          ExprProjTeleOK L.E L.B L.nodes (xs[k]'hk).2 Ak →
          (L.E[Γk] ⊢ Ak : .sort uk) →
          P_ctx (Γk.snoc Ak) (extendFree φk xi) ∧
          ∀ lid l, T Δ.context lid = some l → l.index = xi.val →
            l.ty.Below 0 ∧ l.value = none ∧
            CleanVal W S (fun idx => (ρk.loc idx).isSome) l.ty ∧
            ∃ T_slot, RepC W L Γk ρk l.ty T_slot ∧ (L.E[Γk] ⊢ Ak ≡ T_slot typ)) →
      ∃ (Δ_out : Metalean.Ctx L.ζ L.ps.length n (n + xs.length))
        (φF : U32 → Option (Var (n + xs.length)))
        (ρF : VarMap L.ζ L.ps.length (n + xs.length))
        (tyF' : Expr L.ζ L.ps.length (n + xs.length)) (uF : Level L.ps.length),
        TeleWF L.E (fun _ => True) Γ Δ_out ∧
        P_ctx (Γ ++ Δ_out) φF ∧
        RigidDomBelow ρF.rigid d ∧
        LocalsPartialOK W L (Γ ++ Δ_out) ρF (T Δ.context) ∧
        FreeMapAgrees ρF.loc φF Subst.id ∧
        (∀ lid l, T Δ.context lid = some l → (ρF.loc l.index).isSome →
          CleanVal W S (fun idx => (ρF.loc idx).isSome) l.ty ∧
          (∀ eVal, l.value = some eVal →
            CleanTerm W S (fun idx => (ρF.loc idx).isSome) eVal)) ∧
        (∀ (k : Nat) (hk : k < xs.length) (xi : U32),
          termCell nodes (xs[k]'hk).1.val = some (.Free xi) →
          φF xi = some ⟨n + k, by omega⟩ ∧ ρF.loc xi.val = some (.var ⟨n + k, by omega⟩)) ∧
        (∀ (fv : U32),
          (∀ (k : Nat) (hk : k < xs.length), termCell nodes (xs[k]'hk).1.val ≠ some (.Free fv)) →
          φF fv = liftFreeN xs.length φ fv) ∧
        TelePrefixesMatch (W := W) (T := T) (Δ := Δ) S L (termCell nodes) d Γ φ xs Δ_out ∧
        (∀ i, Avoids W tyF i) ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ ++ Δ_out)) φF tyF tyF' ∧
        ExprProjTeleOK L.E L.B L.nodes tyF tyF' ∧
        (L.E[Γ ++ Δ_out] ⊢ tyF' : .sort uF) ∧
        (L.E[Γ] ⊢ w' ≡ Δ_out.pi tyF' typ) := by
  classical
  induction hts with
  | stop _ _ =>
    intro n d Γ ρ φ w' uw _ hP0 hβ hPart hFree hCleanT hav hden hpt hty _ _
    refine ⟨.nil, φ, ρ, w', uw, .nil, hP0, hβ, hPart, hFree, hCleanT,
      fun _ hk => absurd hk (Nat.not_lt_zero _),
      fun _ _ => rfl, ?_, hav, hden, hpt, hty, TypeEq.ofDefEq hty⟩
    intro p hn hp
    have hpn : p = n := by simp at hp; omega
    subst hpn
    have hsp : (splitTele0 (p := p) (q := p + ([] : List (U32 × U32)).length - p)
        ((Γ ++ (.nil : Metalean.Ctx L.ζ L.ps.length p p)).castEnd (by simp))).1 = Γ := by
      rw [splitTele0_fst_append_eq]
      exact splitTele0Aux_fst_append_left Γ (by simp) (.nil : Metalean.Ctx L.ζ L.ps.length p p)
    refine ⟨φ, ρ, hβ, by rw [hsp]; exact hPart, hCleanT, hFree, fun _ hj => by omega,
      fun fv _ => by cases φ fv <;> rfl, fun hlt => by simp at hlt⟩
  | @pi e a b x e2 e3 ef xs' rb rx hc hrb hrx he2 hwh hrest ih =>
    intro n d Γ ρ φ w' uw hΓ hP0 hβ hPart hFree hCleanT hav hden hpt hty hfreshList hBinderLocal
    -- 1. Invert `ExprDenotes` and `ExprProjTeleOK` on `.Pi a b`.
    cases hden with
    | @pi _ _ _ _ _ _ _ A B hc' hAD hBD =>
      rw [hLnd, hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hAP hBP =>
        rw [hLnd, hc] at hcp; cases hcp
        -- 2. Extract domain and codomain sorts via `Defeq.forallE_inv`.
        obtain ⟨⟨uA, hA⟩, ⟨uB, hB⟩⟩ := Defeq.forallE_inv hty
        have hΓA : L.E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨uA, hA⟩
        have havA : ∀ i, Avoids W a i := fun i => by
          cases hav i with
          | pi h1 ha _ => rw [hnd, hc] at h1; cases h1; exact ha
          | bound h1 _ | free h1 | sort h1 | const h1 | nat h1 | str h1
          | app h1 _ _ | lam h1 _ _ | letE h1 _ _ _ | proj h1 _ =>
            rw [hnd, hc] at h1; cases h1
        -- 3. Extract fresh free variable `xi` for `x`.
        obtain ⟨xi, hxiCell, hxiFresh, _⟩ := hfreshList 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hxiCell
        have hrxEq : rx = .free xi := RawTermDenotes.functional hrx (.free hxiCell)
        subst hrxEq
        have hρFresh : ρ.loc xi.val = none := by
          cases hloc : ρ.loc xi.val with
          | none => rfl
          | some e0 =>
            obtain ⟨v0, hv0, _⟩ := hFree.2 xi e0 hloc
            rw [hxiFresh] at hv0; cases hv0
        -- 4. Open `b` at `.free xi` → `e2` denotes `B` under `extendFree φ xi`.
        have havB : ∀ i, 1 ≤ i → Avoids W b i := fun i hi => by
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          cases hav j with
          | pi h1 _ hb => rw [hnd, hc] at h1; cases h1; exact hb
          | bound h1 _ | free h1 | sort h1 | const h1 | nat h1 | str h1
          | app h1 _ _ | lam h1 _ _ | letE h1 _ _ _ | proj h1 _ =>
            rw [hnd, hc] at h1; cases h1
        have hmbB : rb.maxBound ≤ 1 := maxBound_le_of_avoids hnd hrb havB
        have hmbE2 : (rb.substOne (.free xi) 0).maxBound ≤ 0 := maxBound_substOne_free xi rb 0 hmbB
        have havE2 : ∀ i, Avoids W e2 i := fun i => avoids_of_maxBound hnd he2 hmbE2 (Nat.zero_le i)
        obtain ⟨hE2D, hE2P⟩ := exprDenotes_substOne_free hxiFresh hBD hBP
          (by rwa [hLnd]) hmbB (by rwa [hLnd])
        -- 5. Advance `ρ`, `φ`, `LocalsPartialOK`, and `hCleanT` to `Γ.snoc A` via `LocalsPartialOK.snocVar`.
        let ρ1 := ρ.wk.extendLoc xi.val (.var (Fin.last n))
        let φ1 := extendFree φ xi
        have hβ1 : RigidDomBelow ρ1.rigid d := rigidDomBelow_snocVar hβ xi.val
        have hFree1 : FreeMapAgrees ρ1.loc φ1 Subst.id := freeMapAgrees_snocVar hFree hxiFresh
        have hF1_iff : ∀ idx : Nat, (ρ1.loc idx).isSome ↔ (ρ.loc idx).isSome ∨ idx = xi.val := by
          intro idx
          by_cases hix : idx = xi.val
          · subst hix; simp [ρ1, VarMap.extendLoc]
          · simp [ρ1, VarMap.extendLoc, VarMap.wk, hix]
        have hF_sub_F1 : ∀ idx : Nat, (ρ.loc idx).isSome → (ρ1.loc idx).isSome :=
          fun idx hi => (hF1_iff idx).mpr (.inl hi)
        have hmonoLoc : ∀ j e0, ρ.wk.loc j = some e0 → ρ1.loc j = some e0 := by
          intro j e0 hj
          by_cases hjx : j = xi.val
          · subst hjx; simp [VarMap.wk, hρFresh] at hj
          · simp [ρ1, VarMap.extendLoc, hjx, hj]
        have ⟨hP1, hBind0⟩ :=
          hBinderLocal 0 (Nat.zero_lt_succ _) xi hxiCell rfl Γ ρ φ A uA hΓ hP0 hβ hPart hFree hCleanT
            (fun _ h => h) (fun _ hj => absurd hj (Nat.not_lt_zero _))
            hρFresh havA hAD hAP hA
        have hPart1 : LocalsPartialOK W L (Γ.snoc A) ρ1 (T Δ.context) := by
          refine LocalsPartialOK.snocVar hΓA hρFresh hPart fun lid l hl hidx => ?_
          obtain ⟨hb0, hvalNone, _, T_slot, hRep, hEqSlot⟩ := hBind0 lid l hl hidx
          refine ⟨hb0, hvalNone, T_slot.wk, ?_, typeEq_wk A hEqSlot⟩
          exact Sound.repC_mono_loc (ρ₁ := ρ.wk) (ρ₂ := ρ1) rfl hmonoLoc
            (Sound.repC_wk L Γ A ρ l.ty T_slot hRep)
        have hCleanT1 : ∀ lid l, T Δ.context lid = some l → (ρ1.loc l.index).isSome →
            CleanVal W S (fun idx => (ρ1.loc idx).isSome) l.ty ∧
            (∀ eVal, l.value = some eVal →
              CleanTerm W S (fun idx => (ρ1.loc idx).isSome) eVal) := by
          intro lid l hl hact
          rcases (hF1_iff l.index).mp hact with hold | hnew
          · obtain ⟨hcTy, hcVal⟩ := hCleanT lid l hl hold
            exact ⟨cleanVal_mono_free hF_sub_F1 hcTy, fun eVal hv => (hcVal eVal hv).mono_free hF_sub_F1⟩
          · obtain ⟨_, hvalNone, hcTy, _⟩ := hBind0 lid l hl hnew
            exact ⟨cleanVal_mono_free hF_sub_F1 hcTy, fun _ hv => by rw [hvalNone] at hv; cases hv⟩
        -- 6. Step `e2 ↦ e3` via active-prefix strengthening (`whnfCert_strengthen_stage1` + `whnfCert_sound`).
        have hSubEq1 : SubstEquiv L.E (Γ.snoc A) Subst.id (varTele (Γ.snoc A)).letSubst := by
          rw [varTele_letSubst]
          exact fun _ => .inl rfl
        have hE3 : ∃ (e3' : Expr L.ζ L.ps.length (n + 1)) (u3 : Level L.ps.length),
            (∀ i, Avoids W e3 i) ∧
            ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ.snoc A)) φ1 e3 e3' ∧
            ExprProjTeleOK L.E L.B L.nodes e3 e3' ∧
            (L.E[Γ.snoc A] ⊢ e3' : .sort u3) ∧
            (L.E[Γ.snoc A] ⊢ B ≡ e3' typ) := by
          rcases hwh with rfl | ⟨hcert, -, transfer⟩
          · exact ⟨B, uB, havE2, hE2D, hE2P, hB, TypeEq.ofDefEq hB⟩
          · let F1 : Nat → Prop := fun idx => (ρ1.loc idx).isSome
            let T1 := filterMaskLocalTable W S F1 T
            obtain ⟨hT1Sub, hLoc1OK⟩ := localsOK_filterMask_of_partialOK hPart1 hCleanT1
            have hCleanE2 : CleanTerm W S F1 e2 :=
              cleanTerm_of_exprDenotes (fun u => by rw [hnd, hLnd]) hE2D (fun fv v hfv => by
                have h1 := hFree1.1 fv v hfv
                simp [F1, h1]) hRes (whnf_input_string_clean hcert hStr)
            have hCleanE3 : CleanTerm W S F1 e3 :=
              transfer W T S F1 (WorldExtends.refl _) (fun _ _ _ h => h) ⟨hSubW, hKn, hCleanT1⟩ hCleanE2
            have hcert1 : WhnfCert (maskWorld W S) T1 Δ e2 e3 :=
              whnfCert_strengthen_stage1 hSubW hKn hT1Sub hcert hCleanE2 hCleanE3
            have hLT1 : WorldAgreesC (maskWorld W S) g
                (OpenPairNames (maskWorld W S) { Δ with locals := T1 Δ.context } e2 e3) L :=
              hL.of_sub fun c hc => by
                rcases hc with hctx | h2 | h3
                · exact cCtxNames_filterMask_clean hCleanT1 hctx
                · exact hCleanE2.1 c h2
                · exact hCleanE3.1 c h3
            have ⟨_, _, _, _, _, _, hce1, hce2, hcw1, _, _, _, _⟩ := hcert1
            have havE3 : ∀ i, Avoids W e3 i := fun i => (avoids_world_eq (W₁ := maskWorld W S) (W₂ := W) rfl).mp (avoids_of_replays_infer_empty hcw1 i)
            obtain ⟨lve, lvw, e2', e3', hE2D', _, hE3D, hE3P, hE2ty', hE3ty, hE23⟩ :=
              whnfCert_sound (GenKnownMatch.maskWorld S hkm) hcert1 huns L hLT1 hLps hLu d (Γ.snoc A) ρ1
                (varTele (Γ.snoc A)) φ1 Subst.id hΓA
                (by rw [varTele_toCtx]; exact ctxEquiv_refl hΓA)
                hSubEq1 (envTyped_id hΓA) hβ1 (LocalsOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLoc1OK) hFree1 (fun i _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havE2 i))
                (fun i _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havE3 i))
            have hE2Uniq :=
              replays_infer_sort_sound (GenKnownMatch.maskWorld S hkm) hce1 hce2 huns L
                (hLT1.of_sub fun _ hc => by
                  rcases hc with hctx | hct
                  · exact .inl hctx
                  · exact .inr (.inl hct))
                hLps hLu d (Γ.snoc A) ρ1 (varTele (Γ.snoc A)) φ1 Subst.id hΓA
                (by rw [varTele_toCtx]; exact ctxEquiv_refl hΓA)
                hSubEq1 (envTyped_id hΓA) hβ1 (LocalsOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLoc1OK) hFree1 (fun i _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havE2 i))
            obtain ⟨lv0, e2₀, _, _, _, _, huniq0⟩ := hE2Uniq
            have hEq1 : L.E[Γ.snoc A] ⊢ e2₀ ≡ e2' : .sort lv0 := by
              simpa [Expr.subst_id] using huniq0 e2' hE2D'
            have hEq2 : L.E[Γ.snoc A] ⊢ e2₀ ≡ B : .sort lv0 := by
              simpa [Expr.subst_id] using huniq0 B hE2D
            have hBe2' : L.E[Γ.snoc A] ⊢ B ≡ e2' typ := TypeEq.ofDefEq (hEq2.symm.trans hEq1)
            have hE23' : L.E[Γ.snoc A] ⊢ e2' ≡ e3' typ := by simpa [Expr.subst_id] using hE23
            have hE3ty' : L.E[Γ.snoc A] ⊢ e3' : .sort lvw := by simpa [Expr.subst_id] using hE3ty
            exact ⟨e3', lvw, havE3, hE3D, hE3P, hE3ty', hBe2'.trans hE23'⟩
        obtain ⟨e3', u3, havE3, hE3D, hE3P, hE3ty, hBe3⟩ := hE3
        -- 7. Recurse on `hrest` in `Γ.snoc A`.
        have hfreshRest : ∀ (k : Nat) (hk : k < xs'.length),
            ∃ xk : U32, termCell nodes (xs'[k]'hk).1.val = some (.Free xk) ∧
              φ1 xk = none ∧
              (∀ (j : Nat) (hj : j < k),
                ∀ xj, termCell nodes (xs'[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) → xj ≠ xk) := by
          intro k hk
          obtain ⟨xk, hcellk, hφk, hdisjk⟩ := hfreshList (k + 1) (Nat.succ_lt_succ hk)
          have hne0 : xi ≠ xk := hdisjk 0 (Nat.zero_lt_succ k) xi hxiCell
          refine ⟨xk, hcellk, ?_, fun j hj xj hxj => hdisjk (j + 1) (Nat.succ_lt_succ hj) xj hxj⟩
          simp [φ1, extendFree, Ne.symm hne0, liftFree, hφk]
        have hBinderRest : ∀ (k : Nat) (hk : k < xs'.length) (xk : U32),
            termCell nodes (xs'[k]'hk).1.val = some (.Free xk) →
            ∀ {m : Nat} (hm : m = (n + 1) + k) (Γk : Metalean.Ctx L.ζ L.ps.length 0 m) (ρk : VarMap L.ζ L.ps.length m)
              (φk : U32 → Option (Var m)) (Ak : Expr L.ζ L.ps.length m) (uk : Level L.ps.length),
              L.E[Γk] ⊢ ok → P_ctx Γk φk → RigidDomBelow ρk.rigid d → LocalsPartialOK W L Γk ρk (T Δ.context) →
              FreeMapAgrees ρk.loc φk Subst.id →
              (∀ lid l, T Δ.context lid = some l → (ρk.loc l.index).isSome →
                CleanVal W S (fun idx => (ρk.loc idx).isSome) l.ty ∧
                (∀ eVal, l.value = some eVal →
                  CleanTerm W S (fun idx => (ρk.loc idx).isSome) eVal)) →
              (∀ idx, (ρ1.loc idx).isSome → (ρk.loc idx).isSome) →
              (∀ (j : Nat) (hj : j < k) (xj : U32),
                termCell nodes (xs'[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
                (ρk.loc xj.val).isSome) →
              ρk.loc xk.val = none →
              (∀ i, Avoids W (xs'[k]'hk).2 i) →
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γk) φk (xs'[k]'hk).2 Ak →
              ExprProjTeleOK L.E L.B L.nodes (xs'[k]'hk).2 Ak →
              (L.E[Γk] ⊢ Ak : .sort uk) →
              P_ctx (Γk.snoc Ak) (extendFree φk xk) ∧
              ∀ lid l, T Δ.context lid = some l → l.index = xk.val →
                l.ty.Below 0 ∧ l.value = none ∧
                CleanVal W S (fun idx => (ρk.loc idx).isSome) l.ty ∧
                ∃ T_slot, RepC W L Γk ρk l.ty T_slot ∧ (L.E[Γk] ⊢ Ak ≡ T_slot typ) := by
          intro k hk xk hck m hm Γk ρk φk Ak uk hΓk hPkCtx hβk hPk hFk hCTk hMono1 hPrek
          refine hBinderLocal (k + 1) (Nat.succ_lt_succ hk) xk hck (by omega) Γk ρk φk Ak uk
            hΓk hPkCtx hβk hPk hFk hCTk (fun idx hi => hMono1 idx (hF_sub_F1 idx hi)) ?_
          intro j hj xj hcj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hcj
            rw [hxiCell] at hcj; cases hcj
            exact hMono1 xi.val ((hF1_iff xi.val).mpr (.inr rfl))
          | succ j' =>
            exact hPrek j' (Nat.lt_of_succ_lt_succ hj) xj hcj
        obtain ⟨Δ_rest, φF, ρF, tyF', uF, hTeleRest, hPF, hβF, hPartF, hFreeF, hCleanTF,
            hMapF, hOutF, hPrefRest, havF, hFden, hFpt, hFty, hE3pi⟩ :=
          ih (Γ.snoc A) ρ1 φ1 e3' u3 hΓA hP1 hβ1 hPart1 hFree1 hCleanT1 havE3 hE3D hE3P hE3ty
            hfreshRest hBinderRest
        -- 8. Prepend `A` to `Δ_rest` and transport along `n + 1 + xs'.length = n + (xs'.length + 1)`.
        let Δ_pre : Metalean.Ctx L.ζ L.ps.length n (n + 1 + xs'.length) :=
          ((.nil : Metalean.Ctx L.ζ L.ps.length n n).snoc A) ++ Δ_rest
        have hTelePre : TeleWF L.E (fun _ => True) Γ Δ_pre := teleWF_cons trivial hA hTeleRest
        have hPiPre : L.E[Γ] ⊢ .forallE A B ≡ Δ_pre.pi tyF' typ := by
          rw [ctx_pi_cons]
          exact TypeEq.forallE_cod hA (hBe3.trans hE3pi)
        have hAppPre : Γ ++ Δ_pre = Γ.snoc A ++ Δ_rest := by
          dsimp only [Δ_pre]; rw [← Tele.append_assoc]; rfl
        -- 8a. Compute `φF` and `ρF` on `(x, a)` and on `xs'`.
        have hxiNotInRest : ∀ (k : Nat) (hk : k < xs'.length),
            termCell nodes (xs'[k]'hk).1.val ≠ some (.Free xi) := by
          intro k hk hcell
          obtain ⟨xk, hck, _, hdisj⟩ := hfreshList (k + 1) (Nat.succ_lt_succ hk)
          have hne : xi ≠ xk := hdisj 0 (Nat.zero_lt_succ k) xi hxiCell
          simp only [List.getElem_cons_succ] at hck
          rw [hcell] at hck; cases hck
          exact hne rfl
        have hMapPre : ∀ (k : Nat) (hk : k < ((x, a) :: xs').length) (xk : U32),
            termCell nodes (((x, a) :: xs')[k]'hk).1.val = some (.Free xk) →
            φF xk = some ⟨n + k, by simp at hk; omega⟩ ∧
            ρF.loc xk.val = some (.var ⟨n + k, by simp at hk; omega⟩) := by
          intro k hk xk hck
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero] at hck
            rw [hxiCell] at hck; cases hck
            have hφxi : φF xi = some ⟨n + 0, by omega⟩ := by
              rw [hOutF xi hxiNotInRest]
              have h1 : φ1 xi = some ⟨n, Nat.lt_succ_self n⟩ := by simp [φ1, extendFree]
              rw [liftFreeN_apply, h1]
              exact congrArg some (Fin.ext (by dsimp))
            have hρxi : ρF.loc xi.val = some (.var ⟨n + 0, by omega⟩) := by
              simpa [Subst.id] using hFreeF.1 xi ⟨n + 0, by omega⟩ hφxi
            exact ⟨hφxi, hρxi⟩
          | succ k' =>
            have hk' : k' < xs'.length := by simp at hk; omega
            obtain ⟨h1, h2⟩ := hMapF k' hk' xk hck
            refine ⟨?_, ?_⟩
            · rw [h1]; exact congrArg some (Fin.ext (by dsimp; omega))
            · rw [h2]; exact congrArg (fun v => some (Expr.var v)) (Fin.ext (by dsimp; omega))
        have hOutPre : ∀ (fv : U32),
            (∀ (k : Nat) (hk : k < ((x, a) :: xs').length),
              termCell nodes (((x, a) :: xs')[k]'hk).1.val ≠ some (.Free fv)) →
            φF fv = (liftFreeN (((x, a) :: xs').length) φ fv).map (fun v => v.cast (by simp; omega)) := by
          intro fv hnot
          have hne : fv ≠ xi := by
            intro heq; subst heq
            exact hnot 0 (Nat.zero_lt_succ _) hxiCell
          have hnot' : ∀ k (hk : k < xs'.length), termCell nodes (xs'[k]'hk).1.val ≠ some (.Free fv) :=
            fun k hk => hnot (k + 1) (Nat.succ_lt_succ hk)
          rw [hOutF fv hnot', liftFreeN_extendFree_ne hne]
          rfl
        -- 8b. Build `TelePrefixesMatch` for `(x, a) :: xs'` on `Δ_pre`.
        have hPrefPre := telePrefixesMatch_prepend hAppPre hβ hPart hCleanT hFree havA hAD hAP
          hxiCell hxiNotInRest hPrefRest
        -- 8c. Transport along `hlenEq : n + 1 + xs'.length = n + (xs'.length + 1)`.
        have hlenEq : n + 1 + xs'.length = n + (xs'.length + 1) := by omega
        have hResCast : ∀ (m : Nat) (hm : n + 1 + xs'.length = m) (hmlen : m = n + ((x, a) :: xs').length),
            ∃ (Δ_out : Metalean.Ctx L.ζ L.ps.length n m)
              (φF : U32 → Option (Var m))
              (ρF : VarMap L.ζ L.ps.length m)
              (tyF' : Expr L.ζ L.ps.length m) (uF : Level L.ps.length),
              TeleWF L.E (fun _ => True) Γ Δ_out ∧
              P_ctx (Γ ++ Δ_out) φF ∧
              RigidDomBelow ρF.rigid d ∧
              LocalsPartialOK W L (Γ ++ Δ_out) ρF (T Δ.context) ∧
              FreeMapAgrees ρF.loc φF Subst.id ∧
              (∀ lid l, T Δ.context lid = some l → (ρF.loc l.index).isSome →
                CleanVal W S (fun idx => (ρF.loc idx).isSome) l.ty ∧
                (∀ eVal, l.value = some eVal →
                  CleanTerm W S (fun idx => (ρF.loc idx).isSome) eVal)) ∧
              (∀ (k : Nat) (hk : k < ((x, a) :: xs').length) (xk : U32),
                termCell nodes (((x, a) :: xs')[k]'hk).1.val = some (.Free xk) →
                φF xk = some ⟨n + k, by omega⟩ ∧ ρF.loc xk.val = some (.var ⟨n + k, by omega⟩)) ∧
              (∀ (fv : U32),
                (∀ (k : Nat) (hk : k < ((x, a) :: xs').length),
                  termCell nodes (((x, a) :: xs')[k]'hk).1.val ≠ some (.Free fv)) →
                φF fv = (liftFreeN (((x, a) :: xs').length) φ fv).map (fun v => v.cast hmlen.symm)) ∧
              (∀ (p : Nat) (hn : n ≤ p) (hp : p ≤ m),
                let Δ_p : Metalean.Ctx L.ζ L.ps.length 0 p :=
                  (splitTele0 (p := p) (q := m - p) ((Γ ++ Δ_out).castEnd (by omega))).1
                ∃ (φ_p : U32 → Option (Var p)) (ρ_p : VarMap L.ζ L.ps.length p),
                  RigidDomBelow ρ_p.rigid d ∧
                  LocalsPartialOK W L Δ_p ρ_p (T Δ.context) ∧
                  (∀ lid l, T Δ.context lid = some l → (ρ_p.loc l.index).isSome →
                    CleanVal W S (fun idx => (ρ_p.loc idx).isSome) l.ty ∧
                    (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ_p.loc idx).isSome) eVal)) ∧
                  FreeMapAgrees ρ_p.loc φ_p Subst.id ∧
                  (∀ (j : Nat) (hj : j < p - n) (xj : U32),
                    termCell nodes (((x, a) :: xs')[j]'(by omega)).1.val = some (.Free xj) →
                    φ_p xj = some ⟨n + j, by omega⟩ ∧ ρ_p.loc xj.val = some (.var ⟨n + j, by omega⟩)) ∧
                  (∀ (fv : U32),
                    (∀ (j : Nat) (hj : j < p - n),
                      termCell nodes (((x, a) :: xs')[j]'(by omega)).1.val ≠ some (.Free fv)) →
                    φ_p fv = (φ fv).map (fun v => ⟨v.val, by omega⟩)) ∧
                  (∀ (hlt : p < m),
                    (∀ i, Avoids W (((x, a) :: xs')[p - n]'(by omega)).2 i) ∧
                    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Δ_p) φ_p
                      (((x, a) :: xs')[p - n]'(by omega)).2
                      (Metalean.Ctx.entry (Γ ++ Δ_out) (Nat.zero_le p) hlt) ∧
                    ExprProjTeleOK L.E L.B L.nodes (((x, a) :: xs')[p - n]'(by omega)).2
                      (Metalean.Ctx.entry (Γ ++ Δ_out) (Nat.zero_le p) hlt))) ∧
              (∀ i, Avoids W ef i) ∧
              ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele (Γ ++ Δ_out)) φF ef tyF' ∧
              ExprProjTeleOK L.E L.B L.nodes ef tyF' ∧
              (L.E[Γ ++ Δ_out] ⊢ tyF' : .sort uF) ∧
              (L.E[Γ] ⊢ .forallE A B ≡ Δ_out.pi tyF' typ) := by
          intro m hm hmlen; subst hm
          exact ⟨Δ_pre, φF, ρF, tyF', uF, hTelePre, hAppPre ▸ hPF, hβF, hAppPre ▸ hPartF, hFreeF, hCleanTF,
            hMapPre, hOutPre, hPrefPre, havF, hAppPre ▸ hFden, hFpt, hAppPre ▸ hFty, hPiPre⟩
        obtain ⟨Δ_out, φF', ρF', tyF'', uF', h1, hPOut, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
          hResCast (n + ((x, a) :: xs').length) (by simp; omega) rfl
        refine ⟨Δ_out, φF', ρF', tyF'', uF', h1, hPOut, h2, h3, h4, h5, h6, ?_, h8, h9, h10, h11, h12, h13⟩
        intro fv hnot
        have h7' := h7 fv hnot
        simpa using h7'
      | const hcp | natLit hcp | strLit hcp => rw [hLnd, hc] at hcp; cases hcp
    | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
    | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
      rw [hLnd, hc] at hc'; cases hc'

/-- Invariant-threading version of `formerCert_to_teleWF`: starts from `LocalsPartialOK` on
`VarMap.empty`, strengthens every `WhnfCert` step (`ty ↦ w`, every `TeleStepsClean.pi`, and final
`ensure_sort` `tyF ↦ s`) via `Stage1Bridge.whnfCert_strengthen_stage1`, and carries an arbitrary
context/free-map invariant `P_ctx Γ φ` through the telescope walk (used to maintain lockstep
`CtxEquiv` with family `0`'s parameter telescope `Δ_params₀` on mutual families `s > 0`). -/
theorem formerCert_to_teleWF_inv {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx}
    {en : nbe.Engine} {gs : Option inductive.Gadgets} {params : alloc.vec.Vec U32} {np ni : Nat} {ty : U32}
    {xs : List (U32 × U32)} {ul : Lvl}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : (∃ e, W.StringTypeSchema e) → StringKnownClean W S)
    (hkm : GenKnownMatch W g)
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hnd : ∀ u : U32, W.node u = termCell en.t.scope u.val)
    (hLnd : L.nodes = termCell en.t.scope)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (hLsrc : ∀ u : U32, L.srcLevels u.val = arenaCell en.t.u.levels u.val)
    (P_ctx : ∀ {m : Nat}, Metalean.Ctx L.ζ L.ps.length 0 m → (U32 → Option (Var m)) → Prop)
    (hP0 : P_ctx .nil (fun _ => none))
    (hLen : xs.length = np + ni)
    {l : U32} (hfc : FormerCertCleanAt W T Δ en gs params ty np xs ul l)
    (d : Nat)
    (hTyNoFree : ∀ i, ¬ CTermFrees W.node ty i)
    (hKTy : ∀ c, CTermNames W.node ty c → S c = false)
    (hBinderLoc : ∀ (k : Nat) (hk : k < xs.length) (xi : U32),
      termCell en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
      ∀ {m : Nat} (_hm : m = k) (Γk : Metalean.Ctx L.ζ L.ps.length 0 m) (ρk : VarMap L.ζ L.ps.length m)
        (φk : U32 → Option (Var m)) (Ak : Expr L.ζ L.ps.length m) (uk : Level L.ps.length),
        L.E[Γk] ⊢ ok →
        P_ctx Γk φk →
        RigidDomBelow ρk.rigid d →
        LocalsPartialOK W L Γk ρk (T Δ.context) →
        FreeMapAgrees ρk.loc φk Subst.id →
        (∀ lid l, T Δ.context lid = some l → (ρk.loc l.index).isSome →
          CleanVal W S (fun idx => (ρk.loc idx).isSome) l.ty ∧
          (∀ eVal, l.value = some eVal →
            CleanTerm W S (fun idx => (ρk.loc idx).isSome) eVal)) →
        (∀ (j : Nat) (hj : j < k) (xj : U32),
          termCell en.t.scope (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
          (ρk.loc xj.val).isSome) →
        ρk.loc xi.val = none →
        (∀ i, Avoids W (xs[k]'hk).2 i) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γk) φk (xs[k]'hk).2 Ak →
        ExprProjTeleOK L.E L.B L.nodes (xs[k]'hk).2 Ak →
        (L.E[Γk] ⊢ Ak : .sort uk) →
        P_ctx (Γk.snoc Ak) (extendFree φk xi) ∧
        ∀ lid l, T Δ.context lid = some l → l.index = xi.val →
          l.ty.Below 0 ∧ l.value = none ∧
          CleanVal W S (fun idx => (ρk.loc idx).isSome) l.ty ∧
          ∃ T_slot, RepC W L Γk ρk l.ty T_slot ∧ (L.E[Γk] ⊢ Ak ≡ T_slot typ)) :
    ∃ (Δ_params : Metalean.Ctx L.ζ L.ps.length 0 np)
      (Δ_idx : Metalean.Ctx L.ζ L.ps.length np (np + ni))
      (φ_params : U32 → Option (Var np))
      (ρ_params : VarMap L.ζ L.ps.length np)
      (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      TeleWF L.E (fun _ => True) .nil Δ_params ∧
      TeleWF L.E (fun _ => True) Δ_params Δ_idx ∧
      (∃ φF', P_ctx (Δ_params ++ Δ_idx) φF') ∧
      RigidDomBelow ρ_params.rigid d ∧
      LocalsPartialOK W L Δ_params ρ_params (T Δ.context) ∧
      FreeMapAgrees ρ_params.loc φ_params Subst.id ∧
      (∀ k (hk : k < np) (xi : U32),
        termCell en.t.scope (xs[k]'(by omega)).1.val = some (.Free xi) →
        φ_params xi = some ⟨k, hk⟩ ∧ ρ_params.loc xi.val = some (.var ⟨k, hk⟩)) ∧
      (∀ fv, (∀ k (hk : k < np), termCell en.t.scope (xs[k]'(by omega)).1.val ≠ some (.Free fv)) →
        φ_params fv = none) ∧
      (∀ lid l, T Δ.context lid = some l → (ρ_params.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ_params.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ_params.loc idx).isSome) eVal)) ∧
      (∀ k (hk : k < xs.length), BinderFact W T Δ en gs params np k (xs[k]'hk)) ∧
      (∀ k (hk : k < np),
        let Δ_pre : Metalean.Ctx L.ζ L.ps.length 0 k :=
          (splitTele0 (p := k) (q := np - k) (Δ_params.castEnd (by omega))).1
        ∃ (φ_k : U32 → Option (Var k)) (ρ_k : VarMap L.ζ L.ps.length k),
          RigidDomBelow ρ_k.rigid d ∧
          LocalsPartialOK W L Δ_pre ρ_k (T Δ.context) ∧
          FreeMapAgrees ρ_k.loc φ_k Subst.id ∧
          (∀ j (hj : j < k) (xj : U32),
            termCell en.t.scope (xs[j]'(by omega)).1.val = some (.Free xj) →
            φ_k xj = some ⟨j, hj⟩ ∧ ρ_k.loc xj.val = some (.var ⟨j, hj⟩)) ∧
          (∀ fv, (∀ j (hj : j < k), termCell en.t.scope (xs[j]'(by omega)).1.val ≠ some (.Free fv)) →
            φ_k fv = none) ∧
          (∀ i, Avoids W (xs[k]'(by omega)).2 i) ∧
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Δ_pre) φ_k
            (xs[k]'(by omega)).2 (Metalean.Ctx.entry Δ_params (Nat.zero_le k) hk) ∧
          ExprProjTeleOK L.E L.B L.nodes (xs[k]'(by omega)).2
            (Metalean.Ctx.entry Δ_params (Nat.zero_le k) hk)) ∧
      TelePrefixesMatch (W := W) (T := T) (Δ := Δ) S L (termCell en.t.scope) d .nil
        (fun _ => none) xs ((Δ_params ++ Δ_idx).castEnd (by omega)) ∧
      LvlDenotes L.ps ul lv ∧ UnivDenotes L.srcLevels L.ps L.hnodup l lv ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes ty ty' ∧
      (L.E[.nil] ⊢ ty' ≡ (Δ_params ++ Δ_idx).pi (.sort lv) typ) := by
  classical
  obtain ⟨τ, u, w, tyF, s, hInf, hWh, hW, hTS, hS, hCs, hLv, hBfs, -, hxsFresh⟩ := hfc
  have hNilOK : L.E[(.nil : Metalean.Ctx L.ζ L.ps.length 0 0)] ⊢ ok := .nil
  have hSub0 : SubstEquiv L.E .nil Subst.id (varTele (.nil : Metalean.Ctx L.ζ L.ps.length 0 0)).letSubst := by
    rw [varTele_letSubst]; exact fun _ => .inl rfl
  have hβ0 : RigidDomBelow (VarMap.empty : VarMap L.ζ L.ps.length 0).rigid d :=
    fun _ h => absurd rfl h
  have hPart0 : LocalsPartialOK W L .nil (VarMap.empty : VarMap L.ζ L.ps.length 0) (T Δ.context) :=
    fun _ _ _ _ h => by cases h
  have hCleanT0 : ∀ lid l, T Δ.context lid = some l →
      ((VarMap.empty : VarMap L.ζ L.ps.length 0).loc l.index).isSome →
      CleanVal W S (fun idx => ((VarMap.empty : VarMap L.ζ L.ps.length 0).loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal →
        CleanTerm W S (fun idx => ((VarMap.empty : VarMap L.ζ L.ps.length 0).loc idx).isSome) eVal) :=
    fun _ _ _ h => by simp [VarMap.empty] at h
  have hFree0 : FreeMapAgrees (VarMap.empty : VarMap L.ζ L.ps.length 0).loc (fun _ => none) Subst.id :=
    ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  have havTy : ∀ i, Avoids W ty i := avoids_of_replays_infer_empty hInf
  -- 1. Soundness of `ty : Sort u` and `ty ↦ w` via empty-prefix strengthening (`T₀ = fun _ _ => none`).
  let F0 : Nat → Prop := fun idx => ((VarMap.empty : VarMap L.ζ L.ps.length 0).loc idx).isSome
  let T0 := filterMaskLocalTable W S F0 T
  obtain ⟨hT0Sub, hLoc0OK⟩ := localsOK_filterMask_of_partialOK hPart0 hCleanT0
  have hT0Empty : ∀ lid, T0 Δ.context lid = none := fun lid => by
    simp only [T0, filterMaskLocalTable, F0, VarMap.empty]
    cases T Δ.context lid <;> simp
  have hCleanTy : CleanTerm W S F0 ty :=
    ⟨hKTy, fun i hi => (hTyNoFree i hi).elim, fun lit => hStr (hInf.inferFull_stringSchema lit.termHasLit)⟩
  have hW_step : ∃ (ty' w' : Expr L.ζ L.ps.length 0) (uw : Level L.ps.length),
      (∀ i, Avoids W w i) ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes ty ty' ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) w w' ∧
      ExprProjTeleOK L.E L.B L.nodes w w' ∧
      (L.E[.nil] ⊢ w' : .sort uw) ∧
      (L.E[.nil] ⊢ ty' ≡ w' typ) := by
    rcases hW with hwEq | ⟨hcert, -, transfer⟩
    · subst hwEq
      obtain ⟨cτ, hInf0'⟩ := replays_strengthen_stage1 hSubW hKn hT0Sub hInf
        ⟨cleanEnvFor_empty _ _ _ _, hCleanTy⟩
      obtain ⟨_, hWh0'⟩ := replays_strengthen_stage1 hSubW hKn hT0Sub hWh cτ
      have hLTy0 : WorldAgreesC (maskWorld W S) g
          (OpenTermNames (maskWorld W S) { Δ with locals := T0 Δ.context } w) L :=
        hL.of_sub fun c hc => by
          rcases hc with ⟨lid, l', hl', _⟩ | hct
          · dsimp only at hl'; rw [hT0Empty] at hl'; cases hl'
          · exact hKTy c hct
      obtain ⟨lv0, ty', _, hD, hP, hTy, _⟩ :=
        replays_infer_sort_sound (GenKnownMatch.maskWorld S hkm) hInf0' hWh0' huns L hLTy0
          hLps hLu d .nil VarMap.empty (varTele .nil) (fun _ => none) Subst.id hNilOK
          (ctxEquiv_refl hNilOK) hSub0 (envTyped_id hNilOK) hβ0 (LocalsOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLoc0OK) hFree0
          (fun _ _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havTy _))
      have hTy' : L.E[.nil] ⊢ ty' : .sort lv0 := by simpa [Expr.subst_id] using hTy
      exact ⟨ty', ty', lv0, havTy, hD, hP, hD, hP, hTy', TypeEq.ofDefEq hTy'⟩
    · have hCleanW : CleanTerm W S F0 w :=
        transfer W T S F0 (WorldExtends.refl _) (fun _ _ _ h => h) ⟨hSubW, hKn, hCleanT0⟩ hCleanTy
      have hcert0 : WhnfCert (maskWorld W S) T0 Δ ty w :=
        whnfCert_strengthen_stage1 hSubW hKn hT0Sub hcert hCleanTy hCleanW
      have hLpair0 : WorldAgreesC (maskWorld W S) g
          (OpenPairNames (maskWorld W S) { Δ with locals := T0 Δ.context } ty w) L :=
        hL.of_sub fun c hc => by
          rcases hc with ⟨lid, l', hl', _⟩ | h1 | h2
          · dsimp only at hl'; rw [hT0Empty] at hl'; cases hl'
          · exact hKTy c h1
          · exact hCleanW.1 c h2
      have ⟨_, _, _, _, _, _, _, _, hcw1, _, _, _, _⟩ := hcert0
      have havW : ∀ i, Avoids W w i := fun i => (avoids_world_eq (W₁ := maskWorld W S) (W₂ := W) rfl).mp (avoids_of_replays_infer_empty hcw1 i)
      obtain ⟨_, lvw, ty', w', hTyD, hTyP, hWD, hWP, _, hWty, hTyW⟩ :=
        whnfCert_sound (GenKnownMatch.maskWorld S hkm) hcert0 huns L hLpair0 hLps hLu d .nil VarMap.empty
          (varTele .nil) (fun _ => none) Subst.id hNilOK (ctxEquiv_refl hNilOK) hSub0
          (envTyped_id hNilOK) hβ0 (LocalsOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLoc0OK) hFree0 (fun _ _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havTy _))
          (fun _ _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havW _))
      exact ⟨ty', w', lvw, havW, hTyD, hTyP, hWD, hWP,
        by simpa [Expr.subst_id] using hWty, by simpa [Expr.subst_id] using hTyW⟩
  obtain ⟨ty', w', uw, havW, hTyD, hTyP, hWD, hWP, hWty, hTyW⟩ := hW_step
  -- 2. Walk `TeleStepsClean` from `.nil` to `Δ_out` of length `xs.length = np + ni`.
  have hfresh0 : ∀ (k : Nat) (hk : k < xs.length),
      ∃ xi : U32, termCell en.t.scope (xs[k]'hk).1.val = some (.Free xi) ∧
        (fun _ => (none : Option (Var 0))) xi = none ∧
        (∀ (j : Nat) (hj : j < k),
          ∀ xj, termCell en.t.scope (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
            xj ≠ xi) := by
    intro k hk
    obtain ⟨xi, hcell, hdisj⟩ := hxsFresh k hk
    exact ⟨xi, hcell, rfl, hdisj⟩
  obtain ⟨Δ_out, φF, ρF, tyF', uF, hTeleOut, hPOut, hβF, hPartF, hFreeF, hCleanTF,
      hMapF, _, hPrefOut, havF, hFD, hFP, hFty, hWpi⟩ :=
    teleSteps_to_teleWF S hSubW hKn hStr hkm huns L hL hRes hnd hLnd hLps hLu P_ctx hTS
      .nil VarMap.empty (fun _ => none) w' uw
      hNilOK hP0 hβ0 hPart0 hFree0 hCleanT0 havW hWD hWP hWty hfresh0
      (fun k hk xi hci m hm Γk ρk φk Ak uk hΓk hPkCtx hβk hPk hFk hCTk _ hPrek =>
        hBinderLoc k hk xi hci (by omega) Γk ρk φk Ak uk hΓk hPkCtx hβk hPk hFk hCTk hPrek)
  have hΓF : L.E[Δ_out] ⊢ ok := by
    have h0 : L.E[(.nil : Metalean.Ctx L.ζ L.ps.length 0 0) ++ Δ_out] ⊢ ok :=
      teleWF_ctxWF hNilOK hTeleOut
    simpa using h0
  have hFD' : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Δ_out) φF tyF tyF' := by
    simpa using hFD
  have hFty' : L.E[Δ_out] ⊢ tyF' : .sort uF := by simpa using hFty
  have hPartF' : LocalsPartialOK W L Δ_out ρF (T Δ.context) := by simpa using hPartF
  have hSubF : SubstEquiv L.E Δ_out Subst.id (varTele Δ_out).letSubst := by
    rw [varTele_letSubst]; exact fun _ => .inl rfl
  -- 3. End reduction `tyF ↦ s` where `s` is `.Sort l` with `LvlEval l ul`, strengthened to `T_F`.
  have hS_step : ∃ (lv : Level L.ps.length),
      LvlDenotes L.ps ul lv ∧ UnivDenotes L.srcLevels L.ps L.hnodup l lv ∧ (L.E[Δ_out] ⊢ tyF' ≡ .sort lv typ) := by
    have hSortInv : ∀ (s' : Expr L.ζ L.ps.length (0 + xs.length)),
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Δ_out) φF s s' →
        ∃ lv : Level L.ps.length, s' = .sort lv ∧ LvlDenotes L.ps ul lv ∧ UnivDenotes L.srcLevels L.ps L.hnodup l lv := by
      intro s' hSD
      cases hSD with
      | @sort _ _ _ _ _ l0 lv hcs' hlvD =>
        rw [hLnd, hCs] at hcs'; cases hcs'
        have hRaw : RawUnivEval L.srcLevels l ul :=
          rawUnivEval_of_lvlEval_eq (fun u => (hLsrc u).symm) hLv
        exact ⟨lv, rfl, UnivDenotes_lvlDenotes hlvD hRaw, hlvD⟩
      | bound _ hc' | free hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
      | pi hc' _ _ | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
        rw [hLnd, hCs] at hc'; cases hc'
    rcases hS with rfl | ⟨hcert, -⟩
    · obtain ⟨lv, hEq, hDen, rawSort⟩ := hSortInv tyF' hFD'
      subst hEq
      exact ⟨lv, hDen, rawSort, TypeEq.ofDefEq hFty'⟩
    · let FF : Nat → Prop := fun idx => (ρF.loc idx).isSome
      let TF := filterMaskLocalTable W S FF T
      obtain ⟨hTFSub, hLocFOK⟩ := localsOK_filterMask_of_partialOK hPartF' hCleanTF
      have hCleanTyF : CleanTerm W S FF tyF :=
        cleanTerm_of_exprDenotes (fun u => by rw [hnd, hLnd]) hFD' (fun fv v hfv => by
          have h1 := hFreeF.1 fv v hfv
          simp [FF, h1]) hRes (whnf_input_string_clean hcert hStr)
      have hCleanS : CleanTerm W S FF s := former_sort_clean (l := l) (by rw [hnd]; exact hCs)
      have hcertF : WhnfCert (maskWorld W S) TF Δ tyF s :=
        whnfCert_strengthen_stage1 hSubW hKn hTFSub hcert hCleanTyF hCleanS
      have hLTF : WorldAgreesC (maskWorld W S) g
          (OpenPairNames (maskWorld W S) { Δ with locals := TF Δ.context } tyF s) L :=
        hL.of_sub fun c hc => by
          rcases hc with hctx | h1 | h2
          · exact cCtxNames_filterMask_clean hCleanTF hctx
          · exact hCleanTyF.1 c h1
          · exact hCleanS.1 c h2
      have ⟨_, _, _, _, _, _, hce1, hce2, hcw1, _, _, _, _⟩ := hcertF
      have havS : ∀ i, Avoids W s i := fun i => (avoids_world_eq (W₁ := maskWorld W S) (W₂ := W) rfl).mp (avoids_of_replays_infer_empty hcw1 i)
      obtain ⟨_, _, tyF₁, s', hFD1, _, hSD, _, _, _, hEq1⟩ :=
        whnfCert_sound (GenKnownMatch.maskWorld S hkm) hcertF huns L hLTF hLps hLu d Δ_out ρF
          (varTele Δ_out) φF Subst.id hΓF (by rw [varTele_toCtx]; exact ctxEquiv_refl hΓF)
          hSubF (envTyped_id hΓF) hβF (LocalsOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLocFOK) hFreeF (fun _ _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havF _))
          (fun _ _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havS _))
      obtain ⟨lv, hSeq, hDen, rawSort⟩ := hSortInv s' hSD
      subst hSeq
      obtain ⟨lv0, tyF₀, _, _, _, _, huniq0⟩ :=
        replays_infer_sort_sound (GenKnownMatch.maskWorld S hkm) hce1 hce2 huns L
          (hLTF.of_sub fun _ hc => by
            rcases hc with h1 | h2
            · exact .inl h1
            · exact .inr (.inl h2))
          hLps hLu d Δ_out ρF (varTele Δ_out) φF Subst.id hΓF
          (by rw [varTele_toCtx]; exact ctxEquiv_refl hΓF) hSubF (envTyped_id hΓF)
          hβF (LocalsOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLocFOK) hFreeF (fun _ _ => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp (havF _))
      have hU1 : L.E[Δ_out] ⊢ tyF₀ ≡ tyF₁ : .sort lv0 := by simpa [Expr.subst_id] using huniq0 tyF₁ hFD1
      have hU2 : L.E[Δ_out] ⊢ tyF₀ ≡ tyF' : .sort lv0 := by simpa [Expr.subst_id] using huniq0 tyF' hFD'
      have hF1 : L.E[Δ_out] ⊢ tyF' ≡ tyF₁ typ := TypeEq.ofDefEq (hU2.symm.trans hU1)
      have hEq1' : L.E[Δ_out] ⊢ tyF₁ ≡ .sort lv typ := by simpa [Expr.subst_id] using hEq1
      exact ⟨lv, hDen, rawSort, hF1.trans hEq1'⟩
  obtain ⟨lv, hLvDen, rawSort, hFsort⟩ := hS_step
  -- 4. Combine `ty' ≡ w' ≡ Δ_out.pi tyF' ≡ Δ_out.pi (.sort lv)` and split `Δ_out` at `np`,
  --    extracting `(φ_params, ρ_params)` and per-binder `ExprDenotes` correspondence from `hPrefOut`.
  have hPiSort : L.E[.nil] ⊢ Δ_out.pi tyF' ≡ Δ_out.pi (.sort lv) typ :=
    typeEq_pi_cod hTeleOut (by simpa using hFsort)
  have hTyPi : L.E[.nil] ⊢ ty' ≡ Δ_out.pi (.sort lv) typ := (hTyW.trans hWpi).trans hPiSort
  have hLen0 : 0 + xs.length = np + ni := by omega
  let Δ_cast : Metalean.Ctx L.ζ L.ps.length 0 (np + ni) := Δ_out.castEnd hLen0
  have hCastWF : TeleWF L.E (fun _ => True) .nil Δ_cast := teleWF_castEnd hLen0 hTeleOut
  have hCastPi : Δ_cast.pi (.sort lv) = Δ_out.pi (.sort lv) :=
    castEnd_pi_sort hLen0 Δ_out lv
  let Δ_params : Metalean.Ctx L.ζ L.ps.length 0 np := (splitTele0 Δ_cast).1
  let Δ_idx : Metalean.Ctx L.ζ L.ps.length np (np + ni) := (splitTele0 Δ_cast).2
  have hSplitEq : Δ_params ++ Δ_idx = Δ_cast := splitTele0_append Δ_cast
  have hSplitWF : TeleWF L.E (fun _ => True) .nil Δ_params ∧
      TeleWF L.E (fun _ => True) Δ_params Δ_idx := by
    have h := teleWF_append_iff.mp (hSplitEq.symm ▸ hCastWF)
    exact ⟨h.1, by simpa using h.2⟩
  -- Extract `(φ_params, ρ_params)` at `p = np` from `hPrefOut`.
  obtain ⟨φ_params, ρ_params, hβP, hPartP, hCleanP, hFreeP, hMapP, hOutP, _⟩ :=
    hPrefOut np (Nat.zero_le np) (by omega)
  have hNilApp : ((.nil : Metalean.Ctx L.ζ L.ps.length 0 0) ++ Δ_out) = Δ_out := Tele.nil_append Δ_out
  have hΔ_params_eq :
      (splitTele0 (p := np) (q := 0 + xs.length - np) (((.nil : Metalean.Ctx L.ζ L.ps.length 0 0) ++ Δ_out).castEnd (by omega))).1 =
      Δ_params := by
    rw [hNilApp]
    dsimp only [Δ_params, Δ_cast, splitTele0]
    rw [splitTele0Aux_fst_castEnd, splitTele0Aux_fst_castEnd]
    have hq : 0 + xs.length - np = ni := by omega
    have hAux : ∀ {q₁ q₂ : Nat} (hq : q₁ = q₂) (h1 : 0 + xs.length = np + q₁) (h2 : 0 + xs.length = np + q₂)
        (T : Metalean.Ctx L.ζ L.ps.length 0 (0 + xs.length)),
        (splitTele0Aux (p := np) (q := q₁) h1 T).1 = (splitTele0Aux (p := np) (q := q₂) h2 T).1 := by
      intro q₁ q₂ hq _ _ _; subst hq; rfl
    exact hAux hq (by omega) (by omega) Δ_out
  rw [hΔ_params_eq] at hPartP
  -- Extract per-binder `ExprDenotes` for each `k < np`.
  have hBindersP : ∀ k (hk : k < np),
      let Δ_pre : Metalean.Ctx L.ζ L.ps.length 0 k :=
        (splitTele0 (p := k) (q := np - k) (Δ_params.castEnd (by omega))).1
      ∃ (φ_k : U32 → Option (Var k)) (ρ_k : VarMap L.ζ L.ps.length k),
        RigidDomBelow ρ_k.rigid d ∧
        LocalsPartialOK W L Δ_pre ρ_k (T Δ.context) ∧
        FreeMapAgrees ρ_k.loc φ_k Subst.id ∧
        (∀ j (hj : j < k) (xj : U32),
          termCell en.t.scope (xs[j]'(by omega)).1.val = some (.Free xj) →
          φ_k xj = some ⟨j, hj⟩ ∧ ρ_k.loc xj.val = some (.var ⟨j, hj⟩)) ∧
        (∀ fv, (∀ j (hj : j < k), termCell en.t.scope (xs[j]'(by omega)).1.val ≠ some (.Free fv)) →
          φ_k fv = none) ∧
        (∀ i, Avoids W (xs[k]'(by omega)).2 i) ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Δ_pre) φ_k
          (xs[k]'(by omega)).2 (Metalean.Ctx.entry Δ_params (Nat.zero_le k) hk) ∧
        ExprProjTeleOK L.E L.B L.nodes (xs[k]'(by omega)).2
          (Metalean.Ctx.entry Δ_params (Nat.zero_le k) hk) := by
    intro k hk
    obtain ⟨φ_k, ρ_k, hβk, hPk, -, hFk, hMk, hOutk, hDk⟩ := hPrefOut k (Nat.zero_le k) (by omega)
    have hΔk_eq :
        (splitTele0 (p := k) (q := 0 + xs.length - k) (((.nil : Metalean.Ctx L.ζ L.ps.length 0 0) ++ Δ_out).castEnd (by omega))).1 =
        (splitTele0 (p := k) (q := np - k) (Δ_params.castEnd (by omega))).1 := by
      have h1 : (splitTele0 (p := k) (q := 0 + xs.length - k) (((.nil : Metalean.Ctx L.ζ L.ps.length 0 0) ++ Δ_out).castEnd (by omega))).1 =
          (splitTele0Aux (p := k) (q := np + ni - k) (by omega) (Δ_params ++ Δ_idx)).1 := by
        rw [hNilApp, hSplitEq]
        dsimp only [Δ_cast, splitTele0]
        rw [splitTele0Aux_fst_castEnd, splitTele0Aux_fst_castEnd]
        have hq : 0 + xs.length - k = np + ni - k := by omega
        have hAux : ∀ {q₁ q₂ : Nat} (hq : q₁ = q₂) (h1 : 0 + xs.length = k + q₁) (h2 : 0 + xs.length = k + q₂)
            (T : Metalean.Ctx L.ζ L.ps.length 0 (0 + xs.length)),
            (splitTele0Aux (p := k) (q := q₁) h1 T).1 = (splitTele0Aux (p := k) (q := q₂) h2 T).1 := by
          intro q₁ q₂ hq _ _ _; subst hq; rfl
        exact hAux hq (by omega) (by omega) Δ_out
      rw [h1, splitTele0Aux_fst_append_tail (Nat.le_of_lt hk) Δ_params]
      dsimp only [splitTele0]
      rw [splitTele0Aux_fst_castEnd]
    have hEntryEq :
        Metalean.Ctx.entry ((.nil : Metalean.Ctx L.ζ L.ps.length 0 0) ++ Δ_out) (Nat.zero_le k) (by omega) =
        Metalean.Ctx.entry Δ_params (Nat.zero_le k) hk := by
      rw [hNilApp]
      have h1 : Metalean.Ctx.entry Δ_cast (Nat.zero_le k) (by omega) =
          Metalean.Ctx.entry Δ_out (Nat.zero_le k) (by omega) := entry_castEnd hLen0 Δ_out (Nat.zero_le k) (by omega)
      rw [← h1, ← hSplitEq]
      exact entry_append_left Δ_params Δ_idx hk
    obtain ⟨hAvk, hDk1, hDk2⟩ := hDk (by omega)
    rw [hΔk_eq] at hPk hDk1
    rw [hEntryEq] at hDk1 hDk2
    refine ⟨φ_k, ρ_k, hβk, hPk, hFk, fun j hj xj hcj => ?_, fun fv hnot => ?_, ?_, ?_, ?_⟩
    · simpa using hMk j hj xj hcj
    · simpa using hOutk fv (by simpa using hnot)
    · simpa using hAvk
    · simpa using hDk1
    · simpa using hDk2
  have hPFinal : ∃ φF', P_ctx (Δ_params ++ Δ_idx) φF' := by
    have hAux : ∀ (m : Nat) (hm : 0 + xs.length = m) (Δ₁ : Metalean.Ctx L.ζ L.ps.length 0 m),
        Δ₁ = ((.nil : Metalean.Ctx L.ζ L.ps.length 0 0) ++ Δ_out).castEnd hm →
        ∃ φF', P_ctx Δ₁ φF' := by
      intro m hm Δ₁ hEq
      cases hm
      rw [hEq]
      exact ⟨φF, by simpa using hPOut⟩
    exact hAux (np + ni) hLen0 (Δ_params ++ Δ_idx) (by rw [hSplitEq, hNilApp])
  refine ⟨Δ_params, Δ_idx, φ_params, ρ_params, lv, ty',
    hSplitWF.1, hSplitWF.2, hPFinal, hβP, hPartP, hFreeP,
    fun k hk xi hci => by simpa using hMapP k hk xi hci,
    fun fv hnot => by simpa using hOutP fv (fun j hj => hnot j (by omega)), hCleanP,
    hBfs, hBindersP, ?_, hLvDen, rawSort, hTyD, hTyP, ?_⟩
  · rw [hSplitEq]
    simpa [Δ_cast] using hPrefOut
  rwa [← hCastPi, ← hSplitEq] at hTyPi

/-- Specialization of `formerCert_to_teleWF_inv` with trivial `P_ctx := fun _ _ => True`. -/
theorem formerCert_to_teleWF {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx}
    {en : nbe.Engine} {gs : Option inductive.Gadgets} {params : alloc.vec.Vec U32} {np ni : Nat} {ty : U32}
    {xs : List (U32 × U32)} {ul : Lvl}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : StringKnownClean W S)
    (hkm : GenKnownMatch W g)
    (huns : Δ.unsafe_ = false)
    (L : LogicalWorld)
    (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hnd : ∀ u : U32, W.node u = termCell en.t.scope u.val)
    (hLnd : L.nodes = termCell en.t.scope)
    (hLps : L.ps = Δ.params) (hLu : L.unsafe_ = false)
    (hLsrc : ∀ u : U32, L.srcLevels u.val = arenaCell en.t.u.levels u.val)
    (hLen : xs.length = np + ni)
    (hfc : FormerCertClean W T Δ en gs params ty np xs ul)
    (d : Nat)
    (hTyNoFree : ∀ i, ¬ CTermFrees W.node ty i)
    (hKTy : ∀ c, CTermNames W.node ty c → S c = false)
    (hBinderLoc : ∀ (k : Nat) (hk : k < xs.length) (xi : U32),
      termCell en.t.scope (xs[k]'hk).1.val = some (.Free xi) →
      ∀ {m : Nat} (_hm : m = k) (Γk : Metalean.Ctx L.ζ L.ps.length 0 m) (ρk : VarMap L.ζ L.ps.length m)
        (φk : U32 → Option (Var m)) (Ak : Expr L.ζ L.ps.length m) (uk : Level L.ps.length),
        L.E[Γk] ⊢ ok →
        RigidDomBelow ρk.rigid d →
        LocalsPartialOK W L Γk ρk (T Δ.context) →
        FreeMapAgrees ρk.loc φk Subst.id →
        (∀ lid l, T Δ.context lid = some l → (ρk.loc l.index).isSome →
          CleanVal W S (fun idx => (ρk.loc idx).isSome) l.ty ∧
          (∀ eVal, l.value = some eVal →
            CleanTerm W S (fun idx => (ρk.loc idx).isSome) eVal)) →
        (∀ (j : Nat) (hj : j < k) (xj : U32),
          termCell en.t.scope (xs[j]'(Nat.lt_trans hj hk)).1.val = some (.Free xj) →
          (ρk.loc xj.val).isSome) →
        ρk.loc xi.val = none →
        (∀ i, Avoids W (xs[k]'hk).2 i) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Γk) φk (xs[k]'hk).2 Ak →
        ExprProjTeleOK L.E L.B L.nodes (xs[k]'hk).2 Ak →
        (L.E[Γk] ⊢ Ak : .sort uk) →
        ∀ lid l, T Δ.context lid = some l → l.index = xi.val →
          l.ty.Below 0 ∧ l.value = none ∧
          CleanVal W S (fun idx => (ρk.loc idx).isSome) l.ty ∧
          ∃ T_slot, RepC W L Γk ρk l.ty T_slot ∧ (L.E[Γk] ⊢ Ak ≡ T_slot typ)) :
    ∃ (Δ_params : Metalean.Ctx L.ζ L.ps.length 0 np)
      (Δ_idx : Metalean.Ctx L.ζ L.ps.length np (np + ni))
      (φ_params : U32 → Option (Var np))
      (ρ_params : VarMap L.ζ L.ps.length np)
      (lv : Level L.ps.length) (ty' : Expr L.ζ L.ps.length 0),
      TeleWF L.E (fun _ => True) .nil Δ_params ∧
      TeleWF L.E (fun _ => True) Δ_params Δ_idx ∧
      RigidDomBelow ρ_params.rigid d ∧
      LocalsPartialOK W L Δ_params ρ_params (T Δ.context) ∧
      FreeMapAgrees ρ_params.loc φ_params Subst.id ∧
      (∀ k (hk : k < np) (xi : U32),
        termCell en.t.scope (xs[k]'(by omega)).1.val = some (.Free xi) →
        φ_params xi = some ⟨k, hk⟩ ∧ ρ_params.loc xi.val = some (.var ⟨k, hk⟩)) ∧
      (∀ fv, (∀ k (hk : k < np), termCell en.t.scope (xs[k]'(by omega)).1.val ≠ some (.Free fv)) →
        φ_params fv = none) ∧
      (∀ lid l, T Δ.context lid = some l → (ρ_params.loc l.index).isSome →
        CleanVal W S (fun idx => (ρ_params.loc idx).isSome) l.ty ∧
        (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ_params.loc idx).isSome) eVal)) ∧
      (∀ k (hk : k < xs.length), BinderFact W T Δ en gs params np k (xs[k]'hk)) ∧
      (∀ k (hk : k < np),
        let Δ_pre : Metalean.Ctx L.ζ L.ps.length 0 k :=
          (splitTele0 (p := k) (q := np - k) (Δ_params.castEnd (by omega))).1
        ∃ (φ_k : U32 → Option (Var k)) (ρ_k : VarMap L.ζ L.ps.length k),
          RigidDomBelow ρ_k.rigid d ∧
          LocalsPartialOK W L Δ_pre ρ_k (T Δ.context) ∧
          FreeMapAgrees ρ_k.loc φ_k Subst.id ∧
          (∀ j (hj : j < k) (xj : U32),
            termCell en.t.scope (xs[j]'(by omega)).1.val = some (.Free xj) →
            φ_k xj = some ⟨j, hj⟩ ∧ ρ_k.loc xj.val = some (.var ⟨j, hj⟩)) ∧
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele Δ_pre) φ_k
            (xs[k]'(by omega)).2 (Metalean.Ctx.entry Δ_params (Nat.zero_le k) hk) ∧
          ExprProjTeleOK L.E L.B L.nodes (xs[k]'(by omega)).2
            (Metalean.Ctx.entry Δ_params (Nat.zero_le k) hk)) ∧
      LvlDenotes L.ps ul lv ∧
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup .nil (fun _ => none) ty ty' ∧
      ExprProjTeleOK L.E L.B L.nodes ty ty' ∧
      (L.E[.nil] ⊢ ty' ≡ (Δ_params ++ Δ_idx).pi (.sort lv) typ) := by
  obtain ⟨_, indexed⟩ := hfc
  obtain ⟨Δ_params, Δ_idx, φ_params, ρ_params, lv, ty', h1, h2, _, h3, h4, h5, h6, h6a, h6b, h7, h8, -, h9, -, h10,
    h11, h12⟩ :=
    formerCert_to_teleWF_inv S hSubW hKn (fun _ => hStr) hkm huns L hL hRes hnd hLnd hLps hLu hLsrc
      (fun _ _ => True) trivial hLen indexed d hTyNoFree hKTy
      (fun k hk xi hci m hm Γk ρk φk Ak uk hΓk _ hβk hPk hFk hCTk hPrek hFresh hav hD hP hA =>
        ⟨trivial, hBinderLoc k hk xi hci hm Γk ρk φk Ak uk hΓk hβk hPk hFk hCTk hPrek hFresh hav hD hP hA⟩)
  exact ⟨Δ_params, Δ_idx, φ_params, ρ_params, lv, ty', h1, h2, h3, h4, h5, h6, h6a, h6b, h7,
    fun k hk => let ⟨φ_k, ρ_k, a, b, c, d', _, _, e, f⟩ := h8 k hk; ⟨φ_k, ρ_k, a, b, c, d', e, f⟩,
    h9, h10, h11, h12⟩

/-! ### 3. `bindRaw` / `apps` Denotation & `FieldCert` Level Bridges -/

private theorem forall₂_append_singleton_inv {α β : Type _} {R : α → β → Prop}
    {xs : List α} {x : α} {ys : List β} {y : β}
    (h : List.Forall₂ R (xs ++ [x]) (ys ++ [y])) :
    List.Forall₂ R xs ys ∧ R x y := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      cases h with
      | cons hxy hnil => cases hnil; exact ⟨.nil, hxy⟩
    | cons y' ys' =>
      have hl := h.length_eq; simp at hl
  | cons x' xs' ih =>
    cases ys with
    | nil =>
      have hl := h.length_eq; simp at hl
    | cons y' ys' =>
      cases h with
      | cons hxy hrest =>
        obtain ⟨h1, h2⟩ := ih hrest
        exact ⟨.cons hxy h1, h2⟩


/-- Close a stack of free variables `clos` (head = innermost binder at de Bruijn depth `d`,
tail = outer binders at depths `d + 1, d + 2, ...`). -/
def closeStack (r : RawTerm) : List U32 → Nat → RawTerm
  | [], _ => r
  | x :: xs, d => closeStack (r.close x d) xs (d + 1)

theorem closeStack_binderRaw (lam : Bool) (rT rb : RawTerm) :
    ∀ (clos : List U32) (d : Nat),
      closeStack (binderRaw lam rT rb) clos d =
        binderRaw lam (closeStack rT clos d) (closeStack rb clos (d + 1))
  | [], _ => rfl
  | x :: xs, d => by
    have h1 : (binderRaw lam rT rb).close x d = binderRaw lam (rT.close x d) (rb.close x (d + 1)) := by
      cases lam <;> rfl
    simp only [closeStack, h1]
    exact closeStack_binderRaw lam (rT.close x d) (rb.close x (d + 1)) xs (d + 1)

/-- Extend `φ` by a reversed stack `clos` (head = newest/innermost variable `⟨k + clos.length - 1, _⟩`,
tail = earlier variables), matching `closeStack`. -/
def extendFreeStack : {k : Nat} → (U32 → Option (Var k)) → (clos : List U32) →
    U32 → Option (Var (k + clos.length))
  | _, φ, [] => φ
  | _, φ, x :: xs => extendFree (extendFreeStack φ xs) x

/-- Multi-variable closing invariance (`closeStack`): abstracting a stack of fresh free variables
`clos` back into de Bruijn indices `0, 1, ..., clos.length - 1` yields the exact same
`Metalean.Expr` under `liftFreeN clos.length φ` (no intermediate arena handles required!). -/
private theorem exprDenotes_closeStack_aux {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k : Nat} (φ₀ : U32 → Option (Var k)) (clos : List U32)
    (_hfresh : ∀ x ∈ clos, φ₀ x = none) (hndClos : clos.Nodup) :
    ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
      {e : U32} {e' : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ (d : Nat) (hn : n = k + clos.length + d),
      (∀ fv, φ fv = (liftFreeN d (extendFreeStack φ₀ clos) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) →
      ∀ {rb : RawTerm} {eCl : U32},
      RawTermDenotes nodes e rb →
      RawTermDenotes nodes eCl (closeStack rb clos d) →
      ExprDenotes E K B nodes levels ps hnodup Ξ
        (fun fv => (liftFreeN d (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) eCl e' ∧
      ExprProjTeleOK E B nodes eCl e' := by
  have hcloseBound : ∀ (idx : Nat) (cs : List U32) (d : Nat),
      closeStack (.bound idx) cs d = .bound idx := by
    intro idx cs; induction cs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih (d + 1)
  have hcloseSort : ∀ (l : U32) (cs : List U32) (d : Nat),
      closeStack (.sort l) cs d = .sort l := by
    intro l cs; induction cs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih (d + 1)
  have hcloseConst : ∀ (nm : U32) (us : List U32) (cs : List U32) (d : Nat),
      closeStack (.const nm us) cs d = .const nm us := by
    intro nm us cs; induction cs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih (d + 1)
  have hcloseNat : ∀ (kn : Nat) (cs : List U32) (d : Nat),
      closeStack (.natLit kn) cs d = .natLit kn := by
    intro kn cs; induction cs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih (d + 1)
  have hcloseStr : ∀ (s : String) (cs : List U32) (d : Nat),
      closeStack (.strLit s) cs d = .strLit s := by
    intro s cs; induction cs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih (d + 1)
  have hcloseApp : ∀ (rf ra : RawTerm) (cs : List U32) (d : Nat),
      closeStack (.app rf ra) cs d = .app (closeStack rf cs d) (closeStack ra cs d) := by
    intro rf ra cs; induction cs generalizing rf ra with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih _ _ (d + 1)
  have hcloseLam : ∀ (rt rb : RawTerm) (cs : List U32) (d : Nat),
      closeStack (.lam rt rb) cs d = .lam (closeStack rt cs d) (closeStack rb cs (d + 1)) := by
    intro rt rb cs; induction cs generalizing rt rb with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih _ _ (d + 1)
  have hclosePi : ∀ (rt rb : RawTerm) (cs : List U32) (d : Nat),
      closeStack (.pi rt rb) cs d = .pi (closeStack rt cs d) (closeStack rb cs (d + 1)) := by
    intro rt rb cs; induction cs generalizing rt rb with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih _ _ (d + 1)
  have hcloseLet : ∀ (rt rv rb : RawTerm) (cs : List U32) (d : Nat),
      closeStack (.letE rt rv rb) cs d =
        .letE (closeStack rt cs d) (closeStack rv cs d) (closeStack rb cs (d + 1)) := by
    intro rt rv rb cs; induction cs generalizing rt rv rb with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih _ _ _ (d + 1)
  have hcloseProj : ∀ (o idx : U32) (rs : RawTerm) (cs : List U32) (d : Nat),
      closeStack (.proj o idx rs) cs d = .proj o idx (closeStack rs cs d) := by
    intro o idx rs cs; induction cs generalizing rs with
    | nil => intro _; rfl
    | cons x xs ih => intro d; exact ih _ (d + 1)
  have hcloseFree : ∀ (fv : U32) (cs : List U32) (d : Nat) (hnd : cs.Nodup),
      (∀ (j : Nat) (hj : j < cs.length), cs[j]'hj = fv → closeStack (.free fv) cs d = .bound (d + j)) ∧
      (fv ∉ cs → closeStack (.free fv) cs d = .free fv) := by
    intro fv cs; induction cs with
    | nil => intro d _; exact ⟨fun _ hj => absurd hj (by simp), fun _ => rfl⟩
    | cons x xs ih =>
      intro d hnd
      obtain ⟨hxmem, hndxs⟩ := List.nodup_cons.mp hnd
      refine ⟨fun j hj heq => ?_, fun hnot => ?_⟩
      · cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at heq; subst heq
          simp only [closeStack, RawTerm.close, ↓reduceIte]
          rw [hcloseBound, Nat.add_zero]
        | succ j' =>
          simp only [List.getElem_cons_succ] at heq
          have hj' : j' < xs.length := by simpa using hj
          have hne : fv ≠ x := fun h => hxmem (h ▸ heq ▸ List.getElem_mem hj')
          simp only [closeStack, RawTerm.close, hne, ↓reduceIte]
          rw [(ih (d + 1) hndxs).1 j' hj' heq]
          congr 1; omega
      · have hne : fv ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
        have hnotxs : fv ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
        simp only [closeStack, RawTerm.close, hne, ↓reduceIte]
        exact (ih (d + 1) hndxs).2 hnotxs
  have hextFree : ∀ (fv : U32) (cs : List U32) (hnd : cs.Nodup),
      (∀ (j : Nat) (hj : j < cs.length), cs[j]'hj = fv →
        extendFreeStack φ₀ cs fv = some ⟨k + cs.length - 1 - j, by omega⟩) ∧
      (fv ∉ cs →
        extendFreeStack φ₀ cs fv = liftFreeN cs.length φ₀ fv) := by
    intro fv cs; induction cs with
    | nil => intro _; exact ⟨fun _ hj => absurd hj (by simp), fun _ => rfl⟩
    | cons x xs ih =>
      intro hnd
      obtain ⟨hxmem, hndxs⟩ := List.nodup_cons.mp hnd
      refine ⟨fun j hj heq => ?_, fun hnot => ?_⟩
      · cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at heq; subst heq
          simp only [extendFreeStack, extendFree, ↓reduceIte, Option.some.injEq]
          exact Fin.ext (by simp [List.length_cons])
        | succ j' =>
          simp only [List.getElem_cons_succ] at heq
          have hj' : j' < xs.length := by simpa using hj
          have hne : fv ≠ x := fun h => hxmem (h ▸ heq ▸ List.getElem_mem hj')
          simp only [extendFreeStack, extendFree, hne, ↓reduceIte, liftFree]
          rw [(ih hndxs).1 j' hj' heq, Option.map_some]
          exact congrArg some (Fin.ext (by dsimp; omega))
      · have hne : fv ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
        have hnotxs : fv ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
        simp only [extendFreeStack, extendFree, hne, ↓reduceIte, liftFree]
        rw [(ih hndxs).2 hnotxs]; rfl
  intro n m Ξ φ e e' hden
  induction hden with
  | @bound n m Ξ φ e idx hlt hc =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      rw [hcloseBound] at heCl
      obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv heCl
      have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
      subst hidx
      exact ⟨.bound hlt hc2, .bound hc2⟩
    | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @free n m Ξ φ e fv v hc hfv =>
    intro _ d hn hφ rb eCl hrb heCl
    cases hrb with
    | free hc' =>
      rw [hc] at hc'; cases hc'
      by_cases hmem : fv ∈ clos
      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
        rw [(hcloseFree fv clos d hndClos).1 j hj hget] at heCl
        obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv heCl
        rw [hφ fv, liftFreeN_apply, (hextFree fv clos hndClos).1 j hj hget] at hfv
        simp only [Option.map_some, Option.some.injEq] at hfv
        have hvEq : v = ⟨n - 1 - idx2.val, by omega⟩ := by
          cases hfv; exact Fin.ext (by dsimp; omega)
        rw [hvEq]
        exact ⟨.bound (by omega) hc2, .bound hc2⟩
      · rw [(hcloseFree fv clos d hndClos).2 hmem] at heCl
        cases heCl with | free hc2 =>
        rw [hφ fv, liftFreeN_apply, (hextFree fv clos hndClos).2 hmem, ← liftFreeN_apply] at hfv
        exact ⟨.free hc2 hfv, .free hc2⟩
    | bound hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @sort n m Ξ φ e l u hc hu =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      rw [hcloseSort] at heCl
      cases heCl with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | bound hc' | free hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @const n m Ξ φ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      rw [hcloseConst] at heCl
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv heCl
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | bound hc' | free hc' | sort hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hcp hptf hpta =>
        rw [hc] at hcp; cases hcp
        rw [hcloseApp] at heCl
        cases heCl with | app hc2 hf2 ha2 =>
        obtain ⟨df, pf⟩ := ihf hptf d hn hφ hrf hf2
        obtain ⟨da, pa⟩ := iha hpta d hn hφ hra ha2
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | const hcp | natLit hcp | strLit hcp => simp only [hc, Option.some.injEq, reduceCtorEq] at hcp
    | bound hc' | free hc' | sort hc' | const hc' | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        rw [hcloseLam] at heCl
        cases heCl with | lam hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (extendFreeStack φ₀ clos) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1))) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (extendFreeStack φ₀ clos) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFreeN clos.length φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | const hcp | natLit hcp | strLit hcp => simp only [hc, Option.some.injEq, reduceCtorEq] at hcp
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        rw [hclosePi] at heCl
        cases heCl with | pi hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (extendFreeStack φ₀ clos) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1))) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (extendFreeStack φ₀ clos) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFreeN clos.length φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | const hcp | natLit hcp | strLit hcp => simp only [hc, Option.some.injEq, reduceCtorEq] at hcp
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _
    | letE hc' _ _ _ | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hcp hptt hptv hptb =>
        rw [hc] at hcp; cases hcp
        rw [hcloseLet] at heCl
        cases heCl with | letE hc2 ht2 hv2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt ht2
        obtain ⟨dv, pv⟩ := ihv hptv d hn hφ hrv hv2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (extendFreeStack φ₀ clos) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1))) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases h : liftFreeN d (extendFreeStack φ₀ clos) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (liftFreeN clos.length φ₀) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases h : liftFreeN d (liftFreeN clos.length φ₀) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | const hcp | natLit hcp | strLit hcp => simp only [hc, Option.some.injEq, reduceCtorEq] at hcp
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | natLit hc' | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @natLit n m Ξ φ e kn t hc hlit =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      rw [hcloseNat] at heCl
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv heCl
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | strLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @strLit n m Ξ φ e s t hc hlit =>
    intro _ d _ _ rb eCl hrb heCl
    cases hrb with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      rw [hcloseStr] at heCl
      cases heCl with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _ | pi hc' _ _
    | letE hc' _ _ _ | natLit hc' | proj hc' _ => rw [hc] at hc'; cases hc'
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt d hn hφ rb eCl hrb heCl
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hpts, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      rw [hcloseProj] at heCl
      cases heCl with | proj hc2 hs2 =>
      obtain ⟨ds, ps'⟩ := ihs hpts d hn hφ hrs hs2
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | bound hc' | free hc' | sort hc' | const hc' | app hc' _ _ | lam hc' _ _
    | pi hc' _ _ | letE hc' _ _ _ | natLit hc' | strLit hc' => rw [hc] at hc'; cases hc'

/-- Multi-variable closing invariance (`closeStack`) at `d = 0`. -/
theorem exprDenotes_closeStack {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k m : Nat} {φ : U32 → Option (Var k)} {clos : List U32}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m}
    {b eCl : U32} {b' : Expr ζ ps.length (k + clos.length)} {rb : RawTerm}
    (hfresh : ∀ x ∈ clos, φ x = none) (hndClos : clos.Nodup)
    (hden : ExprDenotes E K B nodes levels ps hnodup Ξ (extendFreeStack φ clos) b b')
    (hpt : ExprProjTeleOK E B nodes b b')
    (hrb : RawTermDenotes nodes b rb)
    (heCl : RawTermDenotes nodes eCl (closeStack rb clos 0)) :
    ExprDenotes E K B nodes levels ps hnodup Ξ (liftFreeN clos.length φ) eCl b' ∧
    ExprProjTeleOK E B nodes eCl b' := by
  have h := exprDenotes_closeStack_aux φ clos hfresh hndClos hden hpt 0 rfl
    (fun fv => by simp only [liftFreeN]; cases h : extendFreeStack φ clos fv <;> simp) hrb heCl
  have heq : (fun fv => (liftFreeN 0 (liftFreeN clos.length φ) fv).map
      (fun v => (⟨v.val, by omega⟩ : Var (k + clos.length)))) = liftFreeN clos.length φ := by
    funext fv; simp only [liftFreeN]; cases h : liftFreeN clos.length φ fv <;> simp
  rw [heq] at h
  exact h

/-- Structural witness that a list of binder pairs `xs` (with fresh distinct free variables)
denotes a `Metalean` telescope `Δ` starting from `(Ξ, φ)` with already-stacked closed variables
`clos`. -/
inductive BindRawDenotes {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ)
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre)
    (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup) {k : Nat} (φ₀ : U32 → Option (Var k)) :
    {m m' : Nat} → (clos : List U32) →
    Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m →
    List (U32 × RawTerm) →
    (clos' : List U32) →
    Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length) →
    Leap.EndStatement.LocalContext ζ ps.length (k + clos'.length) m' → Prop where
  | nil {m : Nat} {clos : List U32} {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m} :
      BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ List.nil clos .nil Ξ
  | cons {m m' : Nat} {clos : List U32} {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m}
      {xi : U32} {rT : RawTerm} {ty : U32} {A : Expr ζ ps.length (k + clos.length)}
      {rest : List (U32 × RawTerm)} {clos' : List U32}
      {Δ_rest : Metalean.Ctx ζ ps.length (k + (xi :: clos).length) (k + clos'.length)}
      {Ξ' : Leap.EndStatement.LocalContext ζ ps.length (k + clos'.length) m'} :
      φ₀ xi = none → xi ∉ clos →
      RawTermDenotes nodes ty rT →
      ExprDenotes E K B nodes levels ps hnodup Ξ (extendFreeStack φ₀ clos) ty A →
      ExprProjTeleOK E B nodes ty A →
      BindRawDenotes E K B nodes levels ps hnodup φ₀ (xi :: clos) (Ξ.snocVar A) rest clos' Δ_rest Ξ' →
      BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ ((xi, rT) :: rest) clos'
        (((.nil : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos.length)).snoc A) ++ Δ_rest)
        Ξ'

/-- **`bindRaw` Denotation Theorem (`BindRawDenotes` → `ExprDenotes` & `ExprProjTeleOK`):**
for any `lam : Bool` (`true` = `Δ.lam b'`, `false` = `Δ.pi b'`), closing a list of fresh free
variables `xs` over body `rb` (`RawTermDenotes nodes e (closeStack (bindRaw lam xs rb) clos 0)`)
directly yields `ExprDenotes` and `ExprProjTeleOK` for `Δ.lam b'` / `Δ.pi b'` from a continuation
on the closed body handle `e_body` (`RawTermDenotes nodes e_body (closeStack rb clos' 0)`),
requiring NO unclosed body handle `b` (directly decoding `Declarations.DeclOut.recTyRaw` and
`Declarations.RuleOut.ruleRaw` / `ihRaw`)! -/
theorem exprDenotes_bindRaw_stack {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup} {k : Nat} {φ₀ : U32 → Option (Var k)}
    (lam : Bool)
    {m m' : Nat} {clos clos' : List U32}
    {Ξ : Leap.EndStatement.LocalContext ζ ps.length (k + clos.length) m}
    {xs : List (U32 × RawTerm)}
    {Δ : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos'.length)}
    {Ξ' : Leap.EndStatement.LocalContext ζ ps.length (k + clos'.length) m'}
    (hbind : BindRawDenotes E K B nodes levels ps hnodup φ₀ clos Ξ xs clos' Δ Ξ') :
    ∀ (_hfresh : ∀ x ∈ clos, φ₀ x = none) (_hndClos : clos.Nodup)
      {e : U32} {rb : RawTerm} {b' : Expr ζ ps.length (k + clos'.length)},
      (∀ {e_body : U32},
        RawTermDenotes nodes e_body (closeStack rb clos' 0) →
        ExprDenotes E K B nodes levels ps hnodup Ξ' (liftFreeN clos'.length φ₀) e_body b' ∧
        ExprProjTeleOK E B nodes e_body b') →
      RawTermDenotes nodes e (closeStack (bindRaw lam xs rb) clos 0) →
      ExprDenotes E K B nodes levels ps hnodup Ξ (liftFreeN clos.length φ₀) e
        (if lam then Δ.lam b' else Δ.pi b') ∧
      ExprProjTeleOK E B nodes e (if lam then Δ.lam b' else Δ.pi b') := by
  induction hbind with
  | nil =>
    intro _ _ e rb b' hBody hE
    cases lam <;> exact hBody hE
  | @cons m m' clos Ξ xi rT ty A rest clos' Δ_rest Ξ' hxiFresh hxiNot hTyR hTyD hTyP hRest ih =>
    intro hfresh hndClos e rb b' hBody hE
    have hfresh' : ∀ x ∈ xi :: clos, φ₀ x = none := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxiFresh
      · exact hfresh x hx
    have hndClos' : (xi :: clos).Nodup := List.nodup_cons.mpr ⟨hxiNot, hndClos⟩
    rw [show bindRaw lam ((xi, rT) :: rest) rb = binderRaw lam rT ((bindRaw lam rest rb).close xi 0) from rfl] at hE
    rw [closeStack_binderRaw] at hE
    have hBodyStack : closeStack ((bindRaw lam rest rb).close xi 0) clos 1 =
        closeStack (bindRaw lam rest rb) (xi :: clos) 0 := rfl
    rw [hBodyStack] at hE
    cases lam with
    | true =>
      simp only [binderRaw, ↓reduceIte] at hE ⊢
      cases hE with | lam hc heT heB =>
      obtain ⟨dA, pA⟩ := exprDenotes_closeStack hfresh hndClos hTyD hTyP hTyR heT
      obtain ⟨dB, pB⟩ := ih hfresh' hndClos' hBody heB
      have hlamCons : (((.nil : Metalean.Ctx ζ ps.length (k + clos.length) (k + clos.length)).snoc A) ++ Δ_rest).lam b' =
          .lam A (Δ_rest.lam b') := by
        simp [Metalean.Ctx.lam, Tele.foldr_append]
      rw [hlamCons]
      exact ⟨.lam hc dA dB, .lam hc pA pB⟩
    | false =>
      simp only [binderRaw, Bool.false_eq_true, ↓reduceIte] at hE ⊢
      cases hE with | pi hc heT heB =>
      obtain ⟨dA, pA⟩ := exprDenotes_closeStack hfresh hndClos hTyD hTyP hTyR heT
      obtain ⟨dB, pB⟩ := ih hfresh' hndClos' hBody heB
      rw [ctx_pi_cons]
      exact ⟨.pi hc dA dB, .pi hc pA pB⟩

private theorem liftFreeN_none {n : Nat} (d : Nat) :
    liftFreeN (n := n) d (fun _ => none) = fun _ => none := by
  funext fv
  rw [liftFreeN_apply]
  rfl

/-- Closed-context continuation corollary of `exprDenotes_bindRaw_stack` (`clos = []`,
`φ₀ = fun _ => none`): directly decodes `Declarations.DeclOut.recTyRaw` and
`Declarations.RuleOut.ruleRaw` / `ihRaw` closed handles with zero unclosed body handle `b`! -/
theorem exprDenotes_bindRaw_closed_cont {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    (lam : Bool) {m' : Nat} {clos' : List U32}
    {xs : List (U32 × RawTerm)}
    {Δ : Metalean.Ctx ζ ps.length 0 (0 + clos'.length)}
    {Ξ' : Leap.EndStatement.LocalContext ζ ps.length (0 + clos'.length) m'}
    (hbind : BindRawDenotes E K B nodes levels ps hnodup (fun _ => none) List.nil .nil xs clos' Δ Ξ')
    {e : U32} {rb : RawTerm} {b' : Expr ζ ps.length (0 + clos'.length)}
    (hBody : ∀ {e_body : U32},
      RawTermDenotes nodes e_body (closeStack rb clos' 0) →
      ExprDenotes E K B nodes levels ps hnodup Ξ' (fun _ => none) e_body b' ∧
      ExprProjTeleOK E B nodes e_body b')
    (hE : RawTermDenotes nodes e (bindRaw lam xs rb)) :
    ExprDenotes E K B nodes levels ps hnodup .nil (fun _ => none) e
      (if lam then Δ.lam b' else Δ.pi b') ∧
    ExprProjTeleOK E B nodes e (if lam then Δ.lam b' else Δ.pi b') :=
  exprDenotes_bindRaw_stack lam hbind (fun _ h => by cases h) .nil
    (fun hEb => by rw [liftFreeN_none]; exact hBody hEb) hE

/-- Unclosed-handle corollary of `exprDenotes_bindRaw_closed_cont` (for callers like `CtorArg` that
also expose an arena handle `b` denoting the unclosed body `rb`). -/
theorem exprDenotes_bindRaw_closed {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    (lam : Bool) {m' : Nat} {clos' : List U32}
    {xs : List (U32 × RawTerm)}
    {Δ : Metalean.Ctx ζ ps.length 0 (0 + clos'.length)}
    {Ξ' : Leap.EndStatement.LocalContext ζ ps.length (0 + clos'.length) m'}
    (hbind : BindRawDenotes E K B nodes levels ps hnodup (fun _ => none) List.nil .nil xs clos' Δ Ξ')
    (hndClos' : clos'.Nodup)
    {e b : U32} {rb : RawTerm} {b' : Expr ζ ps.length (0 + clos'.length)}
    (hBR : RawTermDenotes nodes b rb)
    (hBD : ExprDenotes E K B nodes levels ps hnodup Ξ' (extendFreeStack (fun _ => none) clos') b b')
    (hBP : ExprProjTeleOK E B nodes b b')
    (hE : RawTermDenotes nodes e (bindRaw lam xs rb)) :
    ExprDenotes E K B nodes levels ps hnodup .nil (fun _ => none) e
      (if lam then Δ.lam b' else Δ.pi b') ∧
    ExprProjTeleOK E B nodes e (if lam then Δ.lam b' else Δ.pi b') :=
  exprDenotes_bindRaw_stack lam hbind (fun _ h => by cases h) .nil
    (fun hEb => exprDenotes_closeStack (fun _ _ => rfl) hndClos' hBD hBP hBR hEb) hE

section
open Metalean Metalean.Checker.Value CategoryTheory Layered.Nbe Layered.Nbe.Sound

theorem revLen (xs : List U32) : xs.reverse.length = xs.length := by simp

theorem extendFreeStack_getElem {k : Nat} (φ₀ : U32 → Option (Var k)) :
    ∀ (clos : List U32), clos.Nodup → ∀ (j : Nat) (hj : j < clos.length),
      extendFreeStack φ₀ clos (clos[j]'hj) = some ⟨k + clos.length - 1 - j, by omega⟩
  | [], _, j, hj => absurd hj (Nat.not_lt_zero _)
  | x :: xs, hnd, j, hj => by
    cases j with
    | zero => simp [extendFreeStack, extendFree]
    | succ j =>
      have hne : xs[j]'(by simp at hj; omega) ≠ x := by
        intro he
        exact (List.nodup_cons.mp hnd).1 (he ▸ List.getElem_mem _)
      have ih := extendFreeStack_getElem φ₀ xs (List.nodup_cons.mp hnd).2 j (by simp at hj; omega)
      simp only [List.getElem_cons_succ, extendFreeStack, extendFree, hne, ↓reduceIte, liftFree, ih,
        Option.map_some]
      congr 1
      ext
      simp only [Fin.val_castSucc, List.length_cons]
      omega

theorem extendFreeStack_not_mem {k : Nat} (φ₀ : U32 → Option (Var k)) :
    ∀ (clos : List U32) (fv : U32), fv ∉ clos →
      extendFreeStack φ₀ clos fv = (φ₀ fv).map (fun v => ⟨v.val, by omega⟩)
  | [], fv, _ => by cases h : φ₀ fv <;> simp [extendFreeStack, h]
  | x :: xs, fv, hfv => by
    have hne : fv ≠ x := fun he => hfv (he ▸ List.mem_cons_self)
    have ih := extendFreeStack_not_mem φ₀ xs fv (fun hm => hfv (List.mem_cons_of_mem _ hm))
    simp only [extendFreeStack, extendFree, hne, ↓reduceIte, liftFree, ih, Option.map_map]
    cases φ₀ fv <;> rfl

/-- **Opening invariance (`RawTerm.substBlock` of fresh free variables):** replacing the bound
variables `d, …, d + xs.length - 1` of a term by the fresh free variables `xs` gives the same
`Metalean.Expr`, reading the frees through `extendFreeStack φ₀ xs.reverse`. -/
theorem exprDenotes_openFree_aux {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k : Nat} (φ₀ : U32 → Option (Var k)) (xs : List U32) (hfresh : ∀ x ∈ xs, φ₀ x = none)
    (hnd : xs.Nodup) :
    ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
      {e : U32} {e' : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ (d : Nat) (hn : n = k + xs.length + d),
      (∀ fv, φ fv = (liftFreeN d (liftFreeN xs.length φ₀) fv).map (fun v => ⟨v.val, by omega⟩)) →
      ∀ {rb : RawTerm} {e2 : U32},
      RawTermDenotes nodes e rb →
      rb.maxBound ≤ d + xs.length →
      RawTermDenotes nodes e2 (rb.substBlock (xs.map .free) d) →
      ExprDenotes E K B nodes levels ps hnodup Ξ
        (fun fv => (liftFreeN d (extendFreeStack φ₀ xs.reverse) fv).map (fun v => ⟨v.val, by have := revLen xs; omega⟩)) e2 e' ∧
      ExprProjTeleOK E B nodes e2 e' := by
  intro n m Ξ φ e e' hden
  induction hden with
  | @bound n m Ξ φ e idx hlt hc =>
    intro _ d hn _ rb e2 hrb hmb he2
    cases hrb with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound] at hmb
      by_cases hltD : idx.val < d
      · simp only [RawTerm.substBlock, hltD, ↓reduceIte] at he2
        obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv he2
        have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
        subst hidx
        exact ⟨.bound hlt hc2, .bound hc2⟩
      · have hrel : idx.val - d < (xs.map RawTerm.free).length := by simp; omega
        simp only [RawTerm.substBlock, hltD, ↓reduceIte, hrel, ↓reduceDIte, List.getElem_map,
          RawTerm.shift] at he2
        cases he2 with | free hc2 =>
        have hj : idx.val - d < xs.reverse.length := by simp; omega
        have hget : xs.reverse[idx.val - d]'hj = xs[xs.length - 1 - (idx.val - d)]'(by omega) := by
          rw [List.getElem_reverse]
        have hmem := extendFreeStack_getElem φ₀ xs.reverse (List.nodup_reverse.mpr hnd) (idx.val - d) hj
        rw [hget] at hmem
        have hmap : (liftFreeN d (extendFreeStack φ₀ xs.reverse) (xs[xs.length - 1 - (idx.val - d)]'(by omega))).map
            (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var n)) = some ⟨n - 1 - idx.val, by omega⟩ := by
          rw [liftFreeN_apply, hmem]
          simp only [Option.map_some, List.length_reverse]
          congr 1
          ext
          simp only
          omega
        simp only [List.length_map] at hc2
        exact ⟨.free hc2 hmap, .free hc2⟩
    | _ => simp_all
  | @free n m Ξ φ e fv v hc hfv =>
    intro _ d hn hφ rb e2 hrb _ he2
    cases hrb with
    | free hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      cases he2 with | free hc2 =>
      have hnm : fv ∉ xs := by
        intro hm
        rw [hφ fv, liftFreeN_apply, liftFreeN_apply, hfresh fv hm] at hfv
        simp at hfv
      have hfv' : (liftFreeN d (extendFreeStack φ₀ xs.reverse) fv).map (fun v => ⟨v.val, by have := revLen xs; omega⟩) = some v := by
        rw [← hfv, hφ fv, liftFreeN_apply, liftFreeN_apply, liftFreeN_apply,
          extendFreeStack_not_mem φ₀ xs.reverse fv (by simpa using hnm)]
        simp only [Option.map_map]
        rfl
      exact ⟨.free hc2 hfv', .free hc2⟩
    | _ => simp_all
  | @sort n m Ξ φ e l u hc hu =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      cases he2 with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | _ => simp_all
  | @const n m Ξ φ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv he2
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | _ => simp_all
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hcp hptf hpta =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substBlock] at he2
        cases he2 with | app hc2 hf2 ha2 =>
        obtain ⟨df, pf⟩ := ihf hptf d hn hφ hrf hmb.1 hf2
        obtain ⟨da, pa⟩ := iha hpta d hn hφ hra hmb.2 ha2
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | _ => simp_all
    | _ => simp_all
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | lam hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substBlock] at he2
        cases he2 with | lam hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (liftFreeN xs.length φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases liftFreeN d (liftFreeN xs.length φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases liftFreeN d (extendFreeStack φ₀ xs.reverse) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | pi hc' hrt hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hptt hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substBlock] at he2
        cases he2 with | pi hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (liftFreeN xs.length φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases liftFreeN d (liftFreeN xs.length φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases liftFreeN d (extendFreeStack φ₀ xs.reverse) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | letE hc' hrt hrv hrb' =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hcp hptt hptv hptb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        simp only [RawTerm.substBlock] at he2
        cases he2 with | letE hc2 ht2 hv2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hptt d hn hφ hrt hmb.1 ht2
        obtain ⟨dv, pv⟩ := ihv hptv d hn hφ hrv hmb.2.1 hv2
        have hφ' : ∀ fv, liftFree φ fv =
            (liftFreeN (d + 1) (liftFreeN xs.length φ₀) fv).map (fun v => ⟨v.val, by omega⟩) := by
          intro fv; simp only [liftFree, hφ fv, liftFreeN, Option.map_map]
          cases liftFreeN d (liftFreeN xs.length φ₀) fv <;> rfl
        obtain ⟨db, pb⟩ := ihb hptb (d + 1) (by omega) hφ' hrb' (by omega) hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (extendFreeStack φ₀ xs.reverse) fv).map
              (fun v => (⟨v.val, by have := revLen xs; omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases liftFreeN d (extendFreeStack φ₀ xs.reverse) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | _ => simp_all
    | _ => simp_all
  | @natLit n m Ξ φ e kn t hc hlit =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv he2
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | _ => simp_all
  | @strLit n m Ξ φ e s t hc hlit =>
    intro _ d _ _ rb e2 hrb _ he2
    cases hrb with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      cases he2 with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | _ => simp_all
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt d hn hφ rb e2 hrb hmb he2
    cases hrb with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hpts, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      simp only [RawTerm.maxBound] at hmb
      simp only [RawTerm.substBlock] at he2
      cases he2 with | proj hc2 hs2 =>
      obtain ⟨ds, ps'⟩ := ihs hpts d hn hφ hrs hmb hs2
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all


theorem closeStack_app (f a : RawTerm) : ∀ (clos : List U32) (D : Nat),
    closeStack (.app f a) clos D = .app (closeStack f clos D) (closeStack a clos D)
  | [], _ => rfl
  | x :: xs, D => closeStack_app (f.close x D) (a.close x D) xs (D + 1)

theorem closeStack_letE (t v b : RawTerm) : ∀ (clos : List U32) (D : Nat),
    closeStack (.letE t v b) clos D = .letE (closeStack t clos D) (closeStack v clos D) (closeStack b clos (D + 1))
  | [], _ => rfl
  | x :: xs, D => closeStack_letE (t.close x D) (v.close x D) (b.close x (D + 1)) xs (D + 1)

theorem closeStack_proj (nm i : U32) (s : RawTerm) : ∀ (clos : List U32) (D : Nat),
    closeStack (.proj nm i s) clos D = .proj nm i (closeStack s clos D)
  | [], _ => rfl
  | x :: xs, D => closeStack_proj nm i (s.close x D) xs (D + 1)

/-- A term without free variables or loose bound variables other than `.bound` is untouched by closing. -/
theorem closeStack_atom (t : RawTerm) (h : ∀ v D, t.close v D = t) : ∀ (clos : List U32) (D : Nat),
    closeStack t clos D = t
  | [], _ => rfl
  | x :: xs, D => by simp only [closeStack, h]; exact closeStack_atom t h xs (D + 1)

theorem closeStack_free_getElem : ∀ {clos : List U32} (_ : clos.Nodup) (D p : Nat) (hp : p < clos.length),
    closeStack (.free clos[p]) clos D = .bound (D + p)
  | [], _, _, _, hp => absurd hp (Nat.not_lt_zero _)
  | x :: xs, hnd, D, 0, _ => by
    simp only [closeStack, List.getElem_cons_zero, RawTerm.close, ↓reduceIte]
    exact (closeStack_atom (.bound D) (fun _ _ => rfl) xs (D + 1)).trans (by simp)
  | x :: xs, hnd, D, p + 1, hp => by
    have hnd' := List.nodup_cons.mp hnd
    have hne : xs[p]'(by simp at hp; omega) ≠ x := fun h => hnd'.1 (h ▸ List.getElem_mem _)
    simp only [closeStack, List.getElem_cons_succ, RawTerm.close, hne, ↓reduceIte]
    rw [closeStack_free_getElem hnd'.2 (D + 1) p (by simp at hp; omega)]
    congr 1
    omega

/-- Closing the substituted free variables back gives the term, when it has no free variables and its
loose bound variables are the substituted ones. -/
theorem closeStack_substBlock_free {xs : List U32} (hnd : xs.Nodup) :
    ∀ (t : RawTerm) (D : Nat), (∀ i, ¬ FreeIn i t) → t.maxBound ≤ D + xs.length →
      closeStack (t.substBlock (xs.map .free) D) xs.reverse D = t
  | .bound i, D, _, hmb => by
    simp only [RawTerm.maxBound] at hmb
    simp only [RawTerm.substBlock]
    by_cases hi : i < D
    · simp only [hi, ↓reduceIte]
      exact closeStack_atom _ (fun _ _ => rfl) _ _
    · simp only [hi, ↓reduceIte, List.length_map, show i - D < xs.length by omega, ↓reduceDIte,
        List.getElem_map, RawTerm.shift]
      have hp : i - D < xs.reverse.length := by simp; omega
      have hg : xs.reverse[i - D] = xs[xs.length - 1 - (i - D)] := by
        rw [List.getElem_reverse]
      rw [← hg, closeStack_free_getElem (List.nodup_reverse.mpr hnd) D (i - D) hp]
      congr 1
      omega
  | .free v, _, hf, _ => absurd rfl (hf v)
  | .sort l, D, _, _ => closeStack_atom _ (fun _ _ => rfl) _ _
  | .const nm us, D, _, _ => closeStack_atom _ (fun _ _ => rfl) _ _
  | .natLit k, D, _, _ => closeStack_atom _ (fun _ _ => rfl) _ _
  | .strLit k, D, _, _ => closeStack_atom _ (fun _ _ => rfl) _ _
  | .app f a, D, hf, hmb => by
    simp only [RawTerm.maxBound] at hmb
    simp only [RawTerm.substBlock, closeStack_app]
    rw [closeStack_substBlock_free hnd f D (fun i h => hf i (.inl h)) (by omega),
      closeStack_substBlock_free hnd a D (fun i h => hf i (.inr h)) (by omega)]
  | .lam t b, D, hf, hmb => by
    simp only [RawTerm.maxBound] at hmb
    simp only [RawTerm.substBlock]
    rw [show RawTerm.lam (t.substBlock (xs.map .free) D) (b.substBlock (xs.map .free) (D + 1)) =
      binderRaw true (t.substBlock (xs.map .free) D) (b.substBlock (xs.map .free) (D + 1)) from rfl,
      closeStack_binderRaw, closeStack_substBlock_free hnd t D (fun i h => hf i (.inl h)) (by omega),
      closeStack_substBlock_free hnd b (D + 1) (fun i h => hf i (.inr h)) (by omega)]
    rfl
  | .pi t b, D, hf, hmb => by
    simp only [RawTerm.maxBound] at hmb
    simp only [RawTerm.substBlock]
    rw [show RawTerm.pi (t.substBlock (xs.map .free) D) (b.substBlock (xs.map .free) (D + 1)) =
      binderRaw false (t.substBlock (xs.map .free) D) (b.substBlock (xs.map .free) (D + 1)) from rfl,
      closeStack_binderRaw, closeStack_substBlock_free hnd t D (fun i h => hf i (.inl h)) (by omega),
      closeStack_substBlock_free hnd b (D + 1) (fun i h => hf i (.inr h)) (by omega)]
    rfl
  | .letE t v b, D, hf, hmb => by
    simp only [RawTerm.maxBound] at hmb
    simp only [RawTerm.substBlock, closeStack_letE]
    rw [closeStack_substBlock_free hnd t D (fun i h => hf i (.inl h)) (by omega),
      closeStack_substBlock_free hnd v D (fun i h => hf i (.inr (.inl h))) (by omega),
      closeStack_substBlock_free hnd b (D + 1) (fun i h => hf i (.inr (.inr h))) (by omega)]
  | .proj nm i s, D, hf, hmb => by
    simp only [RawTerm.maxBound] at hmb
    simp only [RawTerm.substBlock, closeStack_proj]
    rw [closeStack_substBlock_free hnd s D (fun i h => hf i h) (by omega)]


/-- Substituting free variables for the block of bound variables at `d` leaves no loose bound
variable at or above `d`. -/
theorem maxBound_substBlock_free (xs : List U32) :
    ∀ (rb : RawTerm) (d : Nat), rb.maxBound ≤ d + xs.length →
      (rb.substBlock (xs.map .free) d).maxBound ≤ d
  | .bound i, d, h => by
    simp only [RawTerm.maxBound] at h
    by_cases hi : i < d
    · simp [RawTerm.substBlock, hi, RawTerm.maxBound]
    · have hr : i - d < (xs.map RawTerm.free).length := by simp; omega
      simp only [RawTerm.substBlock, hi, ↓reduceIte, hr, ↓reduceDIte, List.getElem_map, RawTerm.shift,
        RawTerm.maxBound]
      omega
  | .free _, _, _ => by simp [RawTerm.substBlock, RawTerm.maxBound]
  | .sort _, _, _ => by simp [RawTerm.substBlock, RawTerm.maxBound]
  | .const _ _, _, _ => by simp [RawTerm.substBlock, RawTerm.maxBound]
  | .natLit _, _, _ => by simp [RawTerm.substBlock, RawTerm.maxBound]
  | .strLit _, _, _ => by simp [RawTerm.substBlock, RawTerm.maxBound]
  | .app f a, d, h => by
    simp only [RawTerm.maxBound] at h
    have h1 := maxBound_substBlock_free xs f d (by omega)
    have h2 := maxBound_substBlock_free xs a d (by omega)
    simp only [RawTerm.substBlock, RawTerm.maxBound]; omega
  | .lam t b, d, h => by
    simp only [RawTerm.maxBound] at h
    have h1 := maxBound_substBlock_free xs t d (by omega)
    have h2 := maxBound_substBlock_free xs b (d + 1) (by omega)
    simp only [RawTerm.substBlock, RawTerm.maxBound]; omega
  | .pi t b, d, h => by
    simp only [RawTerm.maxBound] at h
    have h1 := maxBound_substBlock_free xs t d (by omega)
    have h2 := maxBound_substBlock_free xs b (d + 1) (by omega)
    simp only [RawTerm.substBlock, RawTerm.maxBound]; omega
  | .letE t v b, d, h => by
    simp only [RawTerm.maxBound] at h
    have h1 := maxBound_substBlock_free xs t d (by omega)
    have h2 := maxBound_substBlock_free xs v d (by omega)
    have h3 := maxBound_substBlock_free xs b (d + 1) (by omega)
    simp only [RawTerm.substBlock, RawTerm.maxBound]; omega
  | .proj _ _ s, d, h => by
    simp only [RawTerm.maxBound] at h
    have h1 := maxBound_substBlock_free xs s d h
    simpa only [RawTerm.substBlock, RawTerm.maxBound] using h1

end

/-- `FieldCert` level bound (`ul = Lvl.zero ∨ ∀ ρ, u ρ ≤ ul ρ`) translates directly to
`Metalean.Level` (`ul' = .zero ∨ u' ≤ ul'`). -/
theorem levelOK_of_fieldCert {ps : List U32} (hnd : ps.Nodup)
    {u ul : Lvl} {u' ul' : Level ps.length}
    (hu : LvlDenotes ps u u') (hul : LvlDenotes ps ul ul')
    (hbound : ul = Lvl.zero ∨ ∀ ρ, u ρ ≤ ul ρ) :
    ul' = .zero ∨ u' ≤ ul' := by
  have mkAssign : (ν : Param ps.length → Nat) →
      ∃ φ : U32 → Nat, ∀ i : Param ps.length, φ (ps[i.val]'i.isLt) = ν i := by
    intro ν
    classical
    refine ⟨fun nm => if h : ∃ i : Param ps.length, ps[i.val]'i.isLt = nm then ν h.choose else 0,
      fun i => ?_⟩
    have hex : ∃ j : Param ps.length, ps[j.val]'j.isLt = ps[i.val]'i.isLt := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hEq := hex.choose_spec
    have hij : hex.choose = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)
    rw [hij]
  rcases hbound with rfl | hle
  · left
    apply Level.ext
    intro ν
    obtain ⟨φ, hφ⟩ := mkAssign ν
    have h := hul ν φ hφ
    simpa [Lvl.zero] using h.symm
  · right
    intro ν
    obtain ⟨φ, hφ⟩ := mkAssign ν
    rw [← hu ν φ hφ, ← hul ν φ hφ]
    exact hle φ

/-! ### 3b. Parameter-Telescope Unification & Inductive Block Admission Glue -/

/-- Transport `ExprDenotes` along `CtxEquiv E Ξ₁.toCtx Ξ₂.toCtx` when `t.subst Ξ₂.letSubst` is
well-typed in `Ξ₂.toCtx` (discharging `.proj` and binder extensions via typing inversion). -/
theorem exprDenotes_ctxEquiv_toLeft {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node}
    {levels : Nat → Option level_ast.Univ} {ps : List U32} {hnodup : ps.Nodup} :
    ∀ {n m : Nat} {Ξ₁ Ξ₂ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
      {e : U32} {t : Expr ζ ps.length n},
      ExprDenotes E .all B nodes levels ps hnodup Ξ₂ φ e t →
      Ξ₁.letSubst = Ξ₂.letSubst →
      CtxEquiv E Ξ₁.toCtx Ξ₂.toCtx →
      (E[Ξ₂.toCtx] ⊢ ok) →
      (∃ T, E[Ξ₂.toCtx] ⊢ t.subst Ξ₂.letSubst : T) →
      ExprDenotes E .all B nodes levels ps hnodup Ξ₁ φ e t := by
  intro n m Ξ₁ Ξ₂ φ e t hden
  induction hden with
  | bound hlt hc => intro _ _ _ _; exact .bound hlt hc
  | free hc hφ => intro _ _ _ _; exact .free hc hφ
  | sort hc hu => intro _ _ _ _; exact .sort hc hu
  | const hc hres hco hls hden => intro _ _ _ _; exact .const hc hres hco hls hden
  | natLit hc hl => intro _ _ _ _; exact .natLit hc hl
  | strLit hc hl => intro _ _ _ _; exact .strLit hc hl
  | app hc _ _ ih1 ih2 =>
    intro hsub hEq hok ⟨T, hty⟩
    obtain ⟨_, _, hf, ha, _⟩ := Defeq.app_inv hty
    exact .app hc (ih1 hsub hEq hok ⟨_, hf⟩) (ih2 hsub hEq hok ⟨_, ha⟩)
  | @lam n0 m0 Ξ2 φ0 e0 td tb t' b' hc _ _ ih1 ih2 =>
    intro hsub hEq hok ⟨T, hty⟩
    obtain ⟨B', hb, hpi⟩ := Defeq.lam_inv hty hok
    have ⟨u0, hTpi⟩ : ∃ u, E[Ξ2.toCtx] ⊢ (t'.subst Ξ2.letSubst).forallE B' : .sort u := by
      cases hpi with
      | single h => obtain ⟨u, hd⟩ := h; exact ⟨u, .trans (.symm hd) hd⟩
      | tail _ h => obtain ⟨u, hd⟩ := h; exact ⟨u, .trans (.symm hd) hd⟩
    obtain ⟨⟨u, ht'⟩, _⟩ := Defeq.forallE_inv hTpi
    have hEq' : CtxEquiv E (Ξ₁.snocVar t').toCtx (Ξ2.snocVar t').toCtx := by
      simp only [LocalContext.toCtx, hsub]
      exact .snoc hEq (TypeEq.ofDefEq (ctxEquiv_toLeft hEq ht'))
    have hok' : E[(Ξ2.snocVar t').toCtx] ⊢ ok := hok.snoc ⟨u, ht'⟩
    exact .lam hc (ih1 hsub hEq hok ⟨_, ht'⟩)
      (ih2 (by simp [LocalContext.letSubst, hsub]) hEq' hok' ⟨B', hb⟩)
  | @pi n0 m0 Ξ2 φ0 e0 td tb t' b' hc _ _ ih1 ih2 =>
    intro hsub hEq hok ⟨T, hty⟩
    obtain ⟨⟨u, ht'⟩, ⟨v, hb'⟩⟩ := Defeq.forallE_inv hty
    have hEq' : CtxEquiv E (Ξ₁.snocVar t').toCtx (Ξ2.snocVar t').toCtx := by
      simp only [LocalContext.toCtx, hsub]
      exact .snoc hEq (TypeEq.ofDefEq (ctxEquiv_toLeft hEq ht'))
    have hok' : E[(Ξ2.snocVar t').toCtx] ⊢ ok := hok.snoc ⟨u, ht'⟩
    exact .pi hc (ih1 hsub hEq hok ⟨_, ht'⟩)
      (ih2 (by simp [LocalContext.letSubst, hsub]) hEq' hok' ⟨.sort v, hb'⟩)
  | @letE n0 m0 Ξ2 φ0 e0 td tv tb t' v' b' hc _ _ _ ih1 ih2 ih3 =>
    intro hsub hEq hok ⟨T, hty⟩
    obtain ⟨r, ⟨u, ht'⟩, hv', hb', _⟩ := Defeq.letE_inv hty hok
    have hbSub : (b'.subst Ξ2.letSubst.lift).inst (v'.subst Ξ2.letSubst) =
        b'.subst (Ξ2.snocLet t' v').letSubst := by
      simp [LocalContext.letSubst, Expr.inst, Expr.subst_subst]
    rw [hbSub] at hb'
    exact .letE hc (ih1 hsub hEq hok ⟨_, ht'⟩) (ih2 hsub hEq hok ⟨_, hv'⟩)
      (ih3 (by simp [LocalContext.letSubst, hsub]) hEq hok ⟨r, hb'⟩)
  | proj hc hres hco hdec huniq hlt hfld _ hty hst hgp ih =>
    intro hsub hEq hok _
    refine .proj hc hres hco hdec huniq hlt hfld (ih hsub hEq hok ⟨_, hty⟩) ?_ hst hgp
    rw [hsub]
    exact ctxEquiv_toLeft hEq hty

/-- Transport `TeleWF` across context equivalence `CtxEquiv E Γ₁ Γ₂`. -/
theorem teleWF_ctxEquiv_transport {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {P : Level ℓ → Prop} {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 a} {Δ : Metalean.Ctx ζ ℓ a b}
    (hEq : CtxEquiv E Γ₁ Γ₂) (hΔ : TeleWF E P Γ₁ Δ) : TeleWF E P Γ₂ Δ := by
  have hAppEq : ∀ {c : Nat} (Δ' : Metalean.Ctx ζ ℓ a c),
      TeleWF E P Γ₁ Δ' → CtxEquiv E (Γ₁ ++ Δ') (Γ₂ ++ Δ') := by
    intro c Δ' hwf
    induction Δ' with
    | nil => exact hEq
    | snoc Δ₀ B ih =>
      cases hwf with
      | snoc hpre hB =>
        obtain ⟨u, _, hBu⟩ := hB
        exact .snoc (ih hpre) (TypeEq.ofDefEq hBu)
  induction Δ with
  | nil => exact .nil
  | snoc Δ' B ih =>
    cases hΔ with
    | snoc hpre hB =>
      obtain ⟨u, hPu, hBu⟩ := hB
      exact .snoc (ih hpre) ⟨u, hPu, ctxEquiv_toRight (hAppEq Δ' hpre) hBu⟩

/-- Convert a `BinderFact` reused-parameter witness `ParamCert W T Δ en a x` in an open frame
into a `Metalean` `TypeEq` between the binder domain `a'` and the reused parameter's type `T_x`.
The certificate is strengthened to the `S`-masked table of the frame's locals before it is read. -/
theorem paramCert_to_typeEq {W : World} {g : GenContextC} {T : LocalTable} {Δ : Ctx}
    {en : nbe.Engine} {a x : U32}
    (S : U32 → Bool) (hSubW : WorldSubClosed (maskWorld W S) W S) (hKn : KnownClean W S)
    (hStr : CTermHasStr W.node a ∨ (∃ idx pt o, termCell en.t.scope x.val = some (.Free idx) ∧
      en.locals.val[idx.val]? = some (pt, o) ∧ CTermHasStr W.node pt) → StringKnownClean W S)
    (hkm : GenKnownMatch W g)
    (hpc : ParamCert W T Δ en a x)
    (L : LogicalWorld)
    (hL : WorldAgreesC (maskWorld W S) g (fun c => S c = false) L)
    (hRes : ∀ c occ, L.B.resolve c = some occ → S c = false)
    (hnd : ∀ u : U32, W.node u = L.nodes u.val)
    (d : Nat) {n k : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k))
    (sub : Subst L.ζ L.ps.length k n)
    (hΓ : L.E[Γ] ⊢ ok)
    (hSubTy : Metalean.Checker.Value.EnvTyped L.E Γ sub)
    (hβ : RigidDomBelow ρ.rigid d)
    (hLoc : LocalsPartialOK W L Γ ρ (T Δ.context))
    (hCleanT : ∀ lid l, T Δ.context lid = some l → (ρ.loc l.index).isSome →
      CleanVal W S (fun idx => (ρ.loc idx).isSome) l.ty ∧
      (∀ eVal, l.value = some eVal → CleanTerm W S (fun idx => (ρ.loc idx).isSome) eVal))
    (hFree : FreeMapSound ρ.loc φ sub)
    (havA : ∀ i, i < k → Avoids W a i)
    (a' : Expr L.ζ L.ps.length k) (lva : Level L.ps.length)
    (hdenA : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ a a')
    (hptA : ExprProjTeleOK L.E L.B L.nodes a a')
    (htyA : L.E[Γ] ⊢ a'.subst sub : .sort lva)
    (T_x : Expr L.ζ L.ps.length n)
    (hLocTy : ∀ (idx pt : U32) (o : Option U32),
      termCell en.t.scope x.val = some (.Free idx) →
      en.locals.val[idx.val]? = some (pt, o) →
      ∃ (lt' : Expr L.ζ L.ps.length k) (lvx : Level L.ps.length),
        (∀ i, i < k → Avoids W pt i) ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ pt lt' ∧
        ExprProjTeleOK L.E L.B L.nodes pt lt' ∧
        (L.E[Γ] ⊢ lt'.subst sub : .sort lvx) ∧
        (L.E[Γ] ⊢ lt'.subst sub ≡ T_x typ)) :
    L.E[Γ] ⊢ a'.subst sub ≡ T_x typ := by
  obtain ⟨idx, pt, o, va, vb, hcell, hget, hEvA, hEvB, hConv⟩ := hpc
  obtain ⟨lt', lvx, havLt, hdenLt, hptLt, htyLt, hLtTx⟩ := hLocTy idx pt o hcell hget
  let F : Nat → Prop := fun idx => (ρ.loc idx).isSome
  let T_F := filterMaskLocalTable W S F T
  obtain ⟨hTSub, hLocOK⟩ := localsOK_filterMask_of_partialOK hLoc hCleanT
  have hφF : ∀ fv v, φ fv = some v → F fv.val := fun fv v hfv => by
    have h1 := hFree fv v hfv
    simp [F, h1]
  have hCleanA : CleanTerm W S F a := cleanTerm_of_exprDenotes hnd hdenA hφF hRes (fun h => hStr (.inl h))
  have hCleanP : CleanTerm W S F pt := cleanTerm_of_exprDenotes hnd hdenLt hφF hRes
    (fun h => hStr (.inr ⟨idx, pt, o, hcell, hget, h⟩))
  obtain ⟨ca, hEvA'⟩ := replays_strengthen_stage1 hSubW hKn hTSub hEvA ⟨cleanEnvFor_empty _ _ _ _, hCleanA⟩
  obtain ⟨cb, hEvB'⟩ := replays_strengthen_stage1 hSubW hKn hTSub hEvB ⟨cleanEnvFor_empty _ _ _ _, hCleanP⟩
  have hConv' := convReplays_strengthen_stage1 hSubW hKn hTSub hConv ca cb
  have hLalt : WorldAgreesC (maskWorld W S) g
      (OpenPairNames (maskWorld W S) { Δ with locals := T_F Δ.context } a pt) L :=
    hL.of_sub fun c hc => by
      rcases hc with hctx | h1 | h2
      · exact cCtxNames_filterMask_clean hCleanT hctx
      · exact hCleanA.1 c h1
      · exact hCleanP.1 c h2
  have hav₀ : ∀ {e : U32} {i : Nat}, Avoids W e i → Avoids (maskWorld W S) e i :=
    fun h => (avoids_world_eq (W₁ := W) (W₂ := maskWorld W S) rfl).mp h
  have ⟨hEqA, _⟩ := checker_defeq_sound (GenKnownMatch.maskWorld S hkm) hEvA' hEvB' hConv' L hLalt d Γ ρ Ξ φ sub
    a' lt' (.sort lva) (.sort lvx) hΓ hSubTy hβ
    (LocalsPartialOK.node_congr (W₁ := W) (W₂ := maskWorld W S) rfl hLocOK.2)
    hFree (fun i hi => hav₀ (havA i hi)) (fun i hi => hav₀ (havLt i hi)) hdenA hptA hdenLt hptLt htyA htyLt
  exact (TypeEq.ofDefEq hEqA).trans hLtTx

private theorem splitTele0_cast_eq {ζ : Sigs} {ℓ k q m₁ m₂ : Nat}
    (hm : m₁ = m₂) (h : m₂ = k + q) (T : Metalean.Ctx ζ ℓ 0 m₁) :
    (splitTele0Aux (p := k) (q := q) h (T.castEnd hm)).1 =
      (splitTele0Aux (p := k) (q := q) (hm.trans h) T).1 := by
  subst hm; rfl

theorem splitTele0_snoc_lt {ζ : Sigs} {ℓ np k : Nat} (hk : k < np)
    (Δ' : Metalean.Ctx ζ ℓ 0 np) (A : Expr ζ ℓ np) :
    (splitTele0 (p := k) (q := np + 1 - k) ((Tele.snoc Δ' A).castEnd (by omega))).1 =
      (splitTele0 (p := k) (q := np - k) (Δ'.castEnd (by omega))).1 := by
  unfold splitTele0
  rw [splitTele0_cast_eq, splitTele0_cast_eq]
  have hq : np + 1 - k = (np - k) + 1 := by omega
  have hAux : ∀ {q₁ q₂ : Nat} (hq : q₁ = q₂ + 1) (h1 : np + 1 = k + q₁) (h2 : np = k + q₂),
      (splitTele0Aux (p := k) (q := q₁) h1 (Tele.snoc Δ' A)).1 =
        (splitTele0Aux (p := k) (q := q₂) h2 Δ').1 := by
    intro q₁ q₂ hq h1 h2; subst hq; rfl
  exact hAux hq (by omega) (by omega)

theorem splitTele0_snoc_last {ζ : Sigs} {ℓ np : Nat}
    (Δ' : Metalean.Ctx ζ ℓ 0 np) (A : Expr ζ ℓ np) :
    (splitTele0 (p := np) (q := np + 1 - np) ((Tele.snoc Δ' A).castEnd (by omega))).1 = Δ' := by
  unfold splitTele0
  rw [splitTele0_cast_eq]
  have hAux : ∀ {q : Nat} (hq : q = 1) (h1 : np + 1 = np + q),
      (splitTele0Aux (p := np) (q := q) h1 (Tele.snoc Δ' A)).1 = Δ' := by
    intro q hq h1; subst hq; rfl
  exact hAux (by omega) (by omega)

/-- Build `CtxEquiv E Δ₁ Δ₀` from pointwise `TypeEq` along two well-formed `np`-binder parameter
telescopes, passing the already-established shorter-prefix equivalence `CtxEquiv E p₁ p₀` into
each step (used to unify every mutual family `s > 0`'s parameter telescope with family `0`'s
shared `I.params`, transporting each family's index telescope onto `I.params`). -/
theorem ctxEquiv_of_pointwise_typeEq {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    ∀ {np : Nat} (Δ₁ Δ₀ : Metalean.Ctx ζ ℓ 0 np),
      (∀ (k : Nat) (hk : k < np),
        ∀ (p₁ p₀ : Metalean.Ctx ζ ℓ 0 k) (A₁ A₀ : Expr ζ ℓ k),
          (splitTele0 (p := k) (q := np - k) (Δ₁.castEnd (by omega))).1 = p₁ →
          (splitTele0 (p := k) (q := np - k) (Δ₀.castEnd (by omega))).1 = p₀ →
          Metalean.Ctx.entry Δ₁ (Nat.zero_le k) hk = A₁ →
          Metalean.Ctx.entry Δ₀ (Nat.zero_le k) hk = A₀ →
          CtxEquiv E p₁ p₀ →
          E[p₀] ⊢ A₁ ≡ A₀ typ) →
      CtxEquiv E Δ₁ Δ₀
  | 0, .nil, .nil, _ => .nil
  | np + 1, .snoc Δ₁' A₁, .snoc Δ₀' A₀, hpw => by
    have hpre : CtxEquiv E Δ₁' Δ₀' :=
      ctxEquiv_of_pointwise_typeEq Δ₁' Δ₀' fun k hk p₁ p₀ B₁ B₀ hp₁ hp₀ hB₁ hB₀ hpre_k => by
        have hk' : k < np + 1 := Nat.lt_succ_of_lt hk
        have hstep := hpw k hk'
          (splitTele0 (p := k) (q := np + 1 - k) ((Tele.snoc Δ₁' A₁).castEnd (by omega))).1
          (splitTele0 (p := k) (q := np + 1 - k) ((Tele.snoc Δ₀' A₀).castEnd (by omega))).1
          (Metalean.Ctx.entry (Tele.snoc Δ₁' A₁) (Nat.zero_le k) hk')
          (Metalean.Ctx.entry (Tele.snoc Δ₀' A₀) (Nat.zero_le k) hk')
          rfl rfl rfl rfl
        have hEntrySnoc : ∀ (Δ' : Metalean.Ctx ζ ℓ 0 np) (A : Expr ζ ℓ np),
            Metalean.Ctx.entry (Tele.snoc Δ' A) (Nat.zero_le k) hk' =
              Metalean.Ctx.entry Δ' (Nat.zero_le k) hk := by
          intro Δ' A
          change (if h : k = np then _ else Metalean.Ctx.entry Δ' (Nat.zero_le k) hk) = _
          simp [Nat.ne_of_lt hk]
        rw [splitTele0_snoc_lt hk Δ₁' A₁, splitTele0_snoc_lt hk Δ₀' A₀, hp₁, hp₀,
          hEntrySnoc Δ₁' A₁, hEntrySnoc Δ₀' A₀, hB₁, hB₀] at hstep
        exact hstep hpre_k
    have hLast : E[Δ₀'] ⊢ A₁ ≡ A₀ typ := by
      have hstep := hpw np (Nat.lt_succ_self np)
        (splitTele0 (p := np) (q := np + 1 - np) ((Tele.snoc Δ₁' A₁).castEnd (by omega))).1
        (splitTele0 (p := np) (q := np + 1 - np) ((Tele.snoc Δ₀' A₀).castEnd (by omega))).1
        (Metalean.Ctx.entry (Tele.snoc Δ₁' A₁) (Nat.zero_le np) (Nat.lt_succ_self np))
        (Metalean.Ctx.entry (Tele.snoc Δ₀' A₀) (Nat.zero_le np) (Nat.lt_succ_self np))
        rfl rfl rfl rfl
      have hEntryLast : ∀ (Δ' : Metalean.Ctx ζ ℓ 0 np) (A : Expr ζ ℓ np),
          Metalean.Ctx.entry (Tele.snoc Δ' A) (Nat.zero_le np) (Nat.lt_succ_self np) = A := by
        intro Δ' A; unfold Metalean.Ctx.entry; simp
      rw [splitTele0_snoc_last Δ₁' A₁, splitTele0_snoc_last Δ₀' A₀,
        hEntryLast Δ₁' A₁, hEntryLast Δ₀' A₀] at hstep
      exact hstep hpre
    exact .snoc hpre (typeEq_ctxEquiv_toLeft hpre hLast)

/-- Left-context variant of `ctxEquiv_of_pointwise_typeEq`: builds `CtxEquiv E Δ₁ Δ₀` directly from
pointwise `TypeEq` judgments in the prefixes of `Δ₁`, passing `CtxEquiv E p₁ p₀` into each step
(matching `paramCert_to_typeEq` on a mutual family `s > 0`'s parameter telescope). -/
theorem ctxEquiv_of_pointwise_typeEq_left {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    ∀ {np : Nat} (Δ₁ Δ₀ : Metalean.Ctx ζ ℓ 0 np),
      (∀ (k : Nat) (hk : k < np),
        ∀ (p₁ p₀ : Metalean.Ctx ζ ℓ 0 k) (A₁ A₀ : Expr ζ ℓ k),
          (splitTele0 (p := k) (q := np - k) (Δ₁.castEnd (by omega))).1 = p₁ →
          (splitTele0 (p := k) (q := np - k) (Δ₀.castEnd (by omega))).1 = p₀ →
          Metalean.Ctx.entry Δ₁ (Nat.zero_le k) hk = A₁ →
          Metalean.Ctx.entry Δ₀ (Nat.zero_le k) hk = A₀ →
          CtxEquiv E p₁ p₀ →
          E[p₁] ⊢ A₁ ≡ A₀ typ) →
      CtxEquiv E Δ₁ Δ₀
  | 0, .nil, .nil, _ => .nil
  | np + 1, .snoc Δ₁' A₁, .snoc Δ₀' A₀, hpw => by
    have hpre : CtxEquiv E Δ₁' Δ₀' :=
      ctxEquiv_of_pointwise_typeEq_left Δ₁' Δ₀' fun k hk p₁ p₀ B₁ B₀ hp₁ hp₀ hB₁ hB₀ hpre_k => by
        have hk' : k < np + 1 := Nat.lt_succ_of_lt hk
        have hstep := hpw k hk'
          (splitTele0 (p := k) (q := np + 1 - k) ((Tele.snoc Δ₁' A₁).castEnd (by omega))).1
          (splitTele0 (p := k) (q := np + 1 - k) ((Tele.snoc Δ₀' A₀).castEnd (by omega))).1
          (Metalean.Ctx.entry (Tele.snoc Δ₁' A₁) (Nat.zero_le k) hk')
          (Metalean.Ctx.entry (Tele.snoc Δ₀' A₀) (Nat.zero_le k) hk')
          rfl rfl rfl rfl
        have hEntrySnoc : ∀ (Δ' : Metalean.Ctx ζ ℓ 0 np) (A : Expr ζ ℓ np),
            Metalean.Ctx.entry (Tele.snoc Δ' A) (Nat.zero_le k) hk' =
              Metalean.Ctx.entry Δ' (Nat.zero_le k) hk := by
          intro Δ' A
          change (if h : k = np then _ else Metalean.Ctx.entry Δ' (Nat.zero_le k) hk) = _
          simp [Nat.ne_of_lt hk]
        rw [splitTele0_snoc_lt hk Δ₁' A₁, splitTele0_snoc_lt hk Δ₀' A₀, hp₁, hp₀,
          hEntrySnoc Δ₁' A₁, hEntrySnoc Δ₀' A₀, hB₁, hB₀] at hstep
        exact hstep hpre_k
    have hLast : E[Δ₁'] ⊢ A₁ ≡ A₀ typ := by
      have hstep := hpw np (Nat.lt_succ_self np)
        (splitTele0 (p := np) (q := np + 1 - np) ((Tele.snoc Δ₁' A₁).castEnd (by omega))).1
        (splitTele0 (p := np) (q := np + 1 - np) ((Tele.snoc Δ₀' A₀).castEnd (by omega))).1
        (Metalean.Ctx.entry (Tele.snoc Δ₁' A₁) (Nat.zero_le np) (Nat.lt_succ_self np))
        (Metalean.Ctx.entry (Tele.snoc Δ₀' A₀) (Nat.zero_le np) (Nat.lt_succ_self np))
        rfl rfl rfl rfl
      have hEntryLast : ∀ (Δ' : Metalean.Ctx ζ ℓ 0 np) (A : Expr ζ ℓ np),
          Metalean.Ctx.entry (Tele.snoc Δ' A) (Nat.zero_le np) (Nat.lt_succ_self np) = A := by
        intro Δ' A; unfold Metalean.Ctx.entry; simp
      rw [splitTele0_snoc_last Δ₁' A₁, splitTele0_snoc_last Δ₀' A₀,
        hEntryLast Δ₁' A₁, hEntryLast Δ₀' A₀] at hstep
      exact hstep hpre
    exact .snoc hpre hLast

theorem teleWF_entry_typed {ζ : Sigs} {E : Env ζ} {ℓ : Nat} {P : Level ℓ → Prop} :
    ∀ {np : Nat} {Δ : Metalean.Ctx ζ ℓ 0 np},
      TeleWF E P .nil Δ → ∀ (k : Nat) (hk : k < np),
      let p : Metalean.Ctx ζ ℓ 0 k := (splitTele0 (p := k) (q := np - k) (Δ.castEnd (by omega))).1
      (E[p] ⊢ ok) ∧ ∃ u : Level ℓ, P u ∧ (E[p] ⊢ Metalean.Ctx.entry Δ (Nat.zero_le k) hk : .sort u)
  | 0, .nil, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | np + 1, .snoc Δ' B, hWF, k, hk => by
    cases hWF with
    | snoc hpre hB =>
      by_cases hkn : k = np
      · subst hkn
        have hsp : (splitTele0 (p := k) (q := k + 1 - k) ((Tele.snoc Δ' B).castEnd (by omega))).1 = Δ' :=
          splitTele0_snoc_last Δ' B
        have hEnt : Metalean.Ctx.entry (Tele.snoc Δ' B) (Nat.zero_le k) hk = B := by
          unfold Metalean.Ctx.entry; simp
        rw [hsp, hEnt]
        have hΔ'ok : E[Δ'] ⊢ ok := by
          have h0 := teleWF_ctxWF (Γ := (.nil : Metalean.Ctx ζ ℓ 0 0)) .nil hpre
          simpa using h0
        obtain ⟨u, hPu, hBu⟩ := hB
        exact ⟨hΔ'ok, u, hPu, by simpa using hBu⟩
      · have hk' : k < np := by omega
        have hsp : (splitTele0 (p := k) (q := np + 1 - k) ((Tele.snoc Δ' B).castEnd (by omega))).1 =
            (splitTele0 (p := k) (q := np - k) (Δ'.castEnd (by omega))).1 :=
          splitTele0_snoc_lt hk' Δ' B
        have hEnt : Metalean.Ctx.entry (Tele.snoc Δ' B) (Nat.zero_le k) hk =
            Metalean.Ctx.entry Δ' (Nat.zero_le k) hk' := by
          change (if h : k = np then _ else Metalean.Ctx.entry Δ' (Nat.zero_le k) hk') = _
          simp [hkn]
        rw [hsp, hEnt]
        exact teleWF_entry_typed hpre k hk'

/-! ### 3a'. `RawTerm.maxBound`, Spine Decomposition, and `ExposeStep` Defeq -/

theorem rawTerm_substBlock_maxBound {args : List RawTerm} (hargs : ∀ a ∈ args, a.maxBound = 0) :
    ∀ (r : RawTerm) (depth : Nat), r.maxBound ≤ depth + args.length →
      (r.substBlock args depth).maxBound ≤ depth
  | .bound i, depth, h => by
    simp only [RawTerm.maxBound] at h
    simp only [RawTerm.substBlock]
    split
    · simp only [RawTerm.maxBound]; omega
    · split
      · rename_i hge hlt
        have ha0 : (args[args.length - 1 - (i - depth)]'(by omega)).maxBound = 0 :=
          hargs _ (List.getElem_mem (by omega))
        rw [RawTerm.shift_of_maxBound_le (Nat.le_of_eq ha0)]
        omega
      · rename_i hge hnotlt
        exfalso; omega
  | .free _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => by
    simp [RawTerm.substBlock, RawTerm.maxBound]
  | .app f a, depth, h => by
    simp only [RawTerm.maxBound, Nat.max_le] at h
    simp only [RawTerm.substBlock, RawTerm.maxBound, Nat.max_le]
    exact ⟨rawTerm_substBlock_maxBound hargs f depth h.1,
      rawTerm_substBlock_maxBound hargs a depth h.2⟩
  | .lam t b, depth, h | .pi t b, depth, h => by
    simp only [RawTerm.maxBound, Nat.max_le] at h
    simp only [RawTerm.substBlock, RawTerm.maxBound, Nat.max_le]
    exact ⟨rawTerm_substBlock_maxBound hargs t depth h.1,
      Nat.sub_le_of_le_add (rawTerm_substBlock_maxBound hargs b (depth + 1) (by omega))⟩
  | .letE t v b, depth, h => by
    simp only [RawTerm.maxBound, Nat.max_le] at h
    simp only [RawTerm.substBlock, RawTerm.maxBound, Nat.max_le]
    exact ⟨rawTerm_substBlock_maxBound hargs t depth h.1,
      rawTerm_substBlock_maxBound hargs v depth h.2.1,
      Nat.sub_le_of_le_add (rawTerm_substBlock_maxBound hargs b (depth + 1) (by omega))⟩
  | .proj _ _ s, depth, h => by
    simp only [RawTerm.maxBound] at h
    simpa [RawTerm.substBlock, RawTerm.maxBound] using rawTerm_substBlock_maxBound hargs s depth h

theorem rawTerm_substOne_zero_maxBound {r v : RawTerm} (hv : v.maxBound = 0) (hr : r.maxBound ≤ 1) :
    (r.substOne v 0).maxBound = 0 :=
  Nat.eq_zero_of_le_zero (rawTerm_substBlock_maxBound (args := [v]) (by simpa using hv) r 0 (by simpa using hr))

theorem rawTerm_substBlock_free_maxBound {fvs : List U32} {r : RawTerm} (hr : r.maxBound ≤ fvs.length) :
    (r.substBlock (fvs.map .free) 0).maxBound = 0 :=
  Nat.eq_zero_of_le_zero (rawTerm_substBlock_maxBound
    (fun a ha => by rcases List.mem_map.mp ha with ⟨_, _, rfl⟩; rfl) r 0 (by simpa using hr))

theorem rawTerm_spine_maxBound :
    ∀ (r : RawTerm), r.maxBound = 0 →
      (RawTerm.spine r).1.maxBound = 0 ∧ ∀ a ∈ (RawTerm.spine r).2, a.maxBound = 0
  | .app f a, h => by
    simp only [RawTerm.maxBound, Nat.max_eq_zero_iff] at h
    obtain ⟨hf1, hf2⟩ := rawTerm_spine_maxBound f h.1
    refine ⟨hf1, fun x hx => ?_⟩
    simp only [RawTerm.spine, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hf2 x hx
    · exact h.2
  | .bound _, h | .free _, h | .sort _, h | .const _ _, h | .lam _ _, h | .pi _ _, h
  | .letE _ _ _, h | .proj _ _ _, h | .natLit _, h | .strLit _, h =>
    ⟨h, fun _ hx => by cases hx⟩

theorem rawTerm_foldl_app_maxBound :
    ∀ (args : List RawTerm) (h : RawTerm), h.maxBound = 0 → (∀ a ∈ args, a.maxBound = 0) →
      (args.foldl .app h).maxBound = 0
  | [], _, hh, _ => hh
  | a :: rest, h, hh, hargs =>
    rawTerm_foldl_app_maxBound rest (.app h a)
      (by simp [RawTerm.maxBound, hh, hargs a List.mem_cons_self])
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))

theorem rawLvlMap_maxBound {R : U32 → U32 → Prop} {a b : RawTerm} (h : RawLvlMap R a b) :
    b.maxBound = a.maxBound := by
  induction h with
  | bound | free | sort _ | const _ | natLit | strLit => rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 => simp [RawTerm.maxBound, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => simp [RawTerm.maxBound, ih1, ih2, ih3]
  | proj _ ih => exact ih

theorem rawLvlMap_symm {R : U32 → U32 → Prop} {a b : RawTerm} (h : RawLvlMap R a b) :
    RawLvlMap (fun y x => R x y) b a := by
  induction h with
  | bound => exact .bound
  | free => exact .free
  | sort h => exact .sort h
  | const h => exact .const (List.Forall₂.flip h)
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .letE ih1 ih2 ih3
  | proj _ ih => exact .proj ih
  | natLit => exact .natLit
  | strLit => exact .strLit

theorem exprDenotes_levelsOK {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {e' : Expr ζ ps.length n}
    (hd : ExprDenotes E K B nodes levels ps hnodup Ξ φ e e') :
    ∀ {r : RawTerm}, RawTermDenotes nodes e r →
      r.LevelsOK (fun l => ∃ u, UnivDenotes levels ps hnodup l u) := by
  induction hd with
  | bound _ hc =>
    intro r hr; cases hr with
    | bound hc' => rw [hc] at hc'; cases hc'; trivial
    | _ => simp_all
  | free hc _ =>
    intro r hr; cases hr with
    | free hc' => rw [hc] at hc'; cases hc'; trivial
    | _ => simp_all
  | sort hc hu =>
    intro r hr; cases hr with
    | sort hc' => rw [hc] at hc'; cases hc'; exact ⟨_, hu⟩
    | _ => simp_all
  | const hc _ _ hls _ =>
    intro r hr; cases hr with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      intro l hl
      obtain ⟨u, _, hu⟩ := forall₂_left_exists hls l hl
      exact ⟨u, hu⟩
    | _ => simp_all
  | natLit hc _ =>
    intro r hr; cases hr with
    | natLit hc' => rw [hc] at hc'; cases hc'; trivial
    | _ => simp_all
  | strLit hc _ =>
    intro r hr; cases hr with
    | strLit hc' => rw [hc] at hc'; cases hc'; trivial
    | _ => simp_all
  | app hc _ _ ihf iha =>
    intro r hr; cases hr with
    | app hc' hrf hra => rw [hc] at hc'; cases hc'; exact ⟨ihf hrf, iha hra⟩
    | _ => simp_all
  | lam hc _ _ iht ihb =>
    intro r hr; cases hr with
    | lam hc' hrt hrb => rw [hc] at hc'; cases hc'; exact ⟨iht hrt, ihb hrb⟩
    | _ => simp_all
  | pi hc _ _ iht ihb =>
    intro r hr; cases hr with
    | pi hc' hrt hrb => rw [hc] at hc'; cases hc'; exact ⟨iht hrt, ihb hrb⟩
    | _ => simp_all
  | letE hc _ _ _ iht ihv ihb =>
    intro r hr; cases hr with
    | letE hc' hrt hrv hrb => rw [hc] at hc'; cases hc'; exact ⟨iht hrt, ihv hrv, ihb hrb⟩
    | _ => simp_all
  | proj hc _ _ _ _ _ _ _ _ _ _ ihs =>
    intro r hr; cases hr with
    | @proj _ _ _ _ rs hc' hrs => rw [hc] at hc'; cases hc'; exact ihs (r := rs) hrs
    | _ => simp_all

private theorem forall₂_snoc_split {α β : Type _} {R : α → β → Prop} {l1 : List α} {l2 : List β}
    {a : α} {b : β} (h : List.Forall₂ R l1 l2) (hab : R a b) :
    List.Forall₂ R (l1 ++ [a]) (l2 ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h0 _ ih => exact .cons h0 ih

private theorem forall₂_rawTerm_denotes {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {hs : List U32} {rs : List RawTerm} {es : List (Expr ζ ps.length n)}
    (hfr : List.Forall₂ (RawTermDenotes nodes) hs rs)
    (hfd : List.Forall₂ (ExprDenotes E K B nodes levels ps hnodup Ξ φ) hs es)
    (hfp : List.Forall₂ (ExprProjTeleOK E B nodes) hs es) :
    List.Forall₂ (fun r x' => ∀ u, RawTermDenotes nodes u r →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ u x' ∧
      ExprProjTeleOK E B nodes u x') rs es := by
  induction hfr generalizing es with
  | nil => cases hfd; exact .nil
  | cons hr0 _ ih =>
    cases hfd with | cons hd0 hfd' =>
    cases hfp with | cons hp0 hfp' =>
    exact .cons (fun u hu => exprDenotes_rawTerm_eq hr0 hu hd0 hp0) (ih hfd' hfp')

/-- Decompose a denoted application spine into its head handle/expression and argument lists. -/
theorem exprDenotes_spine_decomp {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)} :
    ∀ (r : RawTerm) {e : U32} {e' : Expr ζ ps.length n},
      RawTermDenotes nodes e r →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∃ (eH : U32) (h' : Expr ζ ps.length n) (argHs : List U32) (args' : List (Expr ζ ps.length n)),
        e' = args'.foldl .app h' ∧
        RawTermDenotes nodes eH (RawTerm.spine r).1 ∧
        ExprDenotes E K B nodes levels ps hnodup Ξ φ eH h' ∧
        ExprProjTeleOK E B nodes eH h' ∧
        List.Forall₂ (RawTermDenotes nodes) argHs (RawTerm.spine r).2 ∧
        List.Forall₂ (ExprDenotes E K B nodes levels ps hnodup Ξ φ) argHs args' ∧
        List.Forall₂ (ExprProjTeleOK E B nodes) argHs args'
  | .app f a, e, e', hr, hd, hp => by
    cases hr with | app hc hrf hra =>
    cases hd with
    | app hc' hdf hda =>
      rw [hc] at hc'; cases hc'
      cases hp with
      | app hcp hpf hpa =>
        rw [hc] at hcp; cases hcp
        obtain ⟨eH, h', argHs, args', heq, hrH, hdH, hpH, hfr, hfd, hfp⟩ :=
          exprDenotes_spine_decomp f hrf hdf hpf
        refine ⟨eH, h', argHs ++ [_], args' ++ [_], ?_, hrH, hdH, hpH,
          forall₂_snoc_split hfr hra,
          forall₂_snoc_split hfd hda,
          forall₂_snoc_split hfp hpa⟩
        rw [List.foldl_append, ← heq]; rfl
      | _ => simp_all
    | _ => simp_all
  | .bound _, e, e', hr, hd, hp | .free _, e, e', hr, hd, hp | .sort _, e, e', hr, hd, hp
  | .const _ _, e, e', hr, hd, hp | .lam _ _, e, e', hr, hd, hp | .pi _ _, e, e', hr, hd, hp
  | .letE _ _ _, e, e', hr, hd, hp | .proj _ _ _, e, e', hr, hd, hp
  | .natLit _, e, e', hr, hd, hp | .strLit _, e, e', hr, hd, hp =>
    ⟨e, e', [], [], rfl, hr, hd, hp, .nil, .nil, .nil⟩

/-- Rebuild `ExprDenotes` + `ExprProjTeleOK` on a handle denoting `args.foldl .app hR`. -/
theorem exprDenotes_foldl_app_of_raw {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {args : List RawTerm} {args' : List (Expr ζ ps.length n)}
    (hArgs : List.Forall₂ (fun r a' => ∀ u, RawTermDenotes nodes u r →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ u a' ∧ ExprProjTeleOK E B nodes u a') args args') :
    ∀ {hR : RawTerm} {h' : Expr ζ ps.length n} {e : U32},
      (∀ u, RawTermDenotes nodes u hR →
        ExprDenotes E K B nodes levels ps hnodup Ξ φ u h' ∧ ExprProjTeleOK E B nodes u h') →
      RawTermDenotes nodes e (args.foldl .app hR) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (args'.foldl .app h') ∧
      ExprProjTeleOK E B nodes e (args'.foldl .app h') := by
  induction hArgs with
  | nil => intro hR h' e hH he; exact hH e he
  | cons ha hrest ih =>
    intro hR h' e hH he
    exact ih (fun u hu => by
      cases hu with | app hc hf ha' =>
      obtain ⟨df, pf⟩ := hH _ hf
      obtain ⟨da, pa⟩ := ha _ ha'
      exact ⟨.app hc df da, .app hc pf pa⟩) he

/-- Extract a typing derivation for the head of a well-typed application spine. -/
private theorem foldl_app_head_ty {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ (args : List (Expr ζ ℓ n)) {h T : Expr ζ ℓ n},
      (E[Γ] ⊢ args.foldl .app h : T) → ∃ T_h, (E[Γ] ⊢ h : T_h)
  | [], _, T, hTy => ⟨T, hTy⟩
  | a :: rest, h, T, hTy => by
    obtain ⟨T_app, hApp⟩ := foldl_app_head_ty rest hTy
    obtain ⟨D, B, hf, _, _⟩ := Defeq.app_inv hApp
    exact ⟨.forallE D B, hf⟩

/-- Lift a head definitional equality through an application spine. -/
theorem foldl_app_defeq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    ∀ (args : List (Expr ζ ℓ n)) {h1 h2 T_head T_out : Expr ζ ℓ n},
      (E[Γ] ⊢ h1 ≡ h2 : T_head) →
      (E[Γ] ⊢ args.foldl .app h1 : T_out) →
      (E[Γ] ⊢ args.foldl .app h1 ≡ args.foldl .app h2 : T_out)
  | [], h1, h2, T_head, T_out, hEq, hTy =>
    TypeEq.conv (Defeq.uniqTy hE hΓ hEq.left hTy) hEq
  | a :: rest, h1, h2, T_head, T_out, hEq, hTy => by
    obtain ⟨T_app, hApp⟩ := foldl_app_head_ty rest hTy
    obtain ⟨D, B, hf, ha, _⟩ := Defeq.app_inv hApp
    have hPiTy : E[Γ] ⊢ h1 ≡ h2 : .forallE D B :=
      TypeEq.conv (Defeq.uniqTy hE hΓ hEq.left hf) hEq
    obtain ⟨uPi, hPiSort⟩ := hf.regular
    obtain ⟨⟨uD, hDSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hPiSort
    have hBInst : E[Γ] ⊢ B.inst a : .sort uB := by
      simpa [Expr.inst] using hBSort.substitution (SubstWF.inst hΓ ha)
    have hAppEq : E[Γ] ⊢ .app h1 a ≡ .app h2 a : B.inst a :=
      Defeq.appDF hDSort hBSort hPiTy ha hBInst
    exact foldl_app_defeq hE hΓ rest hAppEq hTy

/-- Weakening a closed denoted expression (`Ξ = .nil`, `φ = fun _ => none`) to any
`varTele Γ` context (`wkClosed`). -/
theorem exprDenotes_wkClosed {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {n : Nat} (Γ : Metalean.Ctx ζ ps.length 0 n) (φ : U32 → Option (Var n))
    {e : U32} {e' : Expr ζ ps.length 0} {r : RawTerm}
    (hr : RawTermDenotes nodes e r)
    (hd : ExprDenotes E .all B nodes levels ps hnodup .nil (fun _ => none) e e')
    (hp : ExprProjTeleOK E B nodes e e')
    (hTy : ∃ T, E[.nil] ⊢ e' : T) :
    ExprDenotes E .all B nodes levels ps hnodup (varTele Γ) φ e (e'.wkClosed (n := n)) ∧
    ExprProjTeleOK E B nodes e (e'.wkClosed (n := n)) := by
  have hmb : r.maxBound ≤ 0 := exprDenotes_maxBound_le hd hr
  have hσWF : E[(varTele Γ).toCtx] ⊢ (Fin.elim0 : Subst ζ ps.length 0 n) ⊣
      (LocalContext.nil (ζ := ζ) (ℓ := ps.length)).toCtx := fun v => v.elim0
  have hres := exprDenotes_rename_ctx hd hp (varTele Γ) φ (Fin.elim0 : Ren 0 n) (Fin.elim0 : Subst ζ ps.length 0 n)
    0 r hr hmb (Nat.zero_le _) (Nat.zero_le _) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ _ h => by cases h) (fun v => v.elim0) hσWF .nil
    (by
      obtain ⟨T, hT⟩ := hTy
      refine ⟨T, ?_⟩
      simp only [LocalContext.toCtx, LocalContext.letSubst]
      rwa [show (Fin.elim0 : Subst ζ ps.length 0 0) = Subst.id from funext fun v => v.elim0, Expr.subst_id])
  rwa [← Expr.wkClosed_eq_rename] at hres

/-- One-step `snocVar` weakening of `ExprDenotes` + `ExprProjTeleOK` for `r.maxBound = 0`. -/
private theorem exprDenotes_snocVar_wk {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {e' A : Expr ζ ps.length n} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) (hmb : r.maxBound = 0)
    (hd : ExprDenotes E .all B nodes levels ps hnodup Ξ φ e e')
    (hp : ExprProjTeleOK E B nodes e e')
    (hok : E[Ξ.toCtx] ⊢ ok)
    (hTy : ∃ T, E[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst : T) :
    ExprDenotes E .all B nodes levels ps hnodup (Ξ.snocVar A) (liftFree φ) e e'.wk ∧
    ExprProjTeleOK E B nodes e e'.wk := by
  have hσWF : E[(Ξ.snocVar A).toCtx] ⊢ Subst.wk ⊣ Ξ.toCtx := by
    simp only [LocalContext.toCtx]; exact SubstWF.wk _ hok
  have hComm : ∀ v : Var n, (Expr.var (Ren.wkFrom n v)).subst (Ξ.snocVar A).letSubst =
      (Ξ.letSubst v).subst Subst.wk := fun v => by
    have hv : Ren.wkFrom n v = v.castSucc := Ren.wkFrom_of_lt v v.isLt
    change (Ξ.snocVar A).letSubst (Ren.wkFrom n v) = _
    rw [hv]
    exact (Subst.lift_castSucc Ξ.letSubst v).trans (Expr.subst_wk _).symm
  have hres := exprDenotes_rename_ctx hd hp (Ξ.snocVar A) (liftFree φ) (Ren.wkFrom n) Subst.wk 0 r hr (by omega)
    (Nat.zero_le _) (Nat.zero_le _) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun fv v hv => by simp [liftFree, hv, Ren.wkFrom, v.isLt]) hComm hσWF hok hTy
  exact hres

/-- One-step `snocLet` weakening of `ExprDenotes` + `ExprProjTeleOK` for `r.maxBound = 0`. -/
private theorem exprDenotes_snocLet_wk {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {e' A w : Expr ζ ps.length n} {r : RawTerm}
    (hr : RawTermDenotes nodes e r) (hmb : r.maxBound = 0)
    (hd : ExprDenotes E .all B nodes levels ps hnodup Ξ φ e e')
    (hp : ExprProjTeleOK E B nodes e e')
    (hok : E[Ξ.toCtx] ⊢ ok)
    (hTy : ∃ T, E[Ξ.toCtx] ⊢ e'.subst Ξ.letSubst : T) :
    ExprDenotes E .all B nodes levels ps hnodup (Ξ.snocLet A w) (liftFree φ) e e'.wk ∧
    ExprProjTeleOK E B nodes e e'.wk := by
  have hσWF : E[(Ξ.snocLet A w).toCtx] ⊢ Subst.id ⊣ Ξ.toCtx := by
    simp only [LocalContext.toCtx]; exact SubstWF.id hok
  have hComm : ∀ v : Var n, (Expr.var (Ren.wkFrom n v)).subst (Ξ.snocLet A w).letSubst =
      (Ξ.letSubst v).subst Subst.id := fun v => by
    have hv : Ren.wkFrom n v = v.castSucc := Ren.wkFrom_of_lt v v.isLt
    rw [hv]
    simp [LocalContext.letSubst, Expr.subst_id]
  have hres := exprDenotes_rename_ctx hd hp (Ξ.snocLet A w) (liftFree φ) (Ren.wkFrom n) Subst.id 0 r hr (by omega)
    (Nat.zero_le _) (Nat.zero_le _) (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun fv v hv => by simp [liftFree, hv, Ren.wkFrom, v.isLt]) hComm hσWF hok hTy
  exact hres

private theorem rtd_app_parts {nodes : Nat → Option expr_ast.Node} {e : U32} {f a : RawTerm}
    (read : RawTermDenotes nodes e (.app f a)) :
    ∃ ef ea, nodes e.val = some (.App ef ea) ∧
      RawTermDenotes nodes ef f ∧ RawTermDenotes nodes ea a :=
  match read with
  | .app node rf ra => ⟨_, _, node, rf, ra⟩

private theorem rtd_lam_parts {nodes : Nat → Option expr_ast.Node} {e : U32} {t b : RawTerm}
    (read : RawTermDenotes nodes e (.lam t b)) :
    ∃ et eb, nodes e.val = some (.Lam et eb) ∧
      RawTermDenotes nodes et t ∧ RawTermDenotes nodes eb b :=
  match read with
  | .lam node rt rb => ⟨_, _, node, rt, rb⟩

private theorem rtd_pi_parts {nodes : Nat → Option expr_ast.Node} {e : U32} {t b : RawTerm}
    (read : RawTermDenotes nodes e (.pi t b)) :
    ∃ et eb, nodes e.val = some (.Pi et eb) ∧
      RawTermDenotes nodes et t ∧ RawTermDenotes nodes eb b :=
  match read with
  | .pi node rt rb => ⟨_, _, node, rt, rb⟩

private theorem rtd_let_parts {nodes : Nat → Option expr_ast.Node} {e : U32} {t v b : RawTerm}
    (read : RawTermDenotes nodes e (.letE t v b)) :
    ∃ et ev eb, nodes e.val = some (.Let et ev eb) ∧
      RawTermDenotes nodes et t ∧ RawTermDenotes nodes ev v ∧ RawTermDenotes nodes eb b :=
  match read with
  | .letE node rt rv rb => ⟨_, _, _, node, rt, rv, rb⟩

private theorem rtd_free_node {nodes : Nat → Option expr_ast.Node} {e fv : U32}
    (read : RawTermDenotes nodes e (.free fv)) : nodes e.val = some (.Free fv) :=
  match read with
  | .free node => node

private theorem rtd_free_at {nodes : Nat → Option expr_ast.Node} {e fv : U32}
    {r : RawTerm} (node : nodes e.val = some (.Free fv)) (read : RawTermDenotes nodes e r) :
    r = .free fv := by
  cases read with
  | free hc =>
    rw [node] at hc
    cases hc
    rfl
  | _ => simp_all only [Option.some.injEq, reduceCtorEq]

private theorem substOne_bound_eq {idx : Nat} {value : RawTerm} (closed : value.maxBound = 0) :
    (RawTerm.bound idx).substOne value idx = value := by
  simp only [RawTerm.substOne, RawTerm.substBlock, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
    List.length_singleton, Nat.zero_lt_one, ↓reduceDIte, List.getElem_cons_zero]
  exact RawTerm.shift_of_maxBound_le (Nat.le_of_eq closed)

private theorem substOne_bound_lt {idx depth : Nat} {value : RawTerm} (below : idx < depth) :
    (RawTerm.bound idx).substOne value depth = .bound idx := by
  simp only [RawTerm.substOne, RawTerm.substBlock, below, ↓reduceIte]

private abbrev SubstOneRead {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre)
    (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    {ps : List U32} (hnodup : ps.Nodup) (e_v : U32) (r_v : RawTerm)
    {n₁ m₁ : Nat} (Ξ₁ : Leap.EndStatement.LocalContext ζ ps.length n₁ m₁) (φ₁ : U32 → Option (Var n₁))
    (e : U32) (e' : Expr ζ ps.length n₁) : Prop :=
  ExprProjTeleOK E B nodes e e' →
  ∀ {n₂ m₂ : Nat} (Ξ₂ : Leap.EndStatement.LocalContext ζ ps.length n₂ m₂) (φ₂ : U32 → Option (Var n₂))
    (σ : Subst ζ ps.length n₁ n₂) (σ_ctx : Subst ζ ps.length m₁ m₂)
    (v_d : Expr ζ ps.length n₂) (d : Nat) (r : RawTerm) (e2 : U32)
    (hn : n₁ = n₂ + 1) (hd : d ≤ n₂),
    RawTermDenotes nodes e r →
    r.maxBound ≤ d + 1 →
    RawTermDenotes nodes e2 (r.substOne r_v d) →
    ExprDenotes E .all B nodes levels ps hnodup Ξ₂ φ₂ e_v v_d →
    ExprProjTeleOK E B nodes e_v v_d →
    (∃ Tv, E[Ξ₂.toCtx] ⊢ v_d.subst Ξ₂.letSubst : Tv) →
    (∀ i (hi : i < d), σ ⟨n₁ - 1 - i, by omega⟩ = .var ⟨n₂ - 1 - i, by omega⟩) →
    σ ⟨n₁ - 1 - d, by omega⟩ = v_d →
    (∀ fv v, φ₁ fv = some v → ∃ v₂, φ₂ fv = some v₂ ∧ σ v = .var v₂) →
    (∀ v : Var n₁, (σ v).subst Ξ₂.letSubst = (Ξ₁.letSubst v).subst σ_ctx) →
    (E[Ξ₂.toCtx] ⊢ σ_ctx ⊣ Ξ₁.toCtx) →
    (E[Ξ₁.toCtx] ⊢ ok) → (E[Ξ₂.toCtx] ⊢ ok) →
    (∃ T, E[Ξ₁.toCtx] ⊢ e'.subst Ξ₁.letSubst : T) →
    ExprDenotes E .all B nodes levels ps hnodup Ξ₂ φ₂ e2 (e'.subst σ) ∧
    ExprProjTeleOK E B nodes e2 (e'.subst σ)

private theorem substOneRead_app {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {e_v : U32} {r_v : RawTerm}
    {n₁ m₁ : Nat} {Ξ₁ : Leap.EndStatement.LocalContext ζ ps.length n₁ m₁} {φ₁ : U32 → Option (Var n₁)}
    {e f a : U32} {f' a' : Expr ζ ps.length n₁} (hc : nodes e.val = some (.App f a))
    (ihf : SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ f f') (iha : SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ a a') :
    SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ e (.app f' a') := by
  intro hpt n₂ m₂ Ξ₂ φ₂ σ σ_ctx v_d d r e2 hn hd hr hmb he2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨T, hTy⟩
  change E[Ξ₁.toCtx] ⊢ Expr.app (f'.subst Ξ₁.letSubst) (a'.subst Ξ₁.letSubst) : T at hTy
  obtain ⟨rf, ra, rawEq, hrf, hra⟩ := rawTermDenotes_app_inv hc hr
  obtain ⟨hpf, hpa⟩ := exprProjTeleOK_app_inv hc hpt
  have bounds := Nat.max_le.mp (rawEq ▸ hmb : (RawTerm.app rf ra).maxBound ≤ d + 1)
  have substituted : RawTermDenotes nodes e2 (.app (rf.substOne r_v d) (ra.substOne r_v d)) :=
    show RawTermDenotes nodes e2 ((RawTerm.app rf ra).substOne r_v d) from rawEq ▸ he2
  obtain ⟨f2, a2, hc2, hf2, ha2⟩ := rtd_app_parts substituted
  obtain ⟨D, B₀, hfTy, haTy, _⟩ := Defeq.app_inv hTy
  obtain ⟨df, pf⟩ := ihf hpf Ξ₂ φ₂ σ σ_ctx v_d d _ _ hn hd hrf bounds.1 hf2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨_, hfTy⟩
  obtain ⟨da, pa⟩ := iha hpa Ξ₂ φ₂ σ σ_ctx v_d d _ _ hn hd hra bounds.2 ha2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨_, haTy⟩
  exact ⟨.app hc2 df da, .app hc2 pf pa⟩

private theorem substLift_below {ζ : Sigs} {ℓ n₁ n₂ d : Nat} {σ : Subst ζ ℓ n₁ n₂}
    (hn : n₁ = n₂ + 1) (hd : d ≤ n₂)
    (below : ∀ i (hi : i < d), σ ⟨n₁ - 1 - i, by omega⟩ = .var ⟨n₂ - 1 - i, by omega⟩) :
    ∀ i (hi : i < d + 1), σ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = .var ⟨n₂ + 1 - 1 - i, by omega⟩ := by
  intro i hi
  cases i with
  | zero => exact Subst.lift_last σ
  | succ j =>
    have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
        Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, Subst.lift_castSucc, below j (by omega)]
    let v : Var n₂ := ⟨n₂ - 1 - j, by omega⟩
    exact congrArg Expr.var ((Ren.wkFrom_of_lt v v.isLt).trans (Fin.ext (by dsimp [v]; omega)))

private theorem substLift_at {ζ : Sigs} {ℓ n₁ n₂ d : Nat} {σ : Subst ζ ℓ n₁ n₂} {value : Expr ζ ℓ n₂}
    (hn : n₁ = n₂ + 1) (hd : d ≤ n₂)
    (atDepth : σ ⟨n₁ - 1 - d, by omega⟩ = value) :
    σ.lift ⟨n₁ + 1 - 1 - (d + 1), by omega⟩ = value.wk := by
  have h1 : (⟨n₁ + 1 - 1 - (d + 1), by omega⟩ : Var (n₁ + 1)) =
      Fin.castSucc ⟨n₁ - 1 - d, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [h1, Subst.lift_castSucc, atDepth]

private theorem substLift_freeMap {ζ : Sigs} {ℓ n₁ n₂ : Nat} {σ : Subst ζ ℓ n₁ n₂}
    {φ₁ : U32 → Option (Var n₁)} {φ₂ : U32 → Option (Var n₂)}
    (maps : ∀ fv v, φ₁ fv = some v → ∃ v₂, φ₂ fv = some v₂ ∧ σ v = .var v₂) :
    ∀ fv v, liftFree φ₁ fv = some v → ∃ v₂, liftFree φ₂ fv = some v₂ ∧ σ.lift v = .var v₂ := by
  intro fv v hv
  obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨v₂, hv₂, hσv⟩ := maps fv v₀ hv₀
  refine ⟨v₂.castSucc, Option.map_eq_some_iff.mpr ⟨v₂, hv₂, rfl⟩, ?_⟩
  rw [Subst.lift_castSucc, hσv]
  exact congrArg Expr.var (Ren.wkFrom_of_lt v₂ v₂.isLt)

private theorem substOneRead_lam {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {e_v : U32} {r_v : RawTerm}
    {n₁ m₁ : Nat} {Ξ₁ : Leap.EndStatement.LocalContext ζ ps.length n₁ m₁} {φ₁ : U32 → Option (Var n₁)}
    (hrv : RawTermDenotes nodes e_v r_v)
    (hmbv : r_v.maxBound = 0)
    {e t b : U32} {t' : Expr ζ ps.length n₁} {b' : Expr ζ ps.length (n₁ + 1)}
    (hc : nodes e.val = some (.Lam t b))
    (iht : SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ t t')
    (ihb : SubstOneRead B nodes levels hnodup e_v r_v (Ξ₁.snocVar t') (liftFree φ₁) b b') :
    SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ e (.lam t' b') := by
  intro hpt n₂ m₂ Ξ₂ φ₂ σ σ_ctx v_d d r e2 hn hd hr hmb he2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨T, hTy⟩
  change E[Ξ₁.toCtx] ⊢ Expr.lam (t'.subst Ξ₁.letSubst) (b'.subst Ξ₁.letSubst.lift) : T at hTy
  obtain ⟨rt, rb, rawEq, hrt, hrb⟩ := rawTermDenotes_lam_inv hc hr
  obtain ⟨hpt', hpb⟩ := exprProjTeleOK_lam_inv hc hpt
  have bounds := Nat.max_le.mp (rawEq ▸ hmb : (RawTerm.lam rt rb).maxBound ≤ d + 1)
  have substituted : RawTermDenotes nodes e2 (.lam (rt.substOne r_v d) (rb.substOne r_v (d + 1))) :=
    show RawTermDenotes nodes e2 ((RawTerm.lam rt rb).substOne r_v d) from rawEq ▸ he2
  obtain ⟨t2, b2, hc2, ht2, hb2⟩ := rtd_lam_parts substituted
  obtain ⟨B₀, hbTy, hPiEq⟩ := Defeq.lam_inv hTy hok₁
  obtain ⟨uPi, hPiSort⟩ := hPiEq.right
  obtain ⟨⟨uT, hTSort⟩, _⟩ := Defeq.forallE_inv hPiSort
  have hokSnoc₁ : E[(Ξ₁.snocVar t').toCtx] ⊢ ok := hok₁.snoc ⟨uT, hTSort⟩
  obtain ⟨dt, pt⟩ := iht hpt' Ξ₂ φ₂ σ σ_ctx v_d d _ _ hn hd hrt bounds.1 ht2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨_, hTSort⟩
  have hCommExpr : ∀ (x : Expr ζ ps.length n₁),
      (x.subst σ).subst Ξ₂.letSubst = (x.subst Ξ₁.letSubst).subst σ_ctx := fun x => by
    rw [Expr.subst_subst, Expr.subst_subst]
    exact congrArg (fun s => x.subst s) (funext fun v => by simpa [Subst.comp] using hComm v)
  have hTSort₂ : E[Ξ₂.toCtx] ⊢ (t'.subst σ).subst Ξ₂.letSubst : .sort uT := by
    rw [hCommExpr t']
    exact hTSort.substitution hσWF
  have hokSnoc₂ : E[(Ξ₂.snocVar (t'.subst σ)).toCtx] ⊢ ok := by
    simp only [LocalContext.toCtx]; exact hok₂.snoc ⟨uT, hTSort₂⟩
  have hσLift : E[(Ξ₂.snocVar (t'.subst σ)).toCtx] ⊢ σ_ctx.lift ⊣ (Ξ₁.snocVar t').toCtx := by
    simp only [LocalContext.toCtx, hCommExpr t']
    exact SubstWF.lift ⟨uT, hTSort⟩ hσWF
  have hCommLift : ∀ v : Var (n₁ + 1),
      (σ.lift v).subst (Ξ₂.snocVar (t'.subst σ)).letSubst =
      ((Ξ₁.snocVar t').letSubst v).subst σ_ctx.lift := fun v => by
    cases v using Fin.lastCases with
    | last => simp [Subst.lift, LocalContext.letSubst]
    | cast j =>
      simp only [Subst.lift_castSucc, LocalContext.letSubst, Expr.wk_subst_lift]
      exact congrArg Expr.wk (hComm j)
  obtain ⟨hdv', hpv'⟩ := exprDenotes_snocVar_wk hrv hmbv hdv hpv hok₂ hTyv
  have hTyv' : ∃ Tv, E[(Ξ₂.snocVar (t'.subst σ)).toCtx] ⊢ v_d.wk.subst (Ξ₂.snocVar (t'.subst σ)).letSubst : Tv := by
    obtain ⟨Tv, hTv⟩ := hTyv
    refine ⟨Tv.wk, ?_⟩
    simp only [LocalContext.toCtx, LocalContext.letSubst, Expr.wk_subst_lift]
    exact hTv.wk _
  have hσlt' := substLift_below hn hd hσlt
  have hσeq' := substLift_at hn hd hσeq
  have hφ' := substLift_freeMap hφ
  obtain ⟨db, pb⟩ := ihb hpb (Ξ₂.snocVar (t'.subst σ)) (liftFree φ₂) σ.lift σ_ctx.lift v_d.wk
    (d + 1) _ _ (by omega) (by omega) hrb (by omega) hb2 hdv' hpv' hTyv' hσlt' hσeq' hφ' hCommLift
    hσLift hokSnoc₁ hokSnoc₂ ⟨B₀, hbTy⟩
  exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩

private theorem substOneRead_pi {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {e_v : U32} {r_v : RawTerm}
    {n₁ m₁ : Nat} {Ξ₁ : Leap.EndStatement.LocalContext ζ ps.length n₁ m₁} {φ₁ : U32 → Option (Var n₁)}
    (hrv : RawTermDenotes nodes e_v r_v)
    (hmbv : r_v.maxBound = 0)
    {e t b : U32} {t' : Expr ζ ps.length n₁} {b' : Expr ζ ps.length (n₁ + 1)}
    (hc : nodes e.val = some (.Pi t b))
    (iht : SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ t t')
    (ihb : SubstOneRead B nodes levels hnodup e_v r_v (Ξ₁.snocVar t') (liftFree φ₁) b b') :
    SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ e (.forallE t' b') := by
  intro hpt n₂ m₂ Ξ₂ φ₂ σ σ_ctx v_d d r e2 hn hd hr hmb he2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨T, hTy⟩
  change E[Ξ₁.toCtx] ⊢ Expr.forallE (t'.subst Ξ₁.letSubst) (b'.subst Ξ₁.letSubst.lift) : T at hTy
  obtain ⟨rt, rb, rawEq, hrt, hrb⟩ := rawTermDenotes_pi_inv hr hc
  obtain ⟨hpt', hpb⟩ := exprProjTeleOK_pi_inv hc hpt
  have bounds := Nat.max_le.mp (rawEq ▸ hmb : (RawTerm.pi rt rb).maxBound ≤ d + 1)
  have substituted : RawTermDenotes nodes e2 (.pi (rt.substOne r_v d) (rb.substOne r_v (d + 1))) :=
    show RawTermDenotes nodes e2 ((RawTerm.pi rt rb).substOne r_v d) from rawEq ▸ he2
  obtain ⟨t2, b2, hc2, ht2, hb2⟩ := rtd_pi_parts substituted
  obtain ⟨⟨uT, hTSort⟩, ⟨uB, hBSort⟩⟩ := Defeq.forallE_inv hTy
  have hokSnoc₁ : E[(Ξ₁.snocVar t').toCtx] ⊢ ok := hok₁.snoc ⟨uT, hTSort⟩
  obtain ⟨dt, pt⟩ := iht hpt' Ξ₂ φ₂ σ σ_ctx v_d d _ _ hn hd hrt bounds.1 ht2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨_, hTSort⟩
  have hCommExpr : ∀ (x : Expr ζ ps.length n₁),
      (x.subst σ).subst Ξ₂.letSubst = (x.subst Ξ₁.letSubst).subst σ_ctx := fun x => by
    rw [Expr.subst_subst, Expr.subst_subst]
    exact congrArg (fun s => x.subst s) (funext fun v => by simpa [Subst.comp] using hComm v)
  have hTSort₂ : E[Ξ₂.toCtx] ⊢ (t'.subst σ).subst Ξ₂.letSubst : .sort uT := by
    rw [hCommExpr t']
    exact hTSort.substitution hσWF
  have hokSnoc₂ : E[(Ξ₂.snocVar (t'.subst σ)).toCtx] ⊢ ok := by
    simp only [LocalContext.toCtx]; exact hok₂.snoc ⟨uT, hTSort₂⟩
  have hσLift : E[(Ξ₂.snocVar (t'.subst σ)).toCtx] ⊢ σ_ctx.lift ⊣ (Ξ₁.snocVar t').toCtx := by
    simp only [LocalContext.toCtx, hCommExpr t']
    exact SubstWF.lift ⟨uT, hTSort⟩ hσWF
  have hCommLift : ∀ v : Var (n₁ + 1),
      (σ.lift v).subst (Ξ₂.snocVar (t'.subst σ)).letSubst =
      ((Ξ₁.snocVar t').letSubst v).subst σ_ctx.lift := fun v => by
    cases v using Fin.lastCases with
    | last => simp [Subst.lift, LocalContext.letSubst]
    | cast j =>
      simp only [Subst.lift_castSucc, LocalContext.letSubst, Expr.wk_subst_lift]
      exact congrArg Expr.wk (hComm j)
  obtain ⟨hdv', hpv'⟩ := exprDenotes_snocVar_wk hrv hmbv hdv hpv hok₂ hTyv
  have hTyv' : ∃ Tv, E[(Ξ₂.snocVar (t'.subst σ)).toCtx] ⊢ v_d.wk.subst (Ξ₂.snocVar (t'.subst σ)).letSubst : Tv := by
    obtain ⟨Tv, hTv⟩ := hTyv
    refine ⟨Tv.wk, ?_⟩
    simp only [LocalContext.toCtx, LocalContext.letSubst, Expr.wk_subst_lift]
    exact hTv.wk _
  have hσlt' := substLift_below hn hd hσlt
  have hσeq' := substLift_at hn hd hσeq
  have hφ' := substLift_freeMap hφ
  obtain ⟨db, pb⟩ := ihb hpb (Ξ₂.snocVar (t'.subst σ)) (liftFree φ₂) σ.lift σ_ctx.lift v_d.wk
    (d + 1) _ _ (by omega) (by omega) hrb (by omega) hb2 hdv' hpv' hTyv' hσlt' hσeq' hφ' hCommLift
    hσLift hokSnoc₁ hokSnoc₂ ⟨_, hBSort⟩
  exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩

private theorem substLift_snocLet {ζ : Sigs} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : Leap.EndStatement.LocalContext ζ ℓ n₁ m₁} {Ξ₂ : Leap.EndStatement.LocalContext ζ ℓ n₂ m₂}
    {σ : Subst ζ ℓ n₁ n₂} {σ_ctx : Subst ζ ℓ m₁ m₂}
    (type value : Expr ζ ℓ n₁)
    (comm : ∀ x, (σ x).subst Ξ₂.letSubst = (Ξ₁.letSubst x).subst σ_ctx)
    (commValue : (value.subst σ).subst Ξ₂.letSubst = (value.subst Ξ₁.letSubst).subst σ_ctx) :
    ∀ x : Var (n₁ + 1),
      (σ.lift x).subst (Ξ₂.snocLet (type.subst σ) (value.subst σ)).letSubst =
      ((Ξ₁.snocLet type value).letSubst x).subst σ_ctx := by
  intro x
  cases x using Fin.lastCases with
  | last =>
    rw [Subst.lift_last]
    change Ξ₂.letSubst.extend ((value.subst σ).subst Ξ₂.letSubst) (Fin.last n₂) =
      (Ξ₁.letSubst.extend (value.subst Ξ₁.letSubst) (Fin.last n₁)).subst σ_ctx
    rw [Subst.extend_last, Subst.extend_last]
    exact commValue
  | cast j =>
    simp only [Subst.lift_castSucc, LocalContext.letSubst, Expr.wk_subst_extend, Subst.extend_castSucc]
    exact comm j

private theorem substOneRead_letE {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {e_v : U32} {r_v : RawTerm}
    {n₁ m₁ : Nat} {Ξ₁ : Leap.EndStatement.LocalContext ζ ps.length n₁ m₁} {φ₁ : U32 → Option (Var n₁)}
    (hrv : RawTermDenotes nodes e_v r_v)
    (hmbv : r_v.maxBound = 0)
    {e t v b : U32} {t' v' : Expr ζ ps.length n₁} {b' : Expr ζ ps.length (n₁ + 1)}
    (hc : nodes e.val = some (.Let t v b))
    (iht : SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ t t') (ihv : SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ v v')
    (ihb : SubstOneRead B nodes levels hnodup e_v r_v (Ξ₁.snocLet t' v') (liftFree φ₁) b b') :
    SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ e (.letE t' v' b') := by
  intro hpt n₂ m₂ Ξ₂ φ₂ σ σ_ctx v_d d r e2 hn hd hr hmb he2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨T, hTy⟩
  change E[Ξ₁.toCtx] ⊢ Expr.letE (t'.subst Ξ₁.letSubst) (v'.subst Ξ₁.letSubst) (b'.subst Ξ₁.letSubst.lift) : T at hTy
  obtain ⟨rt, rv, rb, rawEq, hrt, hrv', hrb⟩ := rawTermDenotes_letE_inv hc hr
  obtain ⟨hpt', hpv', hpb⟩ := exprProjTeleOK_letE_inv hc hpt
  have bounds := (rawEq ▸ hmb : (RawTerm.letE rt rv rb).maxBound ≤ d + 1)
  have domainBound := (Nat.max_le.mp bounds).1
  have innerBounds := Nat.max_le.mp (Nat.max_le.mp bounds).2
  have substituted : RawTermDenotes nodes e2 (.letE (rt.substOne r_v d) (rv.substOne r_v d) (rb.substOne r_v (d + 1))) :=
    show RawTermDenotes nodes e2 ((RawTerm.letE rt rv rb).substOne r_v d) from rawEq ▸ he2
  obtain ⟨t2, v2, b2, hc2, ht2, hv2, hb2⟩ := rtd_let_parts substituted
  obtain ⟨r0, ⟨uT, hTSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hTy hok₁
  obtain ⟨dt, pt⟩ := iht hpt' Ξ₂ φ₂ σ σ_ctx v_d d _ _ hn hd hrt domainBound ht2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨_, hTSort⟩
  obtain ⟨dv, pv⟩ := ihv hpv' Ξ₂ φ₂ σ σ_ctx v_d d _ _ hn hd hrv' innerBounds.1 hv2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨_, hvTy⟩
  have hCommExpr : ∀ (x : Expr ζ ps.length n₁),
      (x.subst σ).subst Ξ₂.letSubst = (x.subst Ξ₁.letSubst).subst σ_ctx := fun x => by
    rw [Expr.subst_subst, Expr.subst_subst]
    exact congrArg (fun s => x.subst s) (funext fun u0 => by simpa [Subst.comp] using hComm u0)
  have hCommLet : ∀ x : Var (n₁ + 1),
      (σ.lift x).subst (Ξ₂.snocLet (t'.subst σ) (v'.subst σ)).letSubst =
      ((Ξ₁.snocLet t' v').letSubst x).subst σ_ctx :=
    substLift_snocLet t' v' hComm (hCommExpr v')
  obtain ⟨hdv', hpv'2⟩ := exprDenotes_snocLet_wk hrv hmbv hdv hpv hok₂ hTyv
  have hTyv' : ∃ Tv, E[(Ξ₂.snocLet (t'.subst σ) (v'.subst σ)).toCtx] ⊢
      v_d.wk.subst (Ξ₂.snocLet (t'.subst σ) (v'.subst σ)).letSubst : Tv := by
    obtain ⟨Tv, hTv⟩ := hTyv
    exact ⟨Tv, by simpa [LocalContext.toCtx, LocalContext.letSubst, Expr.wk_subst_extend] using hTv⟩
  have hσlt' := substLift_below hn hd hσlt
  have hσeq' := substLift_at hn hd hσeq
  have hφ' := substLift_freeMap hφ
  have hSubLetEq : (b'.subst Ξ₁.letSubst.lift).inst (v'.subst Ξ₁.letSubst) =
      b'.subst (Ξ₁.snocLet t' v').letSubst := by
    rw [Expr.inst, Expr.subst_subst]
    refine congrArg (fun s => b'.subst s) (funext fun x => ?_)
    cases x using Fin.lastCases with
    | last => simp [Subst.comp, Subst.lift, LocalContext.letSubst, Subst.extend_last]
    | cast j =>
      simp [Subst.comp, Subst.lift_castSucc, LocalContext.letSubst, Subst.extend_castSucc,
        Expr.wk, Expr.wkFrom_subst, Expr.subst_id]
  have hbLetTy : E[(Ξ₁.snocLet t' v').toCtx] ⊢ b'.subst (Ξ₁.snocLet t' v').letSubst : r0 := by
    rw [← hSubLetEq]; exact hbInst
  obtain ⟨db, pb⟩ := ihb hpb (Ξ₂.snocLet (t'.subst σ) (v'.subst σ)) (liftFree φ₂) σ.lift σ_ctx v_d.wk
    (d + 1) _ _ (by omega) (by omega) hrb (by omega) hb2 hdv' hpv'2 hTyv' hσlt' hσeq' hφ' hCommLet
    hσWF hok₁ hok₂ ⟨r0, hbLetTy⟩
  exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩

private theorem exprDenotes_substOne_raw_aux {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {e_v : U32} {r_v : RawTerm} (hrv : RawTermDenotes nodes e_v r_v) (hmbv : r_v.maxBound = 0) :
    ∀ {n₁ m₁ : Nat} {Ξ₁ : Leap.EndStatement.LocalContext ζ ps.length n₁ m₁} {φ₁ : U32 → Option (Var n₁)}
      {e : U32} {e' : Expr ζ ps.length n₁},
      ExprDenotes E .all B nodes levels ps hnodup Ξ₁ φ₁ e e' →
      SubstOneRead B nodes levels hnodup e_v r_v Ξ₁ φ₁ e e' := by
  intro n₁ m₁ Ξ₁ φ₁ e e' hden
  induction hden with
  | @bound n₁ m₁ Ξ₁ φ₁ e idx hlt hc =>
    intro _ n₂ m₂ Ξ₂ φ₂ σ _ v_d d r e2 hn hd hr hmb he2 hdv hpv _ hσlt hσeq _ _ _ _ _ _
    have rawEq := rawTermDenotes_bound_inv hc hr
    have rawBound : (RawTerm.bound idx.val).maxBound ≤ d + 1 := rawEq ▸ hmb
    change idx.val + 1 ≤ d + 1 at rawBound
    have substituted : RawTermDenotes nodes e2 ((RawTerm.bound idx.val).substOne r_v d) :=
      rawEq ▸ he2
    change ExprDenotes E .all B nodes levels ps hnodup Ξ₂ φ₂ e2 (σ ⟨n₁ - 1 - idx.val, by omega⟩) ∧
      ExprProjTeleOK E B nodes e2 (σ ⟨n₁ - 1 - idx.val, by omega⟩)
    by_cases hltD : idx.val < d
    · have read := (substOne_bound_lt (value := r_v) hltD) ▸ substituted
      obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv read
      have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
      subst idx2
      rw [hσlt idx.val hltD]
      exact ⟨.bound (by omega) hc2, .bound hc2⟩
    · have heqD : idx.val = d := by omega
      have atDepth := congrArg (fun depth => (RawTerm.bound idx.val).substOne r_v depth) heqD.symm
      have read := atDepth.trans (substOne_bound_eq hmbv) ▸ substituted
      have hEqIdx : (⟨n₁ - 1 - idx.val, by omega⟩ : Var n₁) = ⟨n₁ - 1 - d, by omega⟩ :=
        Fin.ext (congrArg (fun depth => n₁ - 1 - depth) heqD)
      rw [hEqIdx, hσeq]
      exact exprDenotes_rawTerm_eq hrv read hdv hpv
  | @free n₁ m₁ Ξ₁ φ₁ e fv v hc hfv =>
    intro _ n₂ m₂ Ξ₂ φ₂ σ _ _ _ r e2 _ _ hr _ he2 _ _ _ _ _ hφ _ _ _ _ _
    have hrEq := rtd_free_at hc hr
    subst r
    have hc2 := rtd_free_node he2
    obtain ⟨v₂, hv₂, hσv⟩ := hφ fv v hfv
    change ExprDenotes E .all B nodes levels ps hnodup Ξ₂ φ₂ e2 (σ v) ∧
      ExprProjTeleOK E B nodes e2 (σ v)
    rw [hσv]
    exact ⟨.free hc2 hv₂, .free hc2⟩
  | @sort n₁ m₁ Ξ₁ φ₁ e l u hc hu =>
    intro _ n₂ m₂ Ξ₂ φ₂ _ _ _ _ r e2 _ _ hr _ he2 _ _ _ _ _ _ _ _ _ _ _
    cases hr with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | @const n₁ m₁ Ξ₁ φ₁ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ n₂ m₂ Ξ₂ φ₂ σ _ _ _ r e2 _ _ hr _ he2 _ _ _ _ _ _ _ _ _ _ _
    cases hr with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv he2
      rw [Expr.wkClosed_subst]
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | @natLit n₁ m₁ Ξ₁ φ₁ e k t hc hlit =>
    intro _ n₂ m₂ Ξ₂ φ₂ σ _ _ _ r e2 _ _ hr _ he2 _ _ _ _ _ _ _ _ _ _ _
    cases hr with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv he2
      rw [Expr.wkClosed_subst]
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | @strLit n₁ m₁ Ξ₁ φ₁ e s t hc hlit =>
    intro _ n₂ m₂ Ξ₂ φ₂ σ _ _ _ r e2 _ _ hr _ he2 _ _ _ _ _ _ _ _ _ _ _
    cases hr with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | strLit hc2 =>
      rw [Expr.wkClosed_subst]
      exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  | @app n₁ m₁ Ξ₁ φ₁ e f a f' a' hc _ _ ihf iha =>
    exact substOneRead_app hc ihf iha
  | @lam n₁ m₁ Ξ₁ φ₁ e t b t' b' hc _ _ iht ihb =>
    exact substOneRead_lam hrv hmbv hc iht ihb
  | @pi n₁ m₁ Ξ₁ φ₁ e t b t' b' hc _ _ iht ihb =>
    exact substOneRead_pi hrv hmbv hc iht ihb
  | @letE n₁ m₁ Ξ₁ φ₁ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    exact substOneRead_letE hrv hmbv hc iht ihv ihb
  | @proj ι η n₁ m₁ Ξ₁ φ₁ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt n₂ m₂ Ξ₂ φ₂ σ σ_ctx v_d d r e2 hn hd hr hmb he2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨_, _⟩
    cases hr with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hps, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      simp only [RawTerm.maxBound] at hmb
      simp only [RawTerm.substOne, RawTerm.substBlock] at he2
      cases he2 with | proj hc2 hs2 =>
      obtain ⟨ds, ps'⟩ := ihs hps Ξ₂ φ₂ σ σ_ctx v_d d _ _ hn hd hrs hmb hs2 hdv hpv hTyv hσlt hσeq hφ hComm hσWF hok₁ hok₂ ⟨_, hsty⟩
      have hCommExpr : ∀ (x : Expr ζ ps.length n₁),
          (x.subst σ).subst Ξ₂.letSubst = (x.subst Ξ₁.letSubst).subst σ_ctx := fun x => by
        rw [Expr.subst_subst, Expr.subst_subst]
        exact congrArg (fun s => x.subst s) (funext fun u0 => by simpa [Subst.comp] using hComm u0)
      have hsty2 : E[Ξ₂.toCtx] ⊢ (s'.subst σ).subst Ξ₂.letSubst :
          .ind η sSort ls (fun p => ((ps_raw p).subst σ).subst Ξ₂.letSubst) hi.elim := by
        have hsub := hsty.substitution hσWF
        have params := funext fun p => (hCommExpr (ps_raw p)).symm
        have indices : (fun i => (hi.elim i : Expr ζ ps.length m₁).subst σ_ctx) = hi.elim :=
          funext hi.elim
        have typeEq := congrArg₂ (Expr.ind η sSort ls) params indices
        rw [hCommExpr s']
        change E[Ξ₂.toCtx] ⊢ (s'.subst Ξ₁.letSubst).subst σ_ctx :
          .ind η sSort ls (fun p => ((ps_raw p).subst Ξ₁.letSubst).subst σ_ctx)
            (fun i => (hi.elim i : Expr ζ ps.length m₁).subst σ_ctx) at hsub
        exact typeEq ▸ hsub
      rw [Metalean.Checker.Value.canonicalProjTerm_subst]
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty2 hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]

/-- Free-variable map built from a strictly-increasing list of opened locals `qs`: maps `qs[j].1`
to `⟨j, _⟩` and everything else to `none`. -/
def freeMapOfList {k : Nat} (qs : List (U32 × RawTerm)) (_hlen : qs.length = k) : U32 → Option (Var k) :=
  fun fv =>
    match qs.findIdx? (fun q => decide (q.1 = fv)) with
    | some j => if hj : j < k then some ⟨j, hj⟩ else none
    | none => none

theorem freeMapOfList_getElem {k : Nat} {qs : List (U32 × RawTerm)} (hlen : qs.length = k)
    (hpw : qs.Pairwise (fun a b => a.1.val < b.1.val)) (j : Nat) (hj : j < k) :
    freeMapOfList qs hlen (qs[j]'(by omega)).1 = some ⟨j, hj⟩ := by
  have hfi : qs.findIdx? (fun q => decide (q.1 = (qs[j]'(by omega)).1)) = some j := by
    rw [List.findIdx?_eq_some_iff_findIdx_eq]
    refine ⟨by omega, ?_⟩
    rw [List.findIdx_eq (by omega)]
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [decide_eq_false_iff_not]
    intro heq
    have hlt := List.pairwise_iff_getElem.mp hpw i j (by omega) (by omega) hi
    exact Nat.ne_of_lt hlt (congrArg UScalar.val heq)
  simp [freeMapOfList, hfi, hj]

theorem freeMapOfList_none_of_gt {k : Nat} {qs : List (U32 × RawTerm)} (hlen : qs.length = k)
    {fv : U32} (hgt : ∀ p ∈ qs, p.1.val < fv.val) :
    freeMapOfList qs hlen fv = none := by
  have hfi : qs.findIdx? (fun q => decide (q.1 = fv)) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro q hq
    simp only [decide_eq_false_iff_not]
    intro heq
    exact Nat.lt_irrefl _ (heq ▸ hgt q hq)
  simp [freeMapOfList, hfi]

/-- Opening a term under `varTele Δ_pre` (`φ = fun _ => none`) by substituting the `k` distinct
opened locals `qs` (`RawTerm.substBlock (qs.map (.free ·.1)) 0`) preserves the exact `Metalean`
expression `e'` under `(varTele Δ_pre, freeMapOfList qs)`. -/
private theorem exprDenotes_substBlock_free_aux {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k : Nat} {qs : List (U32 × RawTerm)} (hlen : qs.length = k)
    (hpw : qs.Pairwise (fun a b => a.1.val < b.1.val)) :
    ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
      {e : U32} {e' : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e e' →
      ExprProjTeleOK E B nodes e e' →
      ∀ (d : Nat) (hn : n = k + d), (∀ fv, φ fv = none) → ∀ {r : RawTerm} {e2 : U32},
      RawTermDenotes nodes e r →
      RawTermDenotes nodes e2 (r.substBlock (qs.map (fun q => RawTerm.free q.1)) d) →
      ExprDenotes E K B nodes levels ps hnodup Ξ
        (fun fv => (liftFreeN d (freeMapOfList qs hlen) fv).map (fun v => ⟨v.val, by omega⟩)) e2 e' ∧
      ExprProjTeleOK E B nodes e2 e' := by
  intro n m Ξ φ e e' hden
  induction hden with
  | @bound n m Ξ φ e idx hlt hc =>
    intro _ d hn _ r e2 hr he2
    cases hr with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      by_cases hltD : idx.val < d
      · simp only [hltD, ↓reduceIte] at he2
        obtain ⟨idx2, hc2, hval⟩ := rtd_bound_inv he2
        have hidx : idx2 = idx := UScalar.eq_of_val_eq hval
        subst hidx
        exact ⟨.bound hlt hc2, .bound hc2⟩
      · have hrel : idx.val - d < (qs.map (fun q => RawTerm.free q.1)).length := by
          simp only [List.length_map, hlen]; omega
        simp only [hltD, ↓reduceIte, hrel, ↓reduceDIte, List.getElem_map, RawTerm.shift] at he2
        cases he2 with | free hc2 =>
        have hj : qs.length - 1 - (idx.val - d) < k := by omega
        have hget := freeMapOfList_getElem hlen hpw (qs.length - 1 - (idx.val - d)) hj
        have hmap : (liftFreeN d (freeMapOfList qs hlen)
            (qs[qs.length - 1 - (idx.val - d)]'(by omega)).1).map
              (fun v => (⟨v.val, by omega⟩ : Var n)) =
            some ⟨n - 1 - idx.val, by omega⟩ := by
          rw [liftFreeN_apply, hget]
          simp only [Option.map_some]
          exact congrArg some (Fin.ext (by dsimp; omega))
        have hidxEq : (qs.map (fun q => RawTerm.free q.1)).length - 1 - (idx.val - d) =
            qs.length - 1 - (idx.val - d) := by simp
        simp only [hidxEq] at hc2
        exact ⟨.free hc2 hmap, .free hc2⟩
    | _ => simp_all
  | @free n m Ξ φ e fv v hc hfv =>
    intro _ _ _ hφ _ _ _ _
    rw [hφ fv] at hfv; cases hfv
  | @sort n m Ξ φ e l u hc hu =>
    intro _ _ _ _ r e2 hr he2
    cases hr with
    | sort hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      cases he2 with | sort hc2 => exact ⟨.sort hc2 hu, .sort hc2⟩
    | _ => simp_all
  | @const n m Ξ φ e cname us ls occ rc t hc hres hco hls hdt =>
    intro _ _ _ _ r e2 hr he2
    cases hr with
    | const hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      obtain ⟨us2, hc2, hus2⟩ := rtd_const_inv he2
      exact ⟨.const hc2 hres hco (by rwa [hus2]) hdt, .const hc2⟩
    | _ => simp_all
  | @natLit n m Ξ φ e kn t hc hlit =>
    intro _ _ _ _ r e2 hr he2
    cases hr with
    | natLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      obtain ⟨k2, hc2, hval⟩ := rtd_natLit_inv he2
      exact ⟨.natLit hc2 (by rwa [hval]), .natLit hc2⟩
    | _ => simp_all
  | @strLit n m Ξ φ e s t hc hlit =>
    intro _ _ _ _ r e2 hr he2
    cases hr with
    | strLit hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.substBlock] at he2
      cases he2 with | strLit hc2 => exact ⟨.strLit hc2 hlit, .strLit hc2⟩
    | _ => simp_all
  | @app n m Ξ φ e f a f' a' hc _ _ ihf iha =>
    intro hpt d hn hφ r e2 hr he2
    cases hr with
    | app hc' hrf hra =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hcp hpf hpa =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.substBlock] at he2
        cases he2 with | app hc2 hf2 ha2 =>
        obtain ⟨df, pf⟩ := ihf hpf d hn hφ hrf hf2
        obtain ⟨da, pa⟩ := iha hpa d hn hφ hra ha2
        exact ⟨.app hc2 df da, .app hc2 pf pa⟩
      | _ => simp_all
    | _ => simp_all
  | @lam n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ r e2 hr he2
    cases hr with
    | lam hc' hrt hrb =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hcp hpt' hpb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.substBlock] at he2
        cases he2 with | lam hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hpt' d hn hφ hrt ht2
        obtain ⟨db, pb⟩ := ihb hpb (d + 1) (by omega) (fun fv => by simp [liftFree, hφ fv]) hrb hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (freeMapOfList qs hlen) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (freeMapOfList qs hlen) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases liftFreeN d (freeMapOfList qs hlen) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.lam hc2 dt db, .lam hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @pi n m Ξ φ e t b t' b' hc _ _ iht ihb =>
    intro hpt d hn hφ r e2 hr he2
    cases hr with
    | pi hc' hrt hrb =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hcp hpt' hpb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.substBlock] at he2
        cases he2 with | pi hc2 ht2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hpt' d hn hφ hrt ht2
        obtain ⟨db, pb⟩ := ihb hpb (d + 1) (by omega) (fun fv => by simp [liftFree, hφ fv]) hrb hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (freeMapOfList qs hlen) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (freeMapOfList qs hlen) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases liftFreeN d (freeMapOfList qs hlen) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.pi hc2 dt db, .pi hc2 pt pb⟩
      | _ => simp_all
    | _ => simp_all
  | @letE n m Ξ φ e t v b t' v' b' hc _ _ _ iht ihv ihb =>
    intro hpt d hn hφ r e2 hr he2
    cases hr with
    | letE hc' hrt hrv hrb =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hcp hpt' hpv hpb =>
        rw [hc] at hcp; cases hcp
        simp only [RawTerm.substBlock] at he2
        cases he2 with | letE hc2 ht2 hv2 hb2 =>
        obtain ⟨dt, pt⟩ := iht hpt' d hn hφ hrt ht2
        obtain ⟨dv, pv⟩ := ihv hpv d hn hφ hrv hv2
        obtain ⟨db, pb⟩ := ihb hpb (d + 1) (by omega) (fun fv => by simp [liftFree, hφ fv]) hrb hb2
        have hliftEq : (fun fv => (liftFreeN (d + 1) (freeMapOfList qs hlen) fv).map (fun v => (⟨v.val, by omega⟩ : Var (n + 1)))) =
            liftFree (fun fv => (liftFreeN d (freeMapOfList qs hlen) fv).map (fun v => (⟨v.val, by omega⟩ : Var n))) := by
          funext fv; simp only [liftFreeN, liftFree, Option.map_map]
          cases liftFreeN d (freeMapOfList qs hlen) fv <;> rfl
        rw [hliftEq] at db
        exact ⟨.letE hc2 dt dv db, .letE hc2 pt pv pb⟩
      | _ => simp_all
    | _ => simp_all
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty hok hgp ihs =>
    intro hpt d hn hφ r e2 hr he2
    cases hr with
    | proj hc' hrs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨hps, hptok⟩ := exprProjTeleOK_proj_inv hc hres hco hdec hpt
      simp only [RawTerm.substBlock] at he2
      cases he2 with | proj hc2 hs2 =>
      obtain ⟨ds, ps'⟩ := ihs hps d hn hφ hrs hs2
      exact ⟨.proj hc2 hres hco hdec huniq hlt hfi ds hsty hok hgp,
        .proj hc2 hres hco hdec huniq hlt hfi ps' hptok⟩
    | _ => simp_all

theorem exprDenotes_substBlock_free {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {k : Nat} {Γ : Metalean.Ctx ζ ps.length 0 k}
    {qs : List (U32 × RawTerm)} (hlen : qs.length = k)
    (hpw : qs.Pairwise (fun a b => a.1.val < b.1.val))
    {e e2 : U32} {r : RawTerm} {e' : Expr ζ ps.length k}
    (hd : ExprDenotes E K B nodes levels ps hnodup (varTele Γ) (fun _ => none) e e')
    (hp : ExprProjTeleOK E B nodes e e')
    (hr : RawTermDenotes nodes e r)
    (he2 : RawTermDenotes nodes e2 (r.substBlock (qs.map (fun q => RawTerm.free q.1)) 0)) :
    ExprDenotes E K B nodes levels ps hnodup (varTele Γ) (freeMapOfList qs hlen) e2 e' ∧
    ExprProjTeleOK E B nodes e2 e' := by
  have hres := exprDenotes_substBlock_free_aux hlen hpw hd hp 0 (by omega) (fun _ => rfl) hr he2
  have hφEq : (fun fv => (liftFreeN 0 (freeMapOfList qs hlen) fv).map (fun v => (⟨v.val, by omega⟩ : Var k))) =
      freeMapOfList qs hlen := by
    funext fv; simp only [liftFreeN]
    cases freeMapOfList qs hlen fv <;> rfl
  rwa [hφEq] at hres

/-- **Soundness of `ExposeStep` (β, ζ, δ) in `Metalean`:** every head contraction (`expose_head`)
on a well-typed term with `r1.maxBound = 0` yields a definitionally equal type `e2'` denoting `e2`
(with `ExprProjTeleOK` and `r2.maxBound = 0`), using `RowReadsAsC` for safe definitions on δ. -/
theorem exposeStep_defeq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {rows : U32 → Option env.Decl} {ps : List U32} {hnodup : ps.Nodup}
    (hDefSound : ∀ n d value hints occ, rows n = some d → d.kind = .Definition value hints →
      d.unsafe_ = false → d.«partial» = false → B.resolve n = some occ →
      RowReadsAsC (LogicalWorld.mk ζ E hE pre B nodes levels ps hnodup false false) (declInfo d) occ)
    {e1 e2 : U32} {r1 r2 : RawTerm}
    (hR1 : RawTermDenotes nodes e1 r1)
    (hR2 : RawTermDenotes nodes e2 r2)
    (hmb1 : r1.maxBound = 0)
    (hexp : ExposeStep nodes levels rows r1 r2) :
    ∀ {m : Nat} (Γm : Metalean.Ctx ζ ps.length 0 m) (φm : U32 → Option (Var m))
      (e1' : Expr ζ ps.length m) (u1 : Level ps.length),
      (E[Γm] ⊢ ok) →
      ExprDenotes E .all B nodes levels ps hnodup (varTele Γm) φm e1 e1' →
      ExprProjTeleOK E B nodes e1 e1' →
      (E[Γm] ⊢ e1' : .sort u1) →
      ∃ (e2' : Expr ζ ps.length m) (u2 : Level ps.length),
        r2.maxBound = 0 ∧
        ExprDenotes E .all B nodes levels ps hnodup (varTele Γm) φm e2 e2' ∧
        ExprProjTeleOK E B nodes e2 e2' ∧
        (E[Γm] ⊢ e2' : .sort u2) ∧
        (E[Γm] ⊢ e1' ≡ e2' typ) := by
  intro m Γm φm e1' u1 hΓ hD1 hP1 hTy1
  obtain ⟨hmbHead, hmbArgs⟩ := rawTerm_spine_maxBound r1 hmb1
  rcases hexp with ⟨rty, rb, ra, rest, hsp, rfl⟩ | ⟨rty, rv, rb, hsp, rfl⟩ |
    ⟨cname, us, d, value, hints, vals, V, V', hsp, hrow, hkind, huns, hpart, _, hlen, hrV, hmapV, rfl⟩
  · -- β contraction
    rw [hsp] at hmbHead hmbArgs
    simp only [RawTerm.maxBound, Nat.max_eq_zero_iff] at hmbHead
    have hmbA : ra.maxBound = 0 := hmbArgs ra List.mem_cons_self
    have hmbB1 : rb.maxBound ≤ 1 := by omega
    have hmbSub : (rb.substOne ra 0).maxBound = 0 := rawTerm_substOne_zero_maxBound hmbA hmbB1
    have hmb2 : (rest.foldl .app (rb.substOne ra 0)).maxBound = 0 :=
      rawTerm_foldl_app_maxBound rest _ hmbSub (fun x hx => hmbArgs x (List.mem_cons_of_mem _ hx))
    obtain ⟨eH, h', argHs, args', he1Eq, hrH, hdH, hpH, hfr, hfd, hfp⟩ :=
      exprDenotes_spine_decomp r1 hR1 hD1 hP1
    rw [hsp] at hrH hfr
    cases hfr with | cons hra' hfrRest =>
    cases hfd with | cons hda' hfdRest =>
    cases hfp with | cons hpa' hfpRest =>
    rename_i h_a restHs a' rest'
    cases hrH with | lam hcLam hrTy hrB =>
    cases hdH with
    | lam hcLam' hdTy hdB =>
      rw [hcLam] at hcLam'; cases hcLam'
      cases hpH with
      | lam hcLamP hpTy hpB =>
        rw [hcLam] at hcLamP; cases hcLamP
        rename_i e_ty e_b ty' b'
        rw [he1Eq] at hTy1
        simp only [List.foldl_cons] at hTy1
        obtain ⟨T_app, hAppTy⟩ := foldl_app_head_ty rest' hTy1
        obtain ⟨D0, B0, hLamTy, haTy, _⟩ := Defeq.app_inv hAppTy
        obtain ⟨B1, hbTy, hPiEq⟩ := Defeq.lam_inv hLamTy hΓ
        obtain ⟨uPi, hPiSort⟩ := hPiEq.right
        obtain ⟨⟨uTy, hTySort⟩, _⟩ := Defeq.forallE_inv hPiSort
        have hokSnoc : E[Γm.snoc ty'] ⊢ ok := hΓ.snoc ⟨uTy, hTySort⟩
        have hEqDom : E[Γm] ⊢ D0 ≡ ty' typ := (TypeEq.forallE_inj hE hΓ hPiEq).1
        have haTy' : E[Γm] ⊢ a' : ty' := TypeEq.conv hEqDom haTy
        obtain ⟨uB1, hB1Sort⟩ := hbTy.regular
        have hσWF : E[Γm] ⊢ Subst.extend Subst.id a' ⊣ Γm.snoc ty' := SubstWF.inst hΓ haTy'
        have hB1Inst : E[Γm] ⊢ B1.inst a' : .sort uB1 := by
          simpa [Expr.inst] using hB1Sort.substitution hσWF
        have hbInst : E[Γm] ⊢ b'.inst a' : B1.inst a' := by
          simpa [Expr.inst] using hbTy.substitution hσWF
        have hBeta : E[Γm] ⊢ .app (.lam ty' b') a' ≡ b'.inst a' : B1.inst a' :=
          Defeq.beta hTySort hB1Sort hbTy haTy' hB1Inst hbInst
        have hSpineEq : E[Γm] ⊢ rest'.foldl .app (.app (.lam ty' b') a') ≡
            rest'.foldl .app (b'.inst a') : .sort u1 :=
          foldl_app_defeq hE hΓ rest' hBeta hTy1
        have hSubDen : ∀ u, RawTermDenotes nodes u (rb.substOne ra 0) →
            ExprDenotes E .all B nodes levels ps hnodup (varTele Γm) φm u (b'.inst a') ∧
            ExprProjTeleOK E B nodes u (b'.inst a') := fun u hu => by
          have hComm : ∀ v : Var (m + 1),
              ((Subst.extend Subst.id a') v).subst (varTele Γm).letSubst =
              (((varTele Γm).snocVar ty').letSubst v).subst (Subst.extend Subst.id a') := fun v => by
            rw [varTele_letSubst, LocalContext.letSubst, varTele_letSubst, Expr.subst_id]
            cases v using Fin.lastCases <;> simp [Subst.lift, Subst.id]
          have hσWFT : E[(varTele Γm).toCtx] ⊢ Subst.extend Subst.id a' ⊣ ((varTele Γm).snocVar ty').toCtx := by
            simpa [varTele_toCtx, LocalContext.toCtx, varTele_letSubst, Expr.subst_id] using hσWF
          have hres := exprDenotes_substOne_raw_aux hra' hmbA hdB hpB (varTele Γm) φm
            (Subst.extend Subst.id a') (Subst.extend Subst.id a') a' 0 rb u rfl (Nat.zero_le _)
            hrB hmbB1 hu hda' hpa' ⟨ty', by simpa [varTele_toCtx, varTele_letSubst, Expr.subst_id] using haTy'⟩
            (fun _ hi => absurd hi (Nat.not_lt_zero _))
            (by
              have hLast : (⟨m + 1 - 1 - 0, by omega⟩ : Var (m + 1)) = Fin.last m :=
                Fin.ext (by simp [Fin.last])
              rw [hLast, Subst.extend_last])
            (fun fv v hv => by
              simp only [liftFree, Option.map_eq_some_iff] at hv
              obtain ⟨v₀, hv₀, rfl⟩ := hv
              exact ⟨v₀, hv₀, by simp [Subst.extend_castSucc, Subst.id]⟩)
            hComm hσWFT (by simpa [LocalContext.toCtx, varTele_toCtx, varTele_letSubst, Expr.subst_id] using hokSnoc)
            (by simpa [varTele_toCtx] using hΓ)
            ⟨B1, by simpa [LocalContext.toCtx, varTele_toCtx, LocalContext.letSubst, varTele_letSubst, Expr.subst_id] using hbTy⟩
          simpa [Expr.inst] using hres
        have hRestDen := forall₂_rawTerm_denotes hfrRest hfdRest hfpRest
        obtain ⟨hD2, hP2⟩ := exprDenotes_foldl_app_of_raw hRestDen hSubDen hR2
        refine ⟨rest'.foldl .app (b'.inst a'), u1, hmb2, hD2, hP2, hSpineEq.right, ?_⟩
        rw [he1Eq]; exact Relation.TransGen.single ⟨u1, hSpineEq⟩
      | _ => simp_all only [Option.some.injEq, reduceCtorEq]
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  · -- ζ contraction
    rw [hsp] at hmbHead
    simp only [RawTerm.maxBound, Nat.max_eq_zero_iff] at hmbHead
    have hmbV : rv.maxBound = 0 := hmbHead.2.1
    have hmbB1 : rb.maxBound ≤ 1 := by omega
    have hmbSub : (rb.substOne rv 0).maxBound = 0 := rawTerm_substOne_zero_maxBound hmbV hmbB1
    have hmb2 : ((RawTerm.spine r1).2.foldl .app (rb.substOne rv 0)).maxBound = 0 :=
      rawTerm_foldl_app_maxBound (RawTerm.spine r1).2 _ hmbSub hmbArgs
    obtain ⟨eH, h', argHs, args', he1Eq, hrH, hdH, hpH, hfr, hfd, hfp⟩ :=
      exprDenotes_spine_decomp r1 hR1 hD1 hP1
    rw [hsp] at hrH
    cases hrH with | letE hcLet hrTy hrV hrB =>
    cases hdH with
    | letE hcLet' hdTy hdV hdB =>
      rw [hcLet] at hcLet'; cases hcLet'
      cases hpH with
      | letE hcLetP hpTy hpV hpB =>
        rw [hcLet] at hcLetP; cases hcLetP
        rename_i e_ty e_v e_b ty' v' b'
        rw [he1Eq] at hTy1
        obtain ⟨T_let, hLetTy⟩ := foldl_app_head_ty args' hTy1
        obtain ⟨r0, ⟨uT, hTSort⟩, hvTy, hbInst, _⟩ := Defeq.letE_inv hLetTy hΓ
        obtain ⟨ur0, hr0Sort⟩ := hbInst.regular
        have hZeta : E[Γm] ⊢ .letE ty' v' b' ≡ b'.inst v' : r0 :=
          Defeq.zeta hTSort hvTy hr0Sort hbInst
        have hSpineEq : E[Γm] ⊢ args'.foldl .app (.letE ty' v' b') ≡
            args'.foldl .app (b'.inst v') : .sort u1 :=
          foldl_app_defeq hE hΓ args' hZeta hTy1
        have hSubDen : ∀ u, RawTermDenotes nodes u (rb.substOne rv 0) →
            ExprDenotes E .all B nodes levels ps hnodup (varTele Γm) φm u (b'.inst v') ∧
            ExprProjTeleOK E B nodes u (b'.inst v') := fun u hu => by
          have hComm : ∀ v : Var (m + 1),
              ((Subst.extend Subst.id v') v).subst (varTele Γm).letSubst =
              (((varTele Γm).snocLet ty' v').letSubst v).subst Subst.id := fun v => by
            rw [varTele_letSubst, LocalContext.letSubst, varTele_letSubst, Expr.subst_id, Expr.subst_id, Expr.subst_id]
          have hσWFT : E[(varTele Γm).toCtx] ⊢ Subst.id ⊣ ((varTele Γm).snocLet ty' v').toCtx := by
            simpa [varTele_toCtx, LocalContext.toCtx] using SubstWF.id hΓ
          have hbLetTy : E[((varTele Γm).snocLet ty' v').toCtx] ⊢
              b'.subst ((varTele Γm).snocLet ty' v').letSubst : r0 := by
            simpa [LocalContext.toCtx, varTele_toCtx, LocalContext.letSubst, varTele_letSubst, Expr.subst_id, Expr.inst] using hbInst
          have hres := exprDenotes_substOne_raw_aux hrV hmbV hdB hpB (varTele Γm) φm
            (Subst.extend Subst.id v') Subst.id v' 0 rb u rfl (Nat.zero_le _)
            hrB hmbB1 hu hdV hpV ⟨ty', by simpa [varTele_toCtx, varTele_letSubst, Expr.subst_id] using hvTy⟩
            (fun _ hi => absurd hi (Nat.not_lt_zero _))
            (by
              have hLast : (⟨m + 1 - 1 - 0, by omega⟩ : Var (m + 1)) = Fin.last m :=
                Fin.ext (by simp [Fin.last])
              rw [hLast, Subst.extend_last])
            (fun fv v hv => by
              simp only [liftFree, Option.map_eq_some_iff] at hv
              obtain ⟨v₀, hv₀, rfl⟩ := hv
              exact ⟨v₀, hv₀, by simp [Subst.extend_castSucc, Subst.id]⟩)
            hComm hσWFT (by simpa [LocalContext.toCtx, varTele_toCtx] using hΓ)
            (by simpa [varTele_toCtx] using hΓ) ⟨r0, hbLetTy⟩
          simpa [Expr.inst] using hres
        have hRestDen := forall₂_rawTerm_denotes hfr hfd hfp
        obtain ⟨hD2, hP2⟩ := exprDenotes_foldl_app_of_raw hRestDen hSubDen hR2
        refine ⟨args'.foldl .app (b'.inst v'), u1, hmb2, hD2, hP2, hSpineEq.right, ?_⟩
        rw [he1Eq]; exact Relation.TransGen.single ⟨u1, hSpineEq⟩
      | _ => simp_all only [Option.some.injEq, reduceCtorEq]
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]
  · -- δ contraction
    obtain ⟨eH, h', argHs, args', he1Eq, hrH, hdH, hpH, hfr, hfd, hfp⟩ :=
      exprDenotes_spine_decomp r1 hR1 hD1 hP1
    rw [hsp] at hrH
    obtain ⟨usNode, hcConst, husEq⟩ := rtd_const_inv hrH
    cases hdH with
    | @const _ _ _ _ _ _ usNode' ls occ rc t hcConst' hres hco hls hdt =>
      rw [hcConst] at hcConst'; cases hcConst'
      obtain ⟨rc₀, hnd_d, ty₀, u_ty, hco₀, _, _, _, _, hDefC, _, _, _⟩ :=
        hDefSound cname d value hints occ hrow hkind huns hpart hres
      rw [hco] at hco₀; cases hco₀
      have hSafeD : (declInfo d).Safe := ⟨huns, hpart⟩
      obtain ⟨v₀, hvD, hvP, hvTy, hvEq⟩ := hDefC value hints (by simpa [declInfo] using hkind) hSafeD
      dsimp only [declInfo] at hnd_d ty₀ u_ty v₀ hvD hvP hvTy hvEq
      have hmbV : V.maxBound = 0 := Nat.eq_zero_of_le_zero (exprDenotes_maxBound_le hvD hrV)
      have hmbV' : V'.maxBound = 0 := by rw [rawLvlMap_maxBound hmapV, hmbV]
      have hmb2 : ((RawTerm.spine r1).2.foldl .app V').maxBound = 0 :=
        rawTerm_foldl_app_maxBound (RawTerm.spine r1).2 V' hmbV' hmbArgs
      rw [husEq] at hls
      have hlsLen : ls.length = d.params.val.length := by
        rw [← hls.length_eq, ← hlen]
      let lsFun : Param d.params.val.length → Level ps.length :=
        fun i => ls[i.val]'(by have := i.isLt; omega)
      have hus : ∀ (i : Fin d.params.val.length) (hi : i.val < us.length),
          UnivDenotes levels ps hnodup (us[i.val]'hi) (lsFun i) := by
        intro i hi
        have hg := hls.get (i := i.val) hi (by have := i.isLt; omega)
        simpa [List.get_eq_getElem, lsFun] using hg
      have hV_lvls : V.LevelsOK (fun l => ∃ u, UnivDenotes levels d.params.val hnd_d l u) :=
        exprDenotes_levelsOK hvD hrV
      have hV'_lvls : V'.LevelsOK (fun l => ∃ u, UnivDenotes levels ps hnodup l u) :=
        RawLvlMap.levelsOK_inst (fun _ _ h => h.2) hus hmapV hV_lvls
      have hDefEq0 : E[.nil] ⊢ t ≡ v₀{lsFun} : ty₀{lsFun} := hvEq ls hlsLen t hdt
      have hDefEqΓ : E[Γm] ⊢ t.wkClosed ≡ (v₀{lsFun}).wkClosed : (ty₀{lsFun}).wkClosed :=
        hDefEq0.wkClosed
      rw [he1Eq] at hTy1
      have hSpineEq : E[Γm] ⊢ args'.foldl .app t.wkClosed ≡
          args'.foldl .app (v₀{lsFun}).wkClosed : .sort u1 :=
        foldl_app_defeq hE hΓ args' hDefEqΓ hTy1
      have hV'Den : ∀ u, RawTermDenotes nodes u V' →
          ExprDenotes E .all B nodes levels ps hnodup (varTele Γm) φm u (v₀{lsFun}).wkClosed ∧
          ExprProjTeleOK E B nodes u (v₀{lsFun}).wkClosed := fun u hu => by
        have hD0 : ExprDenotes E .all B nodes levels ps hnodup .nil (fun _ => none) u v₀{lsFun} :=
          exprDenotes_rename lsFun (R := fun l' l => LevelMapped levels d.params.val us vals l l')
            (fun l' l u₂ hM hu₂ _ => hM.2.apply hus hu₂) hvD u V' V hu hrV (rawLvlMap_symm hmapV) hV'_lvls
        have hP0 : ExprProjTeleOK E B nodes u v₀{lsFun} :=
          ExprProjTeleOK.instL lsFun (exprProjTeleOK_rename hvP u V' V hu hrV (rawLvlMap_symm hmapV))
        exact exprDenotes_wkClosed Γm φm hu hD0 hP0 ⟨ty₀{lsFun}, hDefEq0.right⟩
      have hRestDen := forall₂_rawTerm_denotes hfr hfd hfp
      obtain ⟨hD2, hP2⟩ := exprDenotes_foldl_app_of_raw hRestDen hV'Den hR2
      refine ⟨args'.foldl .app (v₀{lsFun}).wkClosed, u1, hmb2, hD2, hP2, hSpineEq.right, ?_⟩
      rw [he1Eq]; exact Relation.TransGen.single ⟨u1, hSpineEq⟩
    | _ => simp_all only [Option.some.injEq, reduceCtorEq]

/-! ### 3b. Constructor & Positivity Telescope Bridges (`PosWalk` / `CtorTele` → `TeleWF`) -/

/-- The subterm a gadget stripping keeps has a handle under any handle of the stripped term. -/
theorem unannotates_handle {un bin : List (Option U32)} {nodes : Nat → Option expr_ast.Node} {r r' : RawTerm}
    (hU : Unannotates un bin r r') : ∀ {h : U32}, RawTermDenotes nodes h r → ∃ h', RawTermDenotes nodes h' r' := by
  induction hU with
  | done _ _ => exact fun hr => ⟨_, hr⟩
  | unary _ _ ih =>
    intro h hr
    cases hr with
    | app _ _ ha => exact ih ha
  | binary _ _ ih =>
    intro h hr
    cases hr with
    | app _ hf _ =>
      cases hf with
      | app _ _ hx => exact ih hx

/-- Locals whose types read, one after another, as the entries of a target telescope `X` over `P`: each local's type
reads over `P` extended by the entries before it, its earlier locals read as their variables, as a type convertible
to the next entry. -/
inductive LocalsRead (L : LogicalWorld) :
    {n : Nat} → (U32 → Option (Var n)) → Metalean.Ctx L.ζ L.ps.length 0 n → List (U32 × RawTerm) →
    {m : Nat} → Metalean.Ctx L.ζ L.ps.length n m → Prop where
  | nil {n : Nat} {φ : U32 → Option (Var n)} {P : Metalean.Ctx L.ζ L.ps.length 0 n} : LocalsRead L φ P List.nil .nil
  | cons {n : Nat} {φ : U32 → Option (Var n)} {P : Metalean.Ctx L.ζ L.ps.length 0 n} {q : U32 × RawTerm}
      {rest : List (U32 × RawTerm)} {A : Expr L.ζ L.ps.length n} {m : Nat}
      {X' : Metalean.Ctx L.ζ L.ps.length (n + 1) m}
      (hty : ∃ (h : U32) (A' : Expr L.ζ L.ps.length n), RawTermDenotes L.nodes h q.2 ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup (varTele P) φ h A' ∧
        ExprProjTeleOK L.E L.B L.nodes h A' ∧ L.E[P] ⊢ A' ≡ A typ)
      (hfr : φ q.1 = none) (hrest : LocalsRead L (extendFree φ q.1) (P.snoc A) rest X') :
      LocalsRead L φ P (q :: rest) ((Tele.nil.snoc A) ++ X')

theorem exprDenotes_pi_inv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e dom cod : U32} {t : Expr ζ ps.length n}
    (hNode : nodes e.val = some (.Pi dom cod))
    (h : ExprDenotes E .all B nodes srcLevels ps hnd Ξ φ e t) :
    ∃ (d' : Expr ζ ps.length n) (b' : Expr ζ ps.length (n + 1)),
      t = .forallE d' b' ∧
      ExprDenotes E .all B nodes srcLevels ps hnd Ξ φ dom d' ∧
      ExprDenotes E .all B nodes srcLevels ps hnd (Ξ.snocVar d') (Leap.EndStatement.liftFree φ) cod b' := by
  cases h with
  | pi h1 hd hb => rw [hNode] at h1; cases h1; exact ⟨_, _, rfl, hd, hb⟩
  | _ => simp_all

private abbrev PosWalkRead {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (t : term.Terms)
    (rows : U32 → Option env.Decl) (Avoid Indep : RawTerm → Prop)
    {ps : List U32} (hnodup : ps.Nodup)
    (e : U32) (raw : RawTerm) (qs : List (U32 × RawTerm)) (ef : U32) (raw' : RawTerm) : Prop :=
  ∀ {n : Nat} (Γ : Metalean.Ctx ζ ps.length 0 n) (φ : U32 → Option (Var n))
    (e' : Expr ζ ps.length n) (u : Level ps.length),
    raw.maxBound = 0 →
    (E[Γ] ⊢ ok) →
    ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele Γ) φ e e' →
    ExprProjTeleOK E B (termCell t.scope) e e' →
    (E[Γ] ⊢ e' : .sort u) →
    (∀ (k : Nat) (hk : k < qs.length),
      φ (qs[k]'hk).1 = none ∧
      ∀ (j : Nat) (hj : j < k), (qs[j]'(Nat.lt_trans hj hk)).1 ≠ (qs[k]'hk).1) →
    ∃ (doms : List U32) (hdoms : doms.length = qs.length)
      (rAs : List RawTerm) (hrAs : rAs.length = qs.length)
      (Δ_rec : Metalean.Ctx ζ ps.length n (n + qs.length))
      (φF : U32 → Option (Var (n + qs.length)))
      (ef' : Expr ζ ps.length (n + qs.length)) (uf : Level ps.length),
      TeleWF E (fun _ => True) Γ Δ_rec ∧
      (∀ (k : Nat) (hk : k < qs.length),
        φF (qs[k]'hk).1 = some ⟨n + k, by omega⟩) ∧
      (∀ (fv : U32),
        (∀ (k : Nat) (hk : k < qs.length), (qs[k]'hk).1 ≠ fv) →
        φF fv = liftFreeN qs.length φ fv) ∧
      (∀ (k : Nat) (hk : k < qs.length),
        let Δ_pre : Metalean.Ctx ζ ps.length 0 (n + k) :=
          (splitTele0 (p := n + k) (q := qs.length - k) ((Γ ++ Δ_rec).castEnd (by omega))).1
        RawTermDenotes (termCell t.scope) (doms[k]'(by omega)) (rAs[k]'(by omega)) ∧
        Avoid (rAs[k]'(by omega)) ∧
        Indep (rAs[k]'(by omega)) ∧
        (∃ g, GadgetsOK t rows g ∧ Unannotates g.unary.val g.binary.val (rAs[k]'(by omega)) (qs[k]'hk).2) ∧
        ∃ (φ_k : U32 → Option (Var (n + k))),
          (∀ (j : Nat) (hj : j < k), φ_k (qs[j]'(Nat.lt_trans hj hk)).1 = some ⟨n + j, by omega⟩) ∧
          (∀ (fv : U32),
            (∀ (j : Nat) (hj : j < k), (qs[j]'(Nat.lt_trans hj hk)).1 ≠ fv) →
            φ_k fv = liftFreeN k φ fv) ∧
          ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele Δ_pre) φ_k
            (doms[k]'(by omega)) (Metalean.Ctx.entry (Γ ++ Δ_rec) (Nat.zero_le (n + k)) (by omega)) ∧
          ExprProjTeleOK E B (termCell t.scope) (doms[k]'(by omega))
            (Metalean.Ctx.entry (Γ ++ Δ_rec) (Nat.zero_le (n + k)) (by omega))) ∧
      RawTermDenotes (termCell t.scope) ef raw' ∧
      ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele (Γ ++ Δ_rec)) φF ef ef' ∧
      ExprProjTeleOK E B (termCell t.scope) ef ef' ∧
      (E[Γ ++ Δ_rec] ⊢ ef' : .sort uf) ∧
      (E[Γ] ⊢ e' ≡ Δ_rec.pi ef' typ) ∧
      LocalsRead (LogicalWorld.mk ζ E hE pre B (termCell t.scope) (arenaCell t.u.levels) ps hnodup false false) φ Γ qs Δ_rec

private theorem posWalk_read_peel {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {t : term.Terms} {rows : U32 → Option env.Decl} {Avoid Indep : RawTerm → Prop}
    {ps : List U32} {hnodup : ps.Nodup}
    (hGS : ∀ g, GadgetsOK t rows g → GadgetsSound
      (LogicalWorld.mk ζ E hE pre B (termCell t.scope) (arenaCell t.u.levels) ps hnodup false false)
      g.unary.val g.binary.val)
    {e a b e_open ef : U32} {rA rA1 rB rEnd : RawTerm} {xi : U32} {qs' : List (U32 × RawTerm)}
    (hc : termCell t.scope e.val = some (.Pi a b))
    (hRA : RawTermDenotes (termCell t.scope) a rA)
    (hRB : RawTermDenotes (termCell t.scope) b rB)
    (hRopen : RawTermDenotes (termCell t.scope) e_open (rB.substOne (.free xi) 0))
    (hAv : Avoid rA) (hInd : Indep rA)
    (hg : ∃ g, GadgetsOK t rows g ∧ Unannotates g.unary.val g.binary.val rA rA1)
    (ih : PosWalkRead hE B t rows Avoid Indep hnodup e_open (rB.substOne (.free xi) 0) qs' ef rEnd) :
    PosWalkRead hE B t rows Avoid Indep hnodup e (.pi rA rB) ((xi, rA1) :: qs') ef rEnd := by
  intro n Γ φ e' u hmb hΓ hD hP hTy hfresh
  simp only [RawTerm.maxBound, Nat.max_eq_zero_iff] at hmb
  have hmbB : rB.maxBound ≤ 1 := by omega
  have hmbOpen : (rB.substOne (.free xi) 0).maxBound = 0 :=
    rawTerm_substOne_zero_maxBound rfl hmbB
  have hUn : ∃ g, GadgetsOK t rows g ∧ Unannotates g.unary.val g.binary.val rA rA1 := hg
  obtain ⟨A, B', rfl, hAD, hBD⟩ := exprDenotes_pi_inv hc hD
  obtain ⟨hAP, hBP⟩ := exprProjTeleOK_pi_inv hc hP
  obtain ⟨⟨uA, hA⟩, ⟨uB, hB⟩⟩ := Defeq.forallE_inv hTy
  have hΓA : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨uA, hA⟩
  obtain ⟨hxiFresh, _⟩ := hfresh 0 (Nat.zero_lt_succ _)
  simp only [List.getElem_cons_zero] at hxiFresh
  obtain ⟨hOpenD, hOpenP⟩ :=
    exprDenotes_substOne_free hxiFresh hBD hBP hRB hmbB hRopen
  have hxiNotInRest : ∀ (k : Nat) (hk : k < qs'.length), (qs'[k]'hk).1 ≠ xi := by
    intro k hk
    obtain ⟨_, hdisjk⟩ := hfresh (k + 1) (Nat.succ_lt_succ hk)
    have h0 := hdisjk 0 (Nat.zero_lt_succ k)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
    exact Ne.symm h0
  have hfreshRest : ∀ (k : Nat) (hk : k < qs'.length),
      extendFree φ xi (qs'[k]'hk).1 = none ∧
      ∀ (j : Nat) (hj : j < k), (qs'[j]'(Nat.lt_trans hj hk)).1 ≠ (qs'[k]'hk).1 := by
    intro k hk
    obtain ⟨hφk, hdisjk⟩ := hfresh (k + 1) (Nat.succ_lt_succ hk)
    simp only [List.getElem_cons_succ] at hφk
    have hne0 := hxiNotInRest k hk
    refine ⟨?_, fun j hj => by
      have hj' := hdisjk (j + 1) (Nat.succ_lt_succ hj)
      simpa only [List.getElem_cons_succ] using hj'⟩
    simp [extendFree, hne0, liftFree, hφk]
  obtain ⟨doms', hdoms', rAs', hrAs', Δ_rest, φF, ef', uf, hWFrest, hMapRest, hOutRest, hBindRest,
      hRf, hDf, hPf, hTyf, hEqRest, hLRrest⟩ :=
    ih (Γ.snoc A) (extendFree φ xi) B' uB hmbOpen hΓA
      (by simpa [varTele] using hOpenD) hOpenP hB hfreshRest
  have hHead : ∃ (h : U32) (A' : Expr ζ ps.length n), RawTermDenotes (termCell t.scope) h rA1 ∧
      ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele Γ) φ h A' ∧
      ExprProjTeleOK E B (termCell t.scope) h A' ∧ E[Γ] ⊢ A' ≡ A typ := by
    obtain ⟨g, hOK, hU⟩ := hUn
    obtain ⟨h', hh'⟩ := unannotates_handle hU hRA
    obtain ⟨A', hA'D, hA'P, hAA'⟩ := unannotates_defeq (L := (LogicalWorld.mk ζ E hE pre B (termCell t.scope) (arenaCell t.u.levels) ps hnodup false false)) (hGS g hOK) hΓ
      (Ξ := varTele Γ) (φ := φ) (sub := Subst.id) hU hRA hh' hAD hAP (by rw [Expr.subst_id]; exact hA)
    rw [Expr.subst_id, Expr.subst_id] at hAA'
    exact ⟨h', A', hh', hA'D, hA'P, (TypeEq.ofDefEq hAA').symm⟩
  let Δ_pre : Metalean.Ctx ζ ps.length n (n + 1 + qs'.length) :=
    ((.nil : Metalean.Ctx ζ ps.length n n).snoc A) ++ Δ_rest
  have hWFpre : TeleWF E (fun _ => True) Γ Δ_pre := teleWF_cons trivial hA hWFrest
  have hAppPre : Γ ++ Δ_pre = Γ.snoc A ++ Δ_rest := by
    dsimp only [Δ_pre]; rw [← Tele.append_assoc]; rfl
  have hPiPre : E[Γ] ⊢ .forallE A B' ≡ Δ_pre.pi ef' typ := by
    rw [ctx_pi_cons]; exact TypeEq.forallE_cod hA hEqRest
  have hMapPre : ∀ (k : Nat) (hk : k < ((xi, rA1) :: qs').length),
      φF (((xi, rA1) :: qs')[k]'hk).1 = some ⟨n + k, by simp at hk; omega⟩ := by
    intro k hk
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [hOutRest xi hxiNotInRest]
      have h1 : extendFree φ xi xi = some ⟨n, Nat.lt_succ_self n⟩ := by simp [extendFree]
      rw [liftFreeN_apply, h1]
      exact congrArg some (Fin.ext (by dsimp))
    | succ k' =>
      have hk' : k' < qs'.length := by simp at hk; omega
      simp only [List.getElem_cons_succ]
      rw [hMapRest k' hk']
      exact congrArg some (Fin.ext (by dsimp; omega))
  have hOutPre : ∀ (fv : U32),
      (∀ (k : Nat) (hk : k < ((xi, rA1) :: qs').length), (((xi, rA1) :: qs')[k]'hk).1 ≠ fv) →
      φF fv = (liftFreeN (((xi, rA1) :: qs').length) φ fv).map (fun v => v.cast (by simp; omega)) := by
    intro fv hnot
    have hne : fv ≠ xi := Ne.symm (hnot 0 (Nat.zero_lt_succ _))
    have hnot' : ∀ k (hk : k < qs'.length), (qs'[k]'hk).1 ≠ fv :=
      fun k hk => hnot (k + 1) (Nat.succ_lt_succ hk)
    rw [hOutRest fv hnot', liftFreeN_extendFree_ne hne]
    rfl
  have hBindPre : ∀ (k : Nat) (hk : k < ((xi, rA1) :: qs').length),
      let Δ_k : Metalean.Ctx ζ ps.length 0 (n + k) :=
        (splitTele0 (p := n + k) (q := ((xi, rA1) :: qs').length - k)
          ((Γ ++ Δ_pre).castEnd (by simp at hk ⊢; omega))).1
      RawTermDenotes (termCell t.scope) ((a :: doms')[k]'(by simp at hk ⊢; omega))
        ((rA :: rAs')[k]'(by simp at hk ⊢; omega)) ∧
      Avoid ((rA :: rAs')[k]'(by simp at hk ⊢; omega)) ∧
      Indep ((rA :: rAs')[k]'(by simp at hk ⊢; omega)) ∧
      (∃ g, GadgetsOK t rows g ∧ Unannotates g.unary.val g.binary.val
        ((rA :: rAs')[k]'(by simp at hk ⊢; omega)) (((xi, rA1) :: qs')[k]'hk).2) ∧
      ∃ (φ_k : U32 → Option (Var (n + k))),
        (∀ (j : Nat) (hj : j < k),
          φ_k (((xi, rA1) :: qs')[j]'(Nat.lt_trans hj hk)).1 = some ⟨n + j, by omega⟩) ∧
        (∀ (fv : U32),
          (∀ (j : Nat) (hj : j < k), (((xi, rA1) :: qs')[j]'(Nat.lt_trans hj hk)).1 ≠ fv) →
          φ_k fv = liftFreeN k φ fv) ∧
        ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele Δ_k) φ_k
          ((a :: doms')[k]'(by simp at hk ⊢; omega))
          (Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le (n + k)) (by simp at hk; omega)) ∧
        ExprProjTeleOK E B (termCell t.scope) ((a :: doms')[k]'(by simp at hk ⊢; omega))
          (Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le (n + k)) (by simp at hk; omega)) := by
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      have hΔ0 : (splitTele0 (p := n) (q := ((xi, rA1) :: qs').length - 0)
          ((Γ ++ Δ_pre).castEnd (by simp; omega))).1 = Γ := by
        dsimp only [splitTele0]
        rw [splitTele0Aux_fst_castEnd]
        exact splitTele0Aux_fst_append_left Γ (by simp; omega) Δ_pre
      have hEnt0 : Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le n) (by simp at hk; omega) = A := by
        rw [hAppPre, entry_append_left (Γ.snoc A) Δ_rest (Nat.lt_succ_self n)]
        exact Metalean.Ctx.entry_snoc_self Γ A (Nat.zero_le n) (Nat.lt_succ_self n)
      refine ⟨hRA, hAv, hInd, hUn, φ, fun _ hj => absurd hj (Nat.not_lt_zero _),
        fun _ _ => rfl, by rw [hΔ0, hEnt0]; exact hAD, by rw [hEnt0]; exact hAP⟩
    | succ k' =>
      have hk' : k' < qs'.length := by simp at hk; omega
      obtain ⟨hRk, hAvk, hIndk, hUnk, φ_k', hMk', hOk', hDk', hPk'⟩ := hBindRest k' hk'
      simp only [List.getElem_cons_succ]
      have hpk : n + 1 + k' = n + (k' + 1) := by omega
      have hTransfer : ∀ (p : Nat) (hp : n + 1 + k' = p) (hlt1 : p < n + 1 + qs'.length),
          let Δ_p : Metalean.Ctx ζ ps.length 0 p :=
            (splitTele0 (p := p) (q := ((xi, rA1) :: qs').length - (k' + 1))
              ((Γ ++ Δ_pre).castEnd (by simp; omega))).1
          ∃ (φ_k : U32 → Option (Var p)),
            (∀ (j : Nat) (hj : j < k' + 1),
              φ_k (((xi, rA1) :: qs')[j]'(Nat.lt_trans hj hk)).1 = some ⟨n + j, by omega⟩) ∧
            (∀ (fv : U32),
              (∀ (j : Nat) (hj : j < k' + 1), (((xi, rA1) :: qs')[j]'(Nat.lt_trans hj hk)).1 ≠ fv) →
              φ_k fv = (liftFreeN (k' + 1) φ fv).map (fun v => v.cast (by omega))) ∧
            ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele Δ_p) φ_k
              (doms'[k']'(by omega))
              (Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le p) hlt1) ∧
            ExprProjTeleOK E B (termCell t.scope) (doms'[k']'(by omega))
              (Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le p) hlt1) := by
        intro p hp hlt1; subst hp
        have hΔeq : (splitTele0 (p := n + 1 + k') (q := ((xi, rA1) :: qs').length - (k' + 1))
              ((Γ ++ Δ_pre).castEnd (by simp; omega))).1 =
            (splitTele0 (p := n + 1 + k') (q := qs'.length - k')
              ((Γ.snoc A ++ Δ_rest).castEnd (by omega))).1 := by
          rw [hAppPre]
          have hq : ((xi, rA1) :: qs').length - (k' + 1) = qs'.length - k' := by simp
          dsimp only [splitTele0]
          rw [splitTele0Aux_fst_castEnd, splitTele0Aux_fst_castEnd]
          have hAux : ∀ {q₁ q₂ : Nat} (hq : q₁ = q₂)
              (h1 : n + 1 + qs'.length = n + 1 + k' + q₁)
              (h2 : n + 1 + qs'.length = n + 1 + k' + q₂),
              (splitTele0Aux (p := n + 1 + k') (q := q₁) h1 (Γ.snoc A ++ Δ_rest)).1 =
              (splitTele0Aux (p := n + 1 + k') (q := q₂) h2 (Γ.snoc A ++ Δ_rest)).1 := by
            intro q₁ q₂ hq _ _; subst hq; rfl
          exact hAux hq (by omega) (by omega)
        have hEntEq : Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le (n + 1 + k')) hlt1 =
            Metalean.Ctx.entry (Γ.snoc A ++ Δ_rest) (Nat.zero_le (n + 1 + k')) hlt1 := by
          rw [hAppPre]
        refine ⟨φ_k', ?_, ?_, by rw [hΔeq, hEntEq]; exact hDk', by rw [hEntEq]; exact hPk'⟩
        · intro j hj
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero]
            have hnot : ∀ j' (hj' : j' < k'), (qs'[j']'(Nat.lt_trans hj' hk')).1 ≠ xi :=
              fun j' hj' => hxiNotInRest j' (Nat.lt_trans hj' hk')
            rw [hOk' xi hnot]
            have h1 : extendFree φ xi xi = some ⟨n, Nat.lt_succ_self n⟩ := by simp [extendFree]
            rw [liftFreeN_apply, h1]
            exact congrArg some (Fin.ext (by dsimp))
          | succ j' =>
            simp only [List.getElem_cons_succ]
            rw [hMk' j' (Nat.lt_of_succ_lt_succ hj)]
            exact congrArg some (Fin.ext (by dsimp; omega))
        · intro fv hnot
          have hne : fv ≠ xi := Ne.symm (hnot 0 (Nat.zero_lt_succ _))
          have hnot' : ∀ j' (hj' : j' < k'), (qs'[j']'(Nat.lt_trans hj' hk')).1 ≠ fv :=
            fun j' hj' => hnot (j' + 1) (Nat.succ_lt_succ hj')
          rw [hOk' fv hnot', liftFreeN_extendFree_ne hne]
      obtain ⟨φ_k, hMk, hOk, hDk, hPk⟩ := hTransfer (n + (k' + 1)) hpk (by simp at hk; omega)
      refine ⟨hRk, hAvk, hIndk, hUnk, φ_k, hMk, fun fv hnot => by simpa using hOk fv hnot, hDk, hPk⟩
  have hCast : ∀ (m : Nat) (hm : n + 1 + qs'.length = m) (hmlen : m = n + ((xi, rA1) :: qs').length),
      ∃ (doms : List U32) (hdoms : doms.length = ((xi, rA1) :: qs').length)
        (rAs : List RawTerm) (hrAs : rAs.length = ((xi, rA1) :: qs').length)
        (Δ_rec : Metalean.Ctx ζ ps.length n m)
        (φF : U32 → Option (Var m))
        (ef' : Expr ζ ps.length m) (uf : Level ps.length),
        TeleWF E (fun _ => True) Γ Δ_rec ∧
        (∀ (k : Nat) (hk : k < ((xi, rA1) :: qs').length),
          φF (((xi, rA1) :: qs')[k]'hk).1 = some ⟨n + k, by omega⟩) ∧
        (∀ (fv : U32),
          (∀ (k : Nat) (hk : k < ((xi, rA1) :: qs').length), (((xi, rA1) :: qs')[k]'hk).1 ≠ fv) →
          φF fv = (liftFreeN (((xi, rA1) :: qs').length) φ fv).map (fun v => v.cast hmlen.symm)) ∧
        (∀ (k : Nat) (hk : k < ((xi, rA1) :: qs').length),
          let Δ_k : Metalean.Ctx ζ ps.length 0 (n + k) :=
            (splitTele0 (p := n + k) (q := ((xi, rA1) :: qs').length - k)
              ((Γ ++ Δ_rec).castEnd (by omega))).1
          RawTermDenotes (termCell t.scope) (doms[k]'(by omega)) (rAs[k]'(by omega)) ∧
          Avoid (rAs[k]'(by omega)) ∧
          Indep (rAs[k]'(by omega)) ∧
          (∃ g, GadgetsOK t rows g ∧ Unannotates g.unary.val g.binary.val (rAs[k]'(by omega)) (((xi, rA1) :: qs')[k]'hk).2) ∧
          ∃ (φ_k : U32 → Option (Var (n + k))),
            (∀ (j : Nat) (hj : j < k),
              φ_k (((xi, rA1) :: qs')[j]'(Nat.lt_trans hj hk)).1 = some ⟨n + j, by omega⟩) ∧
            (∀ (fv : U32),
              (∀ (j : Nat) (hj : j < k), (((xi, rA1) :: qs')[j]'(Nat.lt_trans hj hk)).1 ≠ fv) →
              φ_k fv = liftFreeN k φ fv) ∧
            ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele Δ_k) φ_k
              (doms[k]'(by omega)) (Metalean.Ctx.entry (Γ ++ Δ_rec) (Nat.zero_le (n + k)) (by omega)) ∧
            ExprProjTeleOK E B (termCell t.scope) (doms[k]'(by omega))
              (Metalean.Ctx.entry (Γ ++ Δ_rec) (Nat.zero_le (n + k)) (by omega))) ∧
        RawTermDenotes (termCell t.scope) ef rEnd ∧
        ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele (Γ ++ Δ_rec)) φF ef ef' ∧
        ExprProjTeleOK E B (termCell t.scope) ef ef' ∧
        (E[Γ ++ Δ_rec] ⊢ ef' : .sort uf) ∧
        (E[Γ] ⊢ .forallE A B' ≡ Δ_rec.pi ef' typ) ∧
        LocalsRead (LogicalWorld.mk ζ E hE pre B (termCell t.scope) (arenaCell t.u.levels) ps hnodup false false) φ Γ ((xi, rA1) :: qs') Δ_rec := by
    intro m hm hmlen; subst hm
    exact ⟨a :: doms', by simp [hdoms'], rA :: rAs', by simp [hrAs'], Δ_pre, φF, ef', uf,
      hWFpre, hMapPre, hOutPre, hBindPre, hRf, hAppPre ▸ hDf, hPf, hAppPre ▸ hTyf, hPiPre,
      .cons hHead hxiFresh hLRrest⟩
  obtain ⟨doms, hdoms, rAs, hrAs, Δ_rec, φF', ef'', uf', h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    hCast (n + ((xi, rA1) :: qs').length) (by simp; omega) rfl
  refine ⟨doms, hdoms, rAs, hrAs, Δ_rec, φF', ef'', uf', h3, h4, ?_, h6, h7, h8, h9, h10, h11, h12⟩
  intro fv hnot
  simpa using h5 fv hnot

/-- **Positivity-walk bridge (`Positive.PosWalk` → `Metalean.TeleWF` + `TypeEq` + `Avoid`/`Indep`):**
walks an accepted `Positive.PosWalk` derivation from a well-typed constructor field type `e'` in
`E[Γ]` (with `raw.maxBound = 0`), contracting heads via `exposeStep_defeq` (β, ζ, δ) and peeling
Π binders into a `Metalean` telescope `Δ_rec` with `TeleWF E (fun _ => True) Γ Δ_rec`, the exact
free-variable map `φF` on `qs` and outside `qs`, per-binder `Avoid` / `Indep` / `Unannotates` /
`ExprDenotes` correspondence on every binder of `Δ_rec`, residual expression `ef'` denoting `ef`
(`raw'`), and `E[Γ] ⊢ e' ≡ Δ_rec.pi ef' typ`. -/
theorem posWalk_to_recField {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre}
    {t : term.Terms}
    {rows : U32 → Option env.Decl} {Avoid Indep : RawTerm → Prop}
    {ps : List U32} {hnodup : ps.Nodup}
    (hDefSound : ∀ n d value hints occ, rows n = some d → d.kind = .Definition value hints →
      d.unsafe_ = false → d.«partial» = false → B.resolve n = some occ →
      RowReadsAsC (LogicalWorld.mk ζ E hE pre B (termCell t.scope) (arenaCell t.u.levels)
        ps hnodup false false) (declInfo d) occ)
    (hGS : ∀ g, GadgetsOK t rows g → GadgetsSound (LogicalWorld.mk ζ E hE pre B (termCell t.scope) (arenaCell t.u.levels) ps hnodup false false) g.unary.val g.binary.val)
    {e ef : U32} {raw raw' : RawTerm} {qs : List (U32 × RawTerm)}
    {gs : Option inductive.Gadgets} (hps : PosWalk t rows gs Avoid Indep e raw qs ef raw') :
    ∀ {n : Nat} (Γ : Metalean.Ctx ζ ps.length 0 n) (φ : U32 → Option (Var n))
      (e' : Expr ζ ps.length n) (u : Level ps.length),
      raw.maxBound = 0 →
      (E[Γ] ⊢ ok) →
      ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele Γ) φ e e' →
      ExprProjTeleOK E B (termCell t.scope) e e' →
      (E[Γ] ⊢ e' : .sort u) →
      (∀ (k : Nat) (hk : k < qs.length),
        φ (qs[k]'hk).1 = none ∧
        ∀ (j : Nat) (hj : j < k), (qs[j]'(Nat.lt_trans hj hk)).1 ≠ (qs[k]'hk).1) →
      ∃ (doms : List U32) (hdoms : doms.length = qs.length)
        (rAs : List RawTerm) (hrAs : rAs.length = qs.length)
        (Δ_rec : Metalean.Ctx ζ ps.length n (n + qs.length))
        (φF : U32 → Option (Var (n + qs.length)))
        (ef' : Expr ζ ps.length (n + qs.length)) (uf : Level ps.length),
        TeleWF E (fun _ => True) Γ Δ_rec ∧
        (∀ (k : Nat) (hk : k < qs.length),
          φF (qs[k]'hk).1 = some ⟨n + k, by omega⟩) ∧
        (∀ (fv : U32),
          (∀ (k : Nat) (hk : k < qs.length), (qs[k]'hk).1 ≠ fv) →
          φF fv = liftFreeN qs.length φ fv) ∧
        (∀ (k : Nat) (hk : k < qs.length),
          let Δ_pre : Metalean.Ctx ζ ps.length 0 (n + k) :=
            (splitTele0 (p := n + k) (q := qs.length - k) ((Γ ++ Δ_rec).castEnd (by omega))).1
          RawTermDenotes (termCell t.scope) (doms[k]'(by omega)) (rAs[k]'(by omega)) ∧
          Avoid (rAs[k]'(by omega)) ∧
          Indep (rAs[k]'(by omega)) ∧
          (∃ g, GadgetsOK t rows g ∧ Unannotates g.unary.val g.binary.val (rAs[k]'(by omega)) (qs[k]'hk).2) ∧
          ∃ (φ_k : U32 → Option (Var (n + k))),
            (∀ (j : Nat) (hj : j < k), φ_k (qs[j]'(Nat.lt_trans hj hk)).1 = some ⟨n + j, by omega⟩) ∧
            (∀ (fv : U32),
              (∀ (j : Nat) (hj : j < k), (qs[j]'(Nat.lt_trans hj hk)).1 ≠ fv) →
              φ_k fv = liftFreeN k φ fv) ∧
            ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele Δ_pre) φ_k
              (doms[k]'(by omega)) (Metalean.Ctx.entry (Γ ++ Δ_rec) (Nat.zero_le (n + k)) (by omega)) ∧
            ExprProjTeleOK E B (termCell t.scope) (doms[k]'(by omega))
              (Metalean.Ctx.entry (Γ ++ Δ_rec) (Nat.zero_le (n + k)) (by omega))) ∧
        RawTermDenotes (termCell t.scope) ef raw' ∧
        ExprDenotes E .all B (termCell t.scope) (arenaCell t.u.levels) ps hnodup (varTele (Γ ++ Δ_rec)) φF ef ef' ∧
        ExprProjTeleOK E B (termCell t.scope) ef ef' ∧
        (E[Γ ++ Δ_rec] ⊢ ef' : .sort uf) ∧
        (E[Γ] ⊢ e' ≡ Δ_rec.pi ef' typ) ∧
        LocalsRead (LogicalWorld.mk ζ E hE pre B (termCell t.scope) (arenaCell t.u.levels) ps hnodup false false) φ Γ qs Δ_rec := by
  induction hps with
  | refl hR =>
    intro n Γ φ e' u _ _ hD hP hTy _
    exact ⟨[], rfl, [], rfl, .nil, φ, e', u, .nil,
      fun _ hk => absurd hk (Nat.not_lt_zero _),
      fun _ _ => rfl,
      fun _ hk => absurd hk (Nat.not_lt_zero _),
      hR, hD, hP, hTy, TypeEq.ofDefEq hTy, .nil⟩
  | expose hR1 hR2 hexp _ ih =>
    intro n Γ φ e' u hmb hΓ hD hP hTy hfresh
    obtain ⟨e2', u2, hmb2, hD2, hP2, hTy2, hEq12⟩ :=
      exposeStep_defeq hE hDefSound hR1 hR2 hmb hexp Γ φ e' u hΓ hD hP hTy
    obtain ⟨doms, hdoms, rAs, hrAs, Δ_rec, φF, ef', uf, hWF, hMap, hOut, hBind, hRf, hDf, hPf, hTyf, hEq2, hLR⟩ :=
      ih Γ φ e2' u2 hmb2 hΓ hD2 hP2 hTy2 hfresh
    exact ⟨doms, hdoms, rAs, hrAs, Δ_rec, φF, ef', uf, hWF, hMap, hOut, hBind, hRf, hDf, hPf, hTyf, hEq12.trans hEq2,
      hLR⟩
  | peel hc hRA hRB hRopen hAv hInd hg walk ih =>
    exact posWalk_read_peel hE hGS hc hRA hRB hRopen hAv hInd (hg.imp fun _ h => h.2) ih

/-- **Constructor-telescope bridge (`Ctors.CtorTele` → `Metalean.TeleWF` + written type equality + Per-Binder
Correspondence):** unconditionally converts an accepted syntactic `CtorTele` walk on a well-typed
constructor type `e'` into a `Metalean` telescope `Δ_ctor : Ctx ζ ps.length n (n + xs.length)` with
`TeleWF E (fun _ => True) Γ Δ_ctor`, per-binder peeled domain handles `doms` and step states
`states` denoting directly to `Metalean.Ctx.entry (Γ ++ Δ_ctor) (n + k)` under `liftFreeN k φ`,
residual target `ef'` denoting `ef` under `liftFreeN xs.length φ`, and
`e' = Δ_ctor.pi ef'`. -/
theorem ctorTele_to_fields {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    {σ : Type} {P : σ → U32 → U32 → σ → Prop}
    {s₀ sF : σ} {e ef : U32} {xs : List U32}
    (hct : CtorTele nodes P s₀ e xs sF ef) :
    ∀ {n : Nat} (Γ : Metalean.Ctx ζ ps.length 0 n) (φ : U32 → Option (Var n))
      (e' : Expr ζ ps.length n) (u : Level ps.length),
      (E[Γ] ⊢ ok) →
      ExprDenotes E .all B nodes levels ps hnodup (varTele Γ) φ e e' →
      ExprProjTeleOK E B nodes e e' →
      (E[Γ] ⊢ e' : .sort u) →
      ∃ (doms : List U32) (hdoms : doms.length = xs.length)
        (states : List σ) (hst : states.length = xs.length + 1)
        (Δ_ctor : Metalean.Ctx ζ ps.length n (n + xs.length))
        (ef' : Expr ζ ps.length (n + xs.length)) (uf : Level ps.length),
        states[0]'(by omega) = s₀ ∧
        states[xs.length]'(by omega) = sF ∧
        TeleWF E (fun _ => True) Γ Δ_ctor ∧
        (∀ (k : Nat) (hk : k < xs.length),
          let Δ_pre : Metalean.Ctx ζ ps.length 0 (n + k) :=
            (splitTele0 (p := n + k) (q := xs.length - k) ((Γ ++ Δ_ctor).castEnd (by omega))).1
          P (states[k]'(by omega)) (doms[k]'(by omega)) (xs[k]'hk) (states[k + 1]'(by omega)) ∧
          ExprDenotes E .all B nodes levels ps hnodup (varTele Δ_pre) (liftFreeN k φ)
            (doms[k]'(by omega)) (Metalean.Ctx.entry (Γ ++ Δ_ctor) (Nat.zero_le (n + k)) (by omega)) ∧
          ExprProjTeleOK E B nodes (doms[k]'(by omega))
            (Metalean.Ctx.entry (Γ ++ Δ_ctor) (Nat.zero_le (n + k)) (by omega))) ∧
        ExprDenotes E .all B nodes levels ps hnodup (varTele (Γ ++ Δ_ctor)) (liftFreeN xs.length φ) ef ef' ∧
        ExprProjTeleOK E B nodes ef ef' ∧
        (E[Γ ++ Δ_ctor] ⊢ ef' : .sort uf) ∧
        (e' = Δ_ctor.pi ef') := by
  induction hct with
  | stop _ _ =>
    intro n Γ φ e' u _ hD hP hTy
    exact ⟨[], rfl, [_], rfl, .nil, e', u, rfl, rfl, .nil,
      fun _ hk => absurd hk (Nat.not_lt_zero _),
      hD, hP, hTy, rfl⟩
  | @pi s s' s'' e a b x ef xs' hc hPstep _ ih =>
    intro n Γ φ e' u hΓ hD hP hTy
    cases hD with
    | @pi _ _ _ _ _ _ _ A B' hc' hAD hBD =>
      rw [hc] at hc'; cases hc'
      cases hP with
      | pi hcp hAP hBP =>
        rw [hc] at hcp; cases hcp
        obtain ⟨⟨uA, hA⟩, ⟨uB, hB⟩⟩ := Defeq.forallE_inv hTy
        have hΓA : E[Γ.snoc A] ⊢ ok := hΓ.snoc ⟨uA, hA⟩
        obtain ⟨doms', hdoms', states', hst', Δ_rest, ef', uf, hst0, hstF, hWFrest, hBindRest,
            hDf, hPf, hTyf, hEqRest⟩ :=
          ih (Γ.snoc A) (liftFree φ) B' uB hΓA (by simpa [varTele] using hBD) hBP hB
        let Δ_pre : Metalean.Ctx ζ ps.length n (n + 1 + xs'.length) :=
          ((.nil : Metalean.Ctx ζ ps.length n n).snoc A) ++ Δ_rest
        have hWFpre : TeleWF E (fun _ => True) Γ Δ_pre := teleWF_cons trivial hA hWFrest
        have hAppPre : Γ ++ Δ_pre = Γ.snoc A ++ Δ_rest := by
          dsimp only [Δ_pre]; rw [← Tele.append_assoc]; rfl
        have hPiPre : Expr.forallE A B' = Δ_pre.pi ef' := by
          rw [ctx_pi_cons, hEqRest]
        have hBindPre : ∀ (k : Nat) (hk : k < (x :: xs').length),
            let Δ_k : Metalean.Ctx ζ ps.length 0 (n + k) :=
              (splitTele0 (p := n + k) (q := (x :: xs').length - k)
                ((Γ ++ Δ_pre).castEnd (by simp at hk ⊢; omega))).1
            P ((s :: states')[k]'(by simp at hk ⊢; omega))
              ((a :: doms')[k]'(by simp at hk ⊢; omega))
              ((x :: xs')[k]'hk)
              ((s :: states')[k + 1]'(by simp at hk ⊢; omega)) ∧
            ExprDenotes E .all B nodes levels ps hnodup (varTele Δ_k) (liftFreeN k φ)
              ((a :: doms')[k]'(by simp at hk ⊢; omega))
              (Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le (n + k)) (by simp at hk; omega)) ∧
            ExprProjTeleOK E B nodes ((a :: doms')[k]'(by simp at hk ⊢; omega))
              (Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le (n + k)) (by simp at hk; omega)) := by
          intro k hk
          cases k with
          | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ, hst0]
            have hΔ0 : (splitTele0 (p := n) (q := (x :: xs').length - 0)
                ((Γ ++ Δ_pre).castEnd (by simp; omega))).1 = Γ := by
              dsimp only [splitTele0]
              rw [splitTele0Aux_fst_castEnd]
              exact splitTele0Aux_fst_append_left Γ (by simp; omega) Δ_pre
            have hEnt0 : Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le n) (by simp at hk; omega) = A := by
              rw [hAppPre, entry_append_left (Γ.snoc A) Δ_rest (Nat.lt_succ_self n)]
              exact Metalean.Ctx.entry_snoc_self Γ A (Nat.zero_le n) (Nat.lt_succ_self n)
            exact ⟨hPstep, by rw [hΔ0, hEnt0]; exact hAD, by rw [hEnt0]; exact hAP⟩
          | succ k' =>
            have hk' : k' < xs'.length := by simp at hk; omega
            obtain ⟨hPk', hDk', hPtk'⟩ := hBindRest k' hk'
            simp only [List.getElem_cons_succ]
            have hpk : n + 1 + k' = n + (k' + 1) := by omega
            have hTransfer : ∀ (p : Nat) (hp : n + 1 + k' = p) (hlt1 : p < n + 1 + xs'.length),
                let Δ_p : Metalean.Ctx ζ ps.length 0 p :=
                  (splitTele0 (p := p) (q := (x :: xs').length - (k' + 1))
                    ((Γ ++ Δ_pre).castEnd (by simp; omega))).1
                ExprDenotes E .all B nodes levels ps hnodup (varTele Δ_p)
                  (fun fv => (liftFreeN (k' + 1) φ fv).map (fun v => v.cast (by omega)))
                  (doms'[k']'(by omega))
                  (Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le p) hlt1) ∧
                ExprProjTeleOK E B nodes (doms'[k']'(by omega))
                  (Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le p) hlt1) := by
              intro p hp hlt1; subst hp
              have hΔeq : (splitTele0 (p := n + 1 + k') (q := (x :: xs').length - (k' + 1))
                    ((Γ ++ Δ_pre).castEnd (by simp; omega))).1 =
                  (splitTele0 (p := n + 1 + k') (q := xs'.length - k')
                    ((Γ.snoc A ++ Δ_rest).castEnd (by omega))).1 := by
                rw [hAppPre]
                have hq : (x :: xs').length - (k' + 1) = xs'.length - k' := by simp
                dsimp only [splitTele0]
                rw [splitTele0Aux_fst_castEnd, splitTele0Aux_fst_castEnd]
                have hAux : ∀ {q₁ q₂ : Nat} (hq : q₁ = q₂)
                    (h1 : n + 1 + xs'.length = n + 1 + k' + q₁)
                    (h2 : n + 1 + xs'.length = n + 1 + k' + q₂),
                    (splitTele0Aux (p := n + 1 + k') (q := q₁) h1 (Γ.snoc A ++ Δ_rest)).1 =
                    (splitTele0Aux (p := n + 1 + k') (q := q₂) h2 (Γ.snoc A ++ Δ_rest)).1 := by
                  intro q₁ q₂ hq _ _; subst hq; rfl
                exact hAux hq (by omega) (by omega)
              have hEntEq : Metalean.Ctx.entry (Γ ++ Δ_pre) (Nat.zero_le (n + 1 + k')) hlt1 =
                  Metalean.Ctx.entry (Γ.snoc A ++ Δ_rest) (Nat.zero_le (n + 1 + k')) hlt1 := by
                rw [hAppPre]
              have hφEq : liftFreeN k' (liftFree φ) =
                  fun fv => (liftFreeN (k' + 1) φ fv).map (fun v => v.cast (by omega)) := by
                funext fv
                rw [liftFreeN_apply, liftFreeN_apply]
                simp only [liftFree]
                cases φ fv <;> simp
              exact ⟨by rw [hΔeq, hEntEq, ← hφEq]; exact hDk', by rw [hEntEq]; exact hPtk'⟩
            obtain ⟨hDk, hPtk⟩ := hTransfer (n + (k' + 1)) hpk (by simp at hk; omega)
            exact ⟨hPk', by simpa using hDk, hPtk⟩
        have hLiftEq : ∀ (m : Nat) (hm : n + 1 + xs'.length = m) (hmlen : m = n + (x :: xs').length),
            ∃ (doms : List U32) (hdoms : doms.length = (x :: xs').length)
              (states : List σ) (hst : states.length = (x :: xs').length + 1)
              (Δ_ctor : Metalean.Ctx ζ ps.length n m)
              (ef' : Expr ζ ps.length m) (uf : Level ps.length),
              states[0]'(by omega) = s ∧
              states[(x :: xs').length]'(by omega) = s'' ∧
              TeleWF E (fun _ => True) Γ Δ_ctor ∧
              (∀ (k : Nat) (hk : k < (x :: xs').length),
                let Δ_k : Metalean.Ctx ζ ps.length 0 (n + k) :=
                  (splitTele0 (p := n + k) (q := (x :: xs').length - k)
                    ((Γ ++ Δ_ctor).castEnd (by omega))).1
                P (states[k]'(by omega)) (doms[k]'(by omega)) ((x :: xs')[k]'hk) (states[k + 1]'(by omega)) ∧
                ExprDenotes E .all B nodes levels ps hnodup (varTele Δ_k) (liftFreeN k φ)
                  (doms[k]'(by omega)) (Metalean.Ctx.entry (Γ ++ Δ_ctor) (Nat.zero_le (n + k)) (by omega)) ∧
                ExprProjTeleOK E B nodes (doms[k]'(by omega))
                  (Metalean.Ctx.entry (Γ ++ Δ_ctor) (Nat.zero_le (n + k)) (by omega))) ∧
              ExprDenotes E .all B nodes levels ps hnodup (varTele (Γ ++ Δ_ctor))
                (fun fv => (liftFreeN (x :: xs').length φ fv).map (fun v => v.cast hmlen.symm)) ef ef' ∧
              ExprProjTeleOK E B nodes ef ef' ∧
              (E[Γ ++ Δ_ctor] ⊢ ef' : .sort uf) ∧
              (Expr.forallE A B' = Δ_ctor.pi ef') := by
          intro m hm hmlen; subst hm
          have hφEq : liftFreeN xs'.length (liftFree φ) =
              fun fv => (liftFreeN (x :: xs').length φ fv).map (fun v => v.cast hmlen.symm) := by
            funext fv
            rw [liftFreeN_apply, liftFreeN_apply]
            simp only [liftFree]
            cases φ fv <;> simp
          exact ⟨a :: doms', by simp [hdoms'], s :: states', by simp [hst'], Δ_pre, ef', uf,
            rfl, by simpa using hstF, hWFpre, hBindPre, hAppPre ▸ (hφEq ▸ hDf), hPf,
            hAppPre ▸ hTyf, hPiPre⟩
        obtain ⟨doms, hdoms, states, hst, Δ_ctor, ef'', uf', h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          hLiftEq (n + (x :: xs').length) (by simp; omega) rfl
        refine ⟨doms, hdoms, states, hst, Δ_ctor, ef'', uf', h3, h4, h5, h6, ?_, h8, h9, h10⟩
        simpa using h7
      | const hcp | natLit hcp | strLit hcp => simp only [hc, Option.some.injEq, reduceCtorEq] at hcp
    | bound _ hc' | free hc' _ | sort hc' _ | const hc' _ _ _ _ | app hc' _ _ | lam hc' _ _
    | letE hc' _ _ _ | natLit hc' _ | strLit hc' _ | proj hc' _ _ _ _ _ _ _ _ _ _ =>
      rw [hc] at hc'; cases hc'

/-! ### 4. General `Env.Prefix` Step-Lifting & `WorldAgreesC` Step Extensions -/

/-- Structural witness that `B₁` extends `B₀` along an environment prefix morphism
`stepPre : E₀.as ⟶ E₁.as`, preserving all existing resolutions, role coordinates, support
spellings, and inductive block decorations. -/
structure BindingTableExtends {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    (B₀ : BindingTable E₀ pre₀) (B₁ : BindingTable E₁ pre₁)
    (stepPre : E₀.as ⟶ E₁.as) : Prop where
  pre_sigs : pre₁.sigs = Sigs.Prefix.trans pre₀.sigs stepPre.sigs
  resolve_mono : ∀ n occ, B₀.resolve n = some occ → B₁.resolve n = some occ
  coord_mono : ∀ occ rc₀, B₀.coord occ = some rc₀ → B₁.coord occ = some (rc₀.map stepPre.sigs)
  support_mono : ∀ sp occ, B₀.support sp = some occ → B₁.support sp = some occ
  indDecor_mono : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (d : IndBlockDecor E₀ η),
    B₀.indDecor η = some d → B₁.indDecor (η.map stepPre.sigs) = some (d.map stepPre)

/-! #### 4a. HeadSpec, `denoteCoord`, `lit*`, `ExprDenotes`, `ExprProjTeleOK` Mapping -/

theorem denoteCoord_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {ℓ : Nat} {rc : RoleCoord (ζ := ζ₀)} {us : List (Level ℓ)} {t : Expr ζ₀ ℓ 0}
    (hden : denoteCoord E₀ B₀ rc us = some t) :
    denoteCoord E₁ B₁ (rc.map stepPre.sigs) us = some (t.map stepPre.sigs) := by
  cases rc with
  | const ck nl η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨ls, hls, rfl⟩ := hden
    exact ⟨ls, hls, rfl⟩
  | ind η s =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨ls, hls, rfl⟩ := hden
    refine ⟨ls, hls, ?_⟩
    rw [← HeadSpec.term_map, indHeadSpec_map stepPre]
  | ctor η s c =>
    simp only [denoteCoord, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hden ⊢
    obtain ⟨d, hd, ls, hls, rfl⟩ := hden
    refine ⟨d.map stepPre, hext.indDecor_mono η d hd, ls, hls, ?_⟩
    rw [← HeadSpec.term_map, ctorHeadSpec_map stepPre, Ctx.map_instL]
    rfl
  | @recr ι η s =>
    simp only [denoteCoord, RoleCoord.map, Bind.bind, Option.bind_eq_some_iff] at hden ⊢
    obtain ⟨d, hd, hrest⟩ := hden
    refine ⟨d.map stepPre, hext.indDecor_mono η d hd, ?_⟩
    change (if d.onlyProp then _ else _) = _ at hrest ⊢
    split at hrest
    · rename_i hop
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff, pure, Option.some.injEq] at hrest ⊢
      obtain ⟨ls, hls, rfl⟩ := hrest
      refine ⟨ls, hls, ?_⟩
      rw [← HeadSpec.term_map, recrHeadSpecWithPerm_map stepPre]
    · rename_i hop
      have hfalse : d.onlyProp = false := by cases h : d.onlyProp <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
      cases us with
      | nil => cases hrest
      | cons l rest =>
        cases hls : Leap.EndStatement.listToFinFun rest ι.nlevels with
        | none => simp [hls] at hrest
        | some ls =>
          simp only [hls, Option.bind_some, pure, Option.some.injEq] at hrest ⊢
          rw [← hrest, ← HeadSpec.term_map, recrHeadSpecWithPerm_map stepPre]
  | quotTy η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map stepPre.sigs, quotHeadSpec_map stepPre η .type us hH, HeadSpec.term_map _ _⟩
  | quotMk η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map stepPre.sigs, quotHeadSpec_map stepPre η .mk us hH, HeadSpec.term_map _ _⟩
  | quotLift η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map stepPre.sigs, quotHeadSpec_map stepPre η .lift us hH, HeadSpec.term_map _ _⟩
  | quotInd η =>
    simp only [denoteCoord, RoleCoord.map, Option.map_eq_some_iff] at hden ⊢
    obtain ⟨H, hH, rfl⟩ := hden
    exact ⟨H.map stepPre.sigs, quotHeadSpec_map stepPre η .ind us hH, HeadSpec.term_map _ _⟩

theorem litC_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {ℓ : Nat} {k : Lean.Name} {us : List (Level ℓ)} {t : Expr ζ₀ ℓ 0}
    (h : litC E₀ B₀ k us = some t) :
    litC E₁ B₁ k us = some (t.map stepPre.sigs) := by
  unfold litC at h ⊢
  cases h1 : B₀.support k with
  | none => simp [h1] at h
  | some occ =>
    cases h2 : B₀.coord occ with
    | none => simp [h1, h2] at h
    | some rc =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some] at h
      simp only [hext.support_mono k occ h1, hext.coord_mono occ rc h2, Option.bind_eq_bind, Option.bind_some]
      exact denoteCoord_map_env hext h

theorem litN_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {ℓ : Nat} : ∀ (k : Nat) {t : Expr ζ₀ ℓ 0},
      litN E₀ B₀ k = some t → litN E₁ B₁ k = some (t.map stepPre.sigs)
  | 0, _, h => litC_map_env hext h
  | k + 1, _, h => by
    simp only [litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨s, hs, n, hn, rfl⟩ := h
    exact ⟨s.map stepPre.sigs, litC_map_env hext hs, n.map stepPre.sigs, litN_map_env hext k hn, rfl⟩

theorem litL_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {ℓ : Nat} : ∀ (cs : List Char) {t : Expr ζ₀ ℓ 0},
      litL E₀ B₀ cs = some t → litL E₁ B₁ cs = some (t.map stepPre.sigs)
  | [], _, h => by
    simp only [litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨nil_, hnil, ch, hch, rfl⟩ := h
    exact ⟨nil_.map stepPre.sigs, litC_map_env hext hnil, ch.map stepPre.sigs, litC_map_env hext hch, rfl⟩
  | c :: cs, _, h => by
    simp only [litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
    obtain ⟨cons_, hcons, ch, hch, ofN, hofN, n, hn, tl, htl, rfl⟩ := h
    exact ⟨cons_.map stepPre.sigs, litC_map_env hext hcons, ch.map stepPre.sigs, litC_map_env hext hch,
      ofN.map stepPre.sigs, litC_map_env hext hofN, n.map stepPre.sigs, litN_map_env hext c.toNat hn,
      tl.map stepPre.sigs, litL_map_env hext cs htl, rfl⟩

theorem litS_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {ℓ : Nat} {s : String} {t : Expr ζ₀ ℓ 0}
    (h : litS E₀ B₀ s = some t) :
    litS E₁ B₁ s = some (t.map stepPre.sigs) := by
  simp only [litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h ⊢
  obtain ⟨ofL, hofL, l, hl, rfl⟩ := h
  exact ⟨ofL.map stepPre.sigs, litC_map_env hext hofL, l.map stepPre.sigs, litL_map_env hext s.toList hl, rfl⟩

theorem srcFieldUsed_map_iff {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    (stepPre : E₀.as ⟶ E₁.as) {ι : IndSig} {η : Head ζ₀ (.inductive ι)}
    (dec : IndBlockDecor E₀ η) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (j : Nat) :
    SrcFieldUsed (dec.map stepPre) sSort c j ↔ SrcFieldUsed dec sSort c j := by
  constructor <;> rintro ⟨k, hk, hjk, hm⟩
  · refine ⟨k, hk, hjk, ?_⟩
    simp only [IndBlockDecor.map] at hm
    rwa [tele_entry_map, Expr.mentions_map] at hm
  · refine ⟨k, hk, hjk, ?_⟩
    simp only [IndBlockDecor.map]
    rwa [tele_entry_map, Expr.mentions_map]

theorem propProjTelescopeOK_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    (stepPre : E₀.as ⟶ E₁.as) (hpre : pre₁.sigs = Sigs.Prefix.trans pre₀.sigs stepPre.sigs)
    {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {sSort : Fin ι.nsorts}
    {c : Fin (ι.nctors sSort)} {hi : IsEmpty (Fin (ι.nindices sSort))}
    {ℓ : Nat} {ls : Fin ι.nlevels → Level ℓ} {dec : IndBlockDecor E₀ η} {field : Nat}
    (hok : PropProjTelescopeOK E₀ (pre := pre₀) η sSort c hi ls dec field) :
    PropProjTelescopeOK E₁ (pre := pre₁) (η.map stepPre.sigs) sSort c hi ls (dec.map stepPre) field := by
  intro j hjf hjt hused
  obtain ⟨vj, hgp⟩ := hok j hjf hjt ((srcFieldUsed_map_iff stepPre dec sSort c j).mp hused)
  refine ⟨vj, ?_⟩
  have hgp' := hgp.map stepPre
  rw [head_map_trans, ← hpre] at hgp'
  exact hgp'

theorem univDenotes_mono {levels₀ levels₁ : Nat → Option level_ast.Univ}
    (hlev : ∀ l u, levels₀ l = some u → levels₁ l = some u)
    {ps : List U32} {hnodup : ps.Nodup} {l : U32} {u : Level ps.length}
    (h : Leap.EndStatement.UnivDenotes levels₀ ps hnodup l u) :
    Leap.EndStatement.UnivDenotes levels₁ ps hnodup l u := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨r, ?_, rfl⟩
  induction hr with
  | zero hc => exact .zero (hlev _ _ hc)
  | succ hc _ ih => exact .succ (hlev _ _ hc) ih
  | max hc _ _ ih1 ih2 => exact .max (hlev _ _ hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (hlev _ _ hc) ih1 ih2
  | param hc hi => exact .param (hlev _ _ hc) hi

theorem exprDenotes_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    {levels₀ levels₁ : Nat → Option level_ast.Univ}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    (hlev : ∀ l u, levels₀ l = some u → levels₁ l = some u)
    {ps : List U32} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : Leap.EndStatement.LocalContext ζ₀ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {e' : Expr ζ₀ ps.length n}
    (hden : ExprDenotes E₀ .all B₀ nodes₀ levels₀ ps hnodup Ξ φ e e') :
    ExprDenotes E₁ .all B₁ nodes₁ levels₁ ps hnodup (localTeleMap stepPre.sigs Ξ) φ e
      (e'.map stepPre.sigs) := by
  induction hden with
  | bound hlt hc => exact .bound hlt (hnd _ _ hc)
  | free hc hfv => exact .free (hnd _ _ hc) hfv
  | sort hc hu => exact .sort (hnd _ _ hc) (univDenotes_mono hlev hu)
  | const hc hres hco hls hdt =>
    rw [Expr.map_wkClosed]
    exact .const (hnd _ _ hc) (hext.resolve_mono _ _ hres) (hext.coord_mono _ _ hco)
      (hls.imp fun _ _ h => univDenotes_mono hlev h) (denoteCoord_map_env hext hdt)
  | app hc _ _ ihf iha => exact .app (hnd _ _ hc) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hnd _ _ hc) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hnd _ _ hc) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hnd _ _ hc) iht ihv ihb
  | natLit hc hlit =>
    rw [Expr.map_wkClosed]
    exact .natLit (hnd _ _ hc) (litN_map_env hext _ hlit)
  | strLit hc hlit =>
    rw [Expr.map_wkClosed]
    exact .strLit (hnd _ _ hc) (litS_map_env hext hlit)
  | @proj ι η n m Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hsty _ hgp ihs =>
    rw [canonicalProjTerm_map stepPre, head_map_trans, ← hext.pre_sigs]
    have hsty' := hsty.map (K₂ := .all) stepPre (fun _ _ _ => trivial)
    rw [← localTeleMap_toCtx stepPre.sigs Ξ] at hsty'
    have hsubEq : (s'.subst Ξ.letSubst).map stepPre.sigs =
        (s'.map stepPre.sigs).subst (localTeleMap stepPre.sigs Ξ).letSubst := by
      rw [Expr.map_subst, localTeleMap_letSubst]; rfl
    have hparams : (fun p => ((ps_raw p).subst Ξ.letSubst).map stepPre.sigs) =
        fun p => ((ps_raw p).map stepPre.sigs).subst (localTeleMap stepPre.sigs Ξ).letSubst :=
      funext fun p => by rw [Expr.map_subst, localTeleMap_letSubst]; rfl
    have hindices : (fun i => (hi.elim i : Expr ζ₀ ps.length m).map stepPre.sigs) = hi.elim :=
      funext hi.elim
    have hpsEq := congrArg₂ (Expr.ind (η.map stepPre.sigs) sSort ls) hparams hindices
    rw [hsubEq] at hsty'
    change DefeqR E₁ .all (localTeleMap stepPre.sigs Ξ).toCtx
      ((s'.map stepPre.sigs).subst (localTeleMap stepPre.sigs Ξ).letSubst)
      ((s'.map stepPre.sigs).subst (localTeleMap stepPre.sigs Ξ).letSubst)
      (Expr.ind (η.map stepPre.sigs) sSort ls
        (fun p => ((ps_raw p).subst Ξ.letSubst).map stepPre.sigs)
        (fun i => (hi.elim i : Expr ζ₀ ps.length m).map stepPre.sigs)) at hsty'
    rw [hpsEq] at hsty'
    have hgp' := hgp.1.map stepPre
    rw [head_map_trans, ← hext.pre_sigs] at hgp'
    exact .proj (hnd _ _ hc) (hext.resolve_mono _ _ hres) (hext.coord_mono _ _ hco)
      (hext.indDecor_mono η dec hdec) huniq hlt hfi ihs hsty' (fun _ => trivial)
      ⟨hgp', propProjTelescopeOK_map_env stepPre hext.pre_sigs hgp.2⟩

theorem exprProjTeleOK_map_env {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁}
    {stepPre : E₀.as ⟶ E₁.as} (hext : BindingTableExtends B₀ B₁ stepPre)
    {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    {ℓ n : Nat} {e : U32} {e' : Expr ζ₀ ℓ n}
    (hpt : ExprProjTeleOK E₀ B₀ nodes₀ e e') :
    ExprProjTeleOK E₁ B₁ nodes₁ e (e'.map stepPre.sigs) := by
  induction hpt with
  | bound hc => exact .bound (hnd _ _ hc)
  | free hc => exact .free (hnd _ _ hc)
  | sort hc => exact .sort (hnd _ _ hc)
  | const hc => exact .const (hnd _ _ hc)
  | natLit hc => exact .natLit (hnd _ _ hc)
  | strLit hc => exact .strLit (hnd _ _ hc)
  | app hc _ _ ihf iha => exact .app (hnd _ _ hc) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hnd _ _ hc) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hnd _ _ hc) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hnd _ _ hc) iht ihv ihb
  | @proj ι η ℓ n e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx dec
      hc hres hco hdec huniq hlt hfi _ hok ihs =>
    rw [canonicalProjTerm_map stepPre, head_map_trans, ← hext.pre_sigs]
    exact .proj (hnd _ _ hc) (hext.resolve_mono _ _ hres) (hext.coord_mono _ _ hco)
      (hext.indDecor_mono η dec hdec) huniq hlt hfi ihs
      (propProjTelescopeOK_map_env stepPre hext.pre_sigs hok)

private theorem rawUnivEval_mono {src₀ src₁ : Nat → Option level_ast.Univ}
    (hlev : ∀ l u, src₀ l = some u → src₁ l = some u) {l : U32} {u : Lvl}
    (h : RawUnivEval src₀ l u) : RawUnivEval src₁ l u := by
  induction h with
  | zero hc => exact .zero (hlev _ _ hc)
  | param hc => exact .param (hlev _ _ hc)
  | succ hc _ ih => exact .succ (hlev _ _ hc) ih
  | max hc _ _ ih1 ih2 => exact .max (hlev _ _ hc) ih1 ih2
  | imax hc _ _ ih1 ih2 => exact .imax (hlev _ _ hc) ih1 ih2

private theorem piBodyAt_of_ext {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {nodes₀ nodes₁ : Nat → Option expr_ast.Node}
    (hnd : ∀ e nd, nodes₀ e = some nd → nodes₁ e = some nd)
    {ℓ n : Nat} {e b : U32} : ∀ {k : Nat} {d : Expr ζ ℓ n},
      ExprProjTeleOK E B nodes₀ e d →
      PiBodyAt nodes₁ e k b →
      PiBodyAt nodes₀ e k b ∧ ∃ (n' : Nat) (b' : Expr ζ ℓ n'), ExprProjTeleOK E B nodes₀ b b'
  | 0, d, hpt, .zero hc => by
    cases hpt with
    | pi hc0 _ hptb =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq
      exact ⟨.zero hc0, _, _, hptb⟩
    | bound hc0 | free hc0 | sort hc0 | const hc0 | natLit hc0 | strLit hc0
    | app hc0 _ _ | lam hc0 _ _ | letE hc0 _ _ _ | proj hc0 _ _ _ _ _ _ _ _ =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq
  | k + 1, d, hpt, .succ hc hb => by
    cases hpt with
    | pi hc0 _ hptb =>
      have heq := hnd _ _ hc0
      rw [hc] at heq; cases heq
      obtain ⟨hpb0, n', b', hpt'⟩ := piBodyAt_of_ext hnd hptb hb
      exact ⟨.succ hc0 hpb0, n', b', hpt'⟩
    | bound hc0 | free hc0 | sort hc0 | const hc0 | natLit hc0 | strLit hc0
    | app hc0 _ _ | lam hc0 _ _ | letE hc0 _ _ _ | proj hc0 _ _ _ _ _ _ _ _ =>
      have heq := hnd _ _ hc0; rw [hc] at heq; cases heq

/-- A checker table extension is a theory table extension of the same tables read at `U32`. -/
theorem tableExt_tableT {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {B₀ : BindingTable E₀ pre₀} {B₁ : BindingTable E₁ pre₁} {stepPre : E₀.as ⟶ E₁.as}
    (h : BindingTableExtends B₀ B₁ stepPre) :
    Leap.SessionTheory.TableExt (Layered.Session.tableT B₀) (Layered.Session.tableT B₁) stepPre where
  pre_sigs := h.pre_sigs
  resolve_mono n occ hr := by
    simp only [Layered.Session.tableT, Option.map_eq_some_iff] at hr ⊢
    obtain ⟨o, ho, rfl⟩ := hr
    exact ⟨o, h.resolve_mono n o ho, rfl⟩
  coord_mono occ rc hc := h.coord_mono _ rc hc
  support_mono sp occ hs := by
    simp only [Layered.Session.tableT, Option.map_eq_some_iff] at hs ⊢
    obtain ⟨o, ho, rfl⟩ := hs
    exact ⟨o, h.support_mono sp o ho, rfl⟩
  indDecor_mono η d hd := h.indDecor_mono η d hd

/-- **Master `RowReadsAsC` Step-Lifting Theorem:** every existing declaration row reading in `L₀`
lifts automatically across an environment extension `stepPre : L₀.E.as ⟶ L₁.E.as`,
`BindingTableExtends`, and monotonic node/level arenas to `L₁`. -/
theorem rowReadsAsC_lift_step {L₀ L₁ : LogicalWorld}
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hnd : ∀ e nd, L₀.nodes e = some nd → L₁.nodes e = some nd)
    (hlev : ∀ l u, L₀.srcLevels l = some u → L₁.srcLevels l = some u)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι)) (dec₁ : IndBlockDecor L₁.E (η.map stepPre.sigs)),
      L₁.B.indDecor (η.map stepPre.sigs) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map stepPre)
    {d : DeclInfo} {occ : Occurrence}
    (hr : RowReadsAsC L₀ d occ) :
    RowReadsAsC L₁ d occ := by
  obtain ⟨rc, hndp, ty₀, u, hco, htyD, htyP, htyTy, hdenAll, hdef, hind, hctor, hrec, hquot⟩ := hr
  refine ⟨rc.map stepPre.sigs, hndp, ty₀.map stepPre.sigs, u,
    hext.coord_mono occ rc hco,
    exprDenotes_map_env hext hnd hlev htyD,
    exprProjTeleOK_map_env hext hnd htyP,
    by simpa using htyTy.map stepPre,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Coordinate denotation typing
    intro ℓ ls hlen
    obtain ⟨t, hdt, hty⟩ := hdenAll ls hlen
    refine ⟨t.map stepPre.sigs, denoteCoord_map_env hext hdt, ?_⟩
    have hty' := hty.map stepPre
    rwa [Expr.map_instL] at hty'
  · -- Safe definition unfolding
    intro val hints hk hs
    obtain ⟨v₀, hvD, hvP, hvTy, hunf⟩ := hdef val hints hk hs
    refine ⟨v₀.map stepPre.sigs, exprDenotes_map_env hext hnd hlev hvD,
      exprProjTeleOK_map_env hext hnd hvP, by simpa using hvTy.map stepPre, ?_⟩
    intro ℓ ls hlen t
    dsimp only
    intro hdt
    obtain ⟨t₀, hdt₀, _⟩ := hdenAll ls hlen
    have hdt₁ := denoteCoord_map_env hext hdt₀
    rw [hdt] at hdt₁; cases hdt₁
    have hEq := (hunf ls hlen t₀ hdt₀).map stepPre
    rwa [Expr.map_instL, Expr.map_instL] at hEq
  · -- Inductive row
    intro np ni ctors rec refl nst all res idx hk
    obtain ⟨ι, η, sSort, dec, rfl, hdec, hnp, hni, hall, ⟨hct, hctors⟩, hnorec, htm, hnonprop,
      ⟨u_res, hEq, hraw, hlvD⟩⟩ := hind np ni ctors rec refl nst all res idx hk
    have hblk : (L₁.E.get (η.map stepPre.sigs)).block = (L₀.E.get η).block.map stepPre.sigs := by
      rw [Env.get_map stepPre]; cases L₀.E.get η; rfl
    refine ⟨ι, η.map stepPre.sigs, sSort, dec.map stepPre, rfl,
      hext.indDecor_mono η dec hdec, hnp, hni, hall, ⟨hct, ?_⟩, hnorec, ?_, ?_,
      ⟨u_res, hEq, rawUnivEval_mono hlev hraw, by simpa [hblk, Inductive.map] using hlvD⟩⟩
    · intro j hj
      obtain ⟨occC, hresC, hcoC⟩ := hctors j hj
      exact ⟨occC, hext.resolve_mono _ _ hresC, hext.coord_mono _ _ hcoC⟩
    · intro c
      exact Leap.SessionTheory.rowFieldExchange_map stepPre (htm c)
    · intro hne0
      have hne0' : (L₀.E.get η).block.level ≠ .zero := by simpa [hblk, Inductive.map] using hne0
      obtain ⟨hord, hrecf⟩ := hnonprop hne0'
      refine ⟨fun s' c f => by simpa [hblk, Inductive.map, Ctor.map, Field.map] using hord s' c f,
        fun s' c r => ?_⟩
      obtain ⟨u_r, hty_r, hle_r⟩ := hrecf s' c r
      have hty_r' := hty_r.map stepPre
      refine ⟨u_r, ?_, by simpa [hblk, Inductive.map] using hle_r⟩
      rw [Metalean.Checker.Value.recFieldBaseType_map stepPre] at hty_r'
      simpa [hblk, Inductive.map, Ctor.map, Ctor.ordinaryTele_map, Ctx.map_append] using hty_r'
  · -- Constructor row
    intro ind np nf hk
    obtain ⟨ι, η, sSort, c, occInd, rfl, hresInd, hcoInd, hnp, hnf, hprop⟩ := hctor ind np nf hk
    have hblk : (L₁.E.get (η.map stepPre.sigs)).block = (L₀.E.get η).block.map stepPre.sigs := by
      rw [Env.get_map stepPre]; cases L₀.E.get η; rfl
    refine ⟨ι, η.map stepPre.sigs, sSort, c, occInd, rfl,
      hext.resolve_mono _ _ hresInd, hext.coord_mono _ _ hcoInd, hnp, hnf, ?_⟩
    intro hl0 huniq hi dec₁ hdec₁
    obtain ⟨dec₀, hdec₀, rfl⟩ := hdecInj η dec₁ hdec₁
    obtain ⟨hEq, hwct⟩ := hprop (by simpa [hblk, Inductive.map] using hl0) huniq hi dec₀ hdec₀
    refine ⟨hEq, ?_⟩
    have hpt := Layered.Session.projTele_tableT htyP
    have key : ∀ (n : Nat) (h' : ι.nlevels = n) (e : Expr L₀.ζ n 0),
        Leap.SessionTheory.WrittenCtorTele Layered.Session.index L₀.E η (Layered.Session.tableT L₀.B)
          (Layered.Session.nodesV L₀.nodes) d.ty sSort c hi dec₀ (h' ▸ e : Expr L₀.ζ ι.nlevels 0) →
        Leap.SessionTheory.WrittenCtorTele Layered.Session.index L₁.E (η.map stepPre.sigs)
          (Layered.Session.tableT L₁.B) (Layered.Session.nodesV L₁.nodes) d.ty sSort c hi (dec₀.map stepPre)
          (h' ▸ e.map stepPre.sigs : Expr L₁.ζ ι.nlevels 0) := by
      intro n h' e hw
      subst h'
      exact Leap.SessionTheory.writtenCtorTele_lift Layered.Session.index (tableExt_tableT hext)
        (Layered.Session.nodesV_mono hnd) hpt hw
    exact key _ hEq ty₀ hwct
  · -- Recursor row
    intro np ni nm nmin rules k ind hk
    obtain ⟨ι, η, sSort, dec, occInd, hpsLen, rfl, hdec, hresInd, hcoInd, hnp, hni, hnm, hnmin,
      hkProp, hrules⟩ := hrec np ni nm nmin rules k ind hk
    have hblk : (L₁.E.get (η.map stepPre.sigs)).block = (L₀.E.get η).block.map stepPre.sigs := by
      rw [Env.get_map stepPre]; cases L₀.E.get η; rfl
    refine ⟨ι, η.map stepPre.sigs, sSort, dec.map stepPre, occInd, hpsLen, rfl,
      hext.indDecor_mono η dec hdec, hext.resolve_mono _ _ hresInd, ?_, hnp, hni, hnm, hnmin,
      by simpa [hblk, Inductive.map] using hkProp, ?_⟩
    · cases sSort with
      | inl s => exact hext.coord_mono _ _ hcoInd
      | inr a =>
        have hco' := hext.coord_mono _ _ hcoInd
        change L₁.B.coord occInd = some (.ind ((L₁.E.get (η.map stepPre.sigs)).block.auxSorts a).head
          ((L₁.E.get (η.map stepPre.sigs)).block.auxSorts a).sort)
        rw [hblk]; exact hco'
    · dsimp only
      intro r hr_mem
      obtain ⟨c, occC, rhs₀, hnf, hresC, hcoC, hrhsD, hrhsP, hrhsTy, hrhsEq⟩ := hrules r hr_mem
      refine ⟨c, occC, rhs₀.map stepPre.sigs, hnf, hext.resolve_mono _ _ hresC, ?_,
        exprDenotes_map_env hext hnd hlev hrhsD,
        exprProjTeleOK_map_env hext hnd hrhsP, ?_, ?_⟩
      · cases sSort with
        | inl s => exact hext.coord_mono _ _ hcoC
        | inr a =>
          obtain ⟨hcoC1, haux⟩ := hcoC
          have hcoC1' := hext.coord_mono _ _ hcoC1
          have hAuxLift : ∀ (B₁ : Inductive L₁.ζ ι),
              B₁ = (L₀.E.get η).block.map stepPre.sigs →
              let aux := B₁.auxSorts a
              let c_aux := c.cast aux.nctors_eq.symm
              L₁.B.coord occC = some (.ctor aux.head aux.sort c_aux) ∧
              ∀ dec_aux, L₁.B.indDecor aux.head = some dec_aux →
                (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                  (((dec.map stepPre).ctorPerm (.inr a) c).toMeta j).val =
                    ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                      have hj := j.isLt; have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                      omega⟩).val) ∧
                ((dec.map stepPre).srcFields (.inr a) c =
                  (Metalean.Ctx.substN (B₁.auxParams (η.map stepPre.sigs) a Level.param .var)
                    (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                    ((dec_aux.srcFields (.inl aux.sort) c_aux){B₁.auxLevels a Level.param})).castEnd
                    (by
                      have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                      omega)) := by
            intro B₁ hB₁; subst hB₁
            refine ⟨hcoC1', fun dec_aux₁ hdec_aux₁ => ?_⟩
            obtain ⟨dec_aux₀, hdec_aux₀, rfl⟩ := hdecInj ((L₀.E.get η).block.auxSorts a).head dec_aux₁ hdec_aux₁
            obtain ⟨hperm, hsrc⟩ := haux dec_aux₀ hdec_aux₀
            refine ⟨fun j => hperm j, ?_⟩
            simp only [IndBlockDecor.map, hsrc]
            rw [Metalean.Ctx.map, Tele.map_castEnd]
            congr 1
            change (Metalean.Ctx.substN _ _ _).map stepPre.sigs = _
            rw [ctx_map_substN, Ctx.map_instL]
            simp only [Inductive.auxParams_map]
            rfl
          exact hAuxLift (L₁.E.get (η.map stepPre.sigs)).block hblk
      · have hty' := hrhsTy.map stepPre
        rwa [publicRuleRedexPiType_map_env stepPre] at hty'
      · have hEq' := hrhsEq.map stepPre
        rw [publicRuleRedexCtx_map_env stepPre, publicRuleRedexRet_map_env stepPre,
          publicRuleSaturatedRedex_map_env stepPre, Expr.map_apps, Expr.map_wkClosed] at hEq'
        exact hEq'
  · -- Quot row
    intro q hk
    obtain ⟨η, h1, h2, h3, h4⟩ := hquot q hk
    exact ⟨η.map stepPre.sigs, fun h => by rw [h1 h]; rfl, fun h => by rw [h2 h]; rfl,
      fun h => by rw [h3 h]; rfl, fun h => by rw [h4 h]; rfl⟩

/-! #### 4b. New-Row `RowReadsAsC` Constructors & `WorldAgreesC` Step Extensions -/

/-- Lift `WorldAgreesC.reservedBuiltins` across an environment step when no previously-absent
reserved builtin (`Nat`, `Nat.zero`, `Nat.succ`, `Bool`) is newly introduced,
or handle newly introduced ones via explicit callbacks. -/
theorem reservedBuiltins_lift_step {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ : U32 → Prop}
    {L₀ L₁ : LogicalWorld}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hNatNew : ∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ natT : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr L₁.ζ 0 0, litN L₁.E L₁.B k = some t ∧ (L₁.E[.nil] ⊢ t : natT)))
    (hZeroNew : ∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.zero List.nil = some t)
    (hSuccNew : ∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.succ List.nil = some t)
    (hBoolNew : ∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Bool = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ boolT bt bf : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `Bool List.nil = some boolT ∧
        litC L₁.E L₁.B `Bool.true List.nil = some bt ∧
        litC L₁.E L₁.B `Bool.false List.nil = some bf ∧
        (L₁.E[.nil] ⊢ bt : boolT) ∧ (L₁.E[.nil] ⊢ bf : boolT)) :
    (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
      ∃ natT : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr L₁.ζ 0 0,
          litN L₁.E L₁.B k = some t ∧ (L₁.E[.nil] ⊢ t : natT))) ∧
    (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
      ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.zero List.nil = some t) ∧
    (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
      ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.succ List.nil = some t) ∧
    (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
      ∃ boolT bt bf : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `Bool List.nil = some boolT ∧
        litC L₁.E L₁.B `Bool.true List.nil = some bt ∧
        litC L₁.E L₁.B `Bool.false List.nil = some bf ∧
        (L₁.E[.nil] ⊢ bt : boolT) ∧ (L₁.E[.nil] ⊢ bf : boolT)) := by
  obtain ⟨rNat, rZero, rSucc, rBool⟩ := hL₀.reservedBuiltins
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d hr hd hs
    rcases hNatNew n d hr hd hs with ⟨hr0, d0, hd0, hs0⟩ | hnew
    · obtain ⟨natT, hnat, hk⟩ := rNat n d0 hr0 hd0 hs0
      refine ⟨natT.map stepPre.sigs, litC_map_env hext hnat, fun k => ?_⟩
      obtain ⟨t, ht, hty⟩ := hk k
      exact ⟨t.map stepPre.sigs, litN_map_env hext k ht, hty.map stepPre⟩
    · exact hnew
  · intro n d hr hd hs
    rcases hZeroNew n d hr hd hs with ⟨hr0, d0, hd0, hs0⟩ | hnew
    · obtain ⟨t, ht⟩ := rZero n d0 hr0 hd0 hs0
      exact ⟨t.map stepPre.sigs, litC_map_env hext ht⟩
    · exact hnew
  · intro n d hr hd hs
    rcases hSuccNew n d hr hd hs with ⟨hr0, d0, hd0, hs0⟩ | hnew
    · obtain ⟨t, ht⟩ := rSucc n d0 hr0 hd0 hs0
      exact ⟨t.map stepPre.sigs, litC_map_env hext ht⟩
    · exact hnew
  · intro n d hr hd hs
    rcases hBoolNew n d hr hd hs with ⟨hr0, d0, hd0, hs0⟩ | hnew
    · obtain ⟨boolT, bt, bf, hb, hbt, hbf, htyT, htyF⟩ := rBool n d0 hr0 hd0 hs0
      exact ⟨boolT.map stepPre.sigs, bt.map stepPre.sigs, bf.map stepPre.sigs,
        litC_map_env hext hb, litC_map_env hext hbt, litC_map_env hext hbf,
        htyT.map stepPre, htyF.map stepPre⟩
    · exact hnew

/-- Lift `WorldAgreesC.nativeSound` across an environment step: existing authorized `NatOp`
definitions lift automatically via `denoteCoord_map_env`/`litN_map_env`/`Defeq.map`; only newly
authorized `NatOp` definitions need an equation (discharged e.g. by `nativeSound_of_all_natOpEq`). -/
theorem nativeSound_lift_step {W₀ W₁ : World} {g₀ : GenContextC} {K₀ : U32 → Prop}
    {L₀ L₁ : LogicalWorld}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hNatStep : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → L₁.B.resolve cname = some occ → L₁.B.coord occ = some rc →
      (∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧ L₀.B.coord occ = some rc₀ ∧
        rc = rc₀.map stepPre.sigs) ∨
      ∃ (h' a' b' T r' : Expr L₁.ζ 0 0),
        denoteCoord L₁.E L₁.B rc List.nil = some h' ∧
        litN L₁.E L₁.B x = some a' ∧ litN L₁.E L₁.B y = some b' ∧
        (∀ z, r = .nat z → litN L₁.E L₁.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L₁.B.resolve bname = some bocc ∧ L₁.B.coord bocc = some brc ∧
            denoteCoord L₁.E L₁.B brc List.nil = some r') ∧
        (L₁.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)) :
    ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → L₁.B.resolve cname = some occ → L₁.B.coord occ = some rc →
      ∃ (h' a' b' T r' : Expr L₁.ζ 0 0),
        denoteCoord L₁.E L₁.B rc List.nil = some h' ∧
        litN L₁.E L₁.B x = some a' ∧ litN L₁.E L₁.B y = some b' ∧
        (∀ z, r = .nat z → litN L₁.E L₁.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L₁.B.resolve bname = some bocc ∧ L₁.B.coord bocc = some brc ∧
            denoteCoord L₁.E L₁.B brc List.nil = some r') ∧
        (L₁.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T) := by
  intro cname op x y r occ rc hcls hop hauth hres hresN hcoN
  rcases hNatStep cname op x y r occ rc hcls hop hauth hres hresN hcoN with
    ⟨rc₀, hcls0, hop0, hauth0, hres0, hresN0, hcoN0, rfl⟩ | hnew
  · obtain ⟨h', a', b', T, r', hh, ha, hb, hnat, hbool, heq⟩ :=
      hL₀.nativeSound cname op x y r occ rc₀ hcls0 hop0 hauth0 hres0 hresN0 hcoN0
    refine ⟨h'.map stepPre.sigs, a'.map stepPre.sigs, b'.map stepPre.sigs, T.map stepPre.sigs,
      r'.map stepPre.sigs, denoteCoord_map_env hext hh, litN_map_env hext x ha,
      litN_map_env hext y hb, fun z hz => litN_map_env hext z (hnat z hz), fun bn cls hr => ?_,
      heq.map stepPre⟩
    obtain ⟨bocc, brc, hbr, hbc, hbd⟩ := hbool bn cls hr
    exact ⟨bocc, brc.map stepPre.sigs, hext.resolve_mono _ _ hbr, hext.coord_mono _ _ hbc,
      denoteCoord_map_env hext hbd⟩
  · exact hnew

/-- **Master `WorldAgreesC` Step-Extension Theorem:** lifts `WorldAgreesC W₀ g₀ K₀ L₀` across an
environment prefix extension `stepPre : L₀.E.as ⟶ L₁.E.as`, `BindingTableExtends`, and monotonic
arenas; only newly resolved declarations need `RowReadsAsC L₁`, while all previously resolved rows
lift automatically via `rowReadsAsC_lift_step`. -/
theorem worldAgrees_extend_step {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ L₁ : LogicalWorld}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hnd : ∀ e nd, L₀.nodes e = some nd → L₁.nodes e = some nd)
    (hlev : ∀ l u, L₀.srcLevels l = some u → L₁.srcLevels l = some u)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι)) (dec₁ : IndBlockDecor L₁.E (η.map stepPre.sigs)),
      L₁.B.indDecor (η.map stepPre.sigs) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map stepPre)
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → L₁.B.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ RowReadsAsC L₁ d occ)
    (hResolveSafe : ∀ n occ, L₁.B.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, L₁.B.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => L₁.B.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, L₁.B.resolve n = some occ ∧ L₁.B.support sp = some occ
          else L₁.B.support sp = none
        | none => L₁.B.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → L₁.nodes e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, L₁.nodes e.val = some nd → W₁.node e = some nd)
    (hCtorKind : ∀ n d occ {ι} (η : Head L₁.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
      (c : Fin (ι.nctors sSort)),
      W₁.decl n = some d → L₁.B.resolve n = some occ → L₁.B.coord occ = some (.ctor η sSort c) →
      ∃ ind np nf, d.kind = .Constructor ind np nf)
    (hSrcLevels : ∀ l u, W₁.srcLevel l = some u → L₁.srcLevels l.val = some u)
    (hLevels : ∀ l u, W₁.level l = some u → RawUnivEval L₁.srcLevels l u)
    (hReserved :
      (∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
        ∃ natT : Expr L₁.ζ 0 0,
          litC L₁.E L₁.B `Nat List.nil = some natT ∧
          (∀ k : Nat, ∃ t : Expr L₁.ζ 0 0, litN L₁.E L₁.B k = some t ∧ (L₁.E[.nil] ⊢ t : natT))) ∧
      (∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
        ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.zero List.nil = some t) ∧
      (∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
        ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.succ List.nil = some t) ∧
      (∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
        ∃ boolT bt bf : Expr L₁.ζ 0 0,
          litC L₁.E L₁.B `Bool List.nil = some boolT ∧
          litC L₁.E L₁.B `Bool.true List.nil = some bt ∧
          litC L₁.E L₁.B `Bool.false List.nil = some bf ∧
          (L₁.E[.nil] ⊢ bt : boolT) ∧ (L₁.E[.nil] ⊢ bf : boolT)))
    (hNative : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → L₁.B.resolve cname = some occ → L₁.B.coord occ = some rc →
      ∃ (h' a' b' T r' : Expr L₁.ζ 0 0),
        denoteCoord L₁.E L₁.B rc List.nil = some h' ∧
        litN L₁.E L₁.B x = some a' ∧ litN L₁.E L₁.B y = some b' ∧
        (∀ z, r = .nat z → litN L₁.E L₁.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L₁.B.resolve bname = some bocc ∧ L₁.B.coord bocc = some brc ∧
            denoteCoord L₁.E L₁.B brc List.nil = some r') ∧
        (L₁.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T))
    (hPropProj : ∀ {ι : IndSig} (η : Head L₁.ζ (.inductive ι)) (dec : IndBlockDecor L₁.E η),
      L₁.B.indDecor η = some dec → Leap.SessionTheory.PropProjMotiveOKForDecor L₁.E L₁.pre η dec) :
    WorldAgreesC W₁ g₁ K₁ L₁ where
  declSound := fun n d occ hd hres => by
    rcases hDeclNew n d occ hd hres with ⟨hd0, hres0⟩ | hnew
    · exact rowReadsAsC_lift_step stepPre hext hnd hlev hdecInj (hL₀.declSound n d occ hd0 hres0)
    · exact hnew
  resolveSafe := hResolveSafe
  resolvesSafeFoot := hResolvesFoot
  spellingsAgree := hSpellings
  knownMatch := hKnown
  nodesAgree := hNodesAgree
  nodesAgreeInv := hNodesAgreeInv
  ctorCoordKind := hCtorKind
  srcLevelsAgree := hSrcLevels
  levelsAgree := hLevels
  reservedBuiltins := hReserved
  nativeSound := hNative
  propProjMotiveOK := hPropProj

/-- Lifts `WorldAgreesC.ctorCoordKind` across a prefix step `stepPre : L₀.E.as ⟶ L₁.E.as`:
existing declarations lift via `hext.coord_mono` + `hL₀.ctorCoordKind`, and only newly added
declarations need `hCtorNew`. -/
theorem ctorCoordKind_lift_step {W₀ W₁ : World} {g₀ : GenContextC} {K₀ : U32 → Prop}
    {L₀ L₁ : LogicalWorld}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hCtorSplit : ∀ n d occ {ι} (η : Head L₁.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
      (c : Fin (ι.nctors sSort)),
      W₁.decl n = some d → L₁.B.resolve n = some occ → L₁.B.coord occ = some (.ctor η sSort c) →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ ∧ ∃ rc₀, L₀.B.coord occ = some rc₀) ∨
      ∃ ind np nf, d.kind = .Constructor ind np nf) :
    ∀ n d occ {ι} (η : Head L₁.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
      (c : Fin (ι.nctors sSort)),
      W₁.decl n = some d → L₁.B.resolve n = some occ → L₁.B.coord occ = some (.ctor η sSort c) →
      ∃ ind np nf, d.kind = .Constructor ind np nf := by
  intro n d occ ι η sSort c hd hres hco
  rcases hCtorSplit n d occ η sSort c hd hres hco with ⟨hd0, hres0, rc₀, hco0⟩ | hnew
  · have hm := hext.coord_mono occ rc₀ hco0
    rw [hco] at hm
    cases rc₀ with
    | ctor η₀ s₀ c₀ =>
      exact hL₀.ctorCoordKind n d occ η₀ s₀ c₀ hd0 hres0 hco0
    | const _ _ _ | ind _ _ | recr _ _ | quotTy _ | quotMk _ | quotLift _ | quotInd _ =>
      simp [RoleCoord.map] at hm
  · exact hnew

private theorem propProjMotive_ctx_map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    (pre : E₀.as ⟶ E₁.as) {ι : IndSig} (η : Head ζ₀ (.inductive ι))
    (s : Fin ι.nsorts) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (empty : IsEmpty (Fin (ι.nindices s))) :
    ((E₀.get η).block.params{ls}.snoc (.ind η s ls Subst.id empty.elim)).map pre.sigs =
    (E₁.get (η.map pre.sigs)).block.params{ls}.snoc (.ind (η.map pre.sigs) s ls Subst.id empty.elim) := by
  have blockEq := congrArg Entry.block (Env.get_map pre η)
  rw [Entry.block_map] at blockEq
  have paramsEq : ((E₀.get η).block.params{ls}).map pre.sigs =
      (E₁.get (η.map pre.sigs)).block.params{ls} := by
    rw [blockEq, Metalean.Ctx.map_instL]
    rfl
  have indicesEq :
      (fun i => (empty.elim i : Expr ζ₀ ℓ ι.nparams).map pre.sigs) = empty.elim :=
    funext empty.elim
  exact congrArg₂ Metalean.Ctx.snoc paramsEq (congrArg (Expr.ind (η.map pre.sigs) s ls Subst.id) indicesEq)

/-- Lifts `WorldAgreesC.propProjMotiveOK` across a prefix step `stepPre : L₀.E.as ⟶ L₁.E.as`: an old head
keeps its mapped decoration, and its decorated clause maps along the step with `GenericProjOK` reflected back;
new decorated heads are supplied by `hHeadSplit`. -/
theorem propProjMotiveOK_lift_step {W₀ : World} {g₀ : GenContextC} {K₀ : U32 → Prop}
    {L₀ L₁ : LogicalWorld}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι)) (dec₁ : IndBlockDecor L₁.E (η.map stepPre.sigs)),
      L₁.B.indDecor (η.map stepPre.sigs) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map stepPre)
    (hReflect : ∀ {ι : IndSig} (η₀ : Head L₀.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
      (c : Fin (ι.nctors sSort)) (hi : IsEmpty (Fin (ι.nindices sSort)))
      {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (j : Fin (ι.ctors sSort c).nfields),
      GenericProjOK L₁.E (η₀.map stepPre.sigs) (Head.here.map L₁.pre.sigs) sSort c hi ls
        ((((L₁.E.get (η₀.map stepPre.sigs)).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
      GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
        ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j))
    (hHeadSplit : ∀ {ι : IndSig} (η : Head L₁.ζ (.inductive ι)) (dec : IndBlockDecor L₁.E η),
      L₁.B.indDecor η = some dec →
      (∃ η₀ : Head L₀.ζ (.inductive ι), η = η₀.map stepPre.sigs) ∨
      Leap.SessionTheory.PropProjMotiveOKForDecor L₁.E L₁.pre η dec) :
    ∀ {ι : IndSig} (η : Head L₁.ζ (.inductive ι)) (dec : IndBlockDecor L₁.E η),
      L₁.B.indDecor η = some dec → Leap.SessionTheory.PropProjMotiveOKForDecor L₁.E L₁.pre η dec := by
  intro ι η dec hdec
  rcases hHeadSplit η dec hdec with ⟨η₀, rfl⟩ | hnew
  · obtain ⟨dec₀, hdec₀, rfl⟩ := hdecInj η₀ dec hdec
    intro sSort c hi ℓ ls g hlv huniq
    have hblk : (L₁.E.get (η₀.map stepPre.sigs)).block = (L₀.E.get η₀).block.map stepPre.sigs := by
      have := Env.get_map stepPre η₀
      cases he : L₀.E.get η₀; rw [he] at this; exact congrArg Entry.block this
    have hlv₀ : (L₀.E.get η₀).block.level = .zero := by
      rw [hblk] at hlv; exact hlv
    have hU : (Head.here.map L₀.pre.sigs).map stepPre.sigs = Head.here.map L₁.pre.sigs := by
      rw [head_map_trans, ← hext.pre_sigs]
    have hCtxMap := propProjMotive_ctx_map stepPre η₀ sSort ls hi
    have hMotMap : ∀ fieldIdx,
        (canonicalProjMotive L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls Subst.id fieldIdx).map stepPre.sigs =
        canonicalProjMotive L₁.E (η₀.map stepPre.sigs) (Head.here.map L₁.pre.sigs) sSort c hi ls Subst.id fieldIdx := by
      intro fieldIdx
      rw [canonicalProjMotive_map stepPre, hU]; rfl
    have h0 := hL₀.propProjMotiveOK η₀ dec₀ hdec₀ sSort c hi ls g hlv₀ huniq
    dsimp only at h0 ⊢
    simp only [Leap.SessionTheory.decor_map_ctorPerm, Leap.SessionTheory.decor_map_srcFields] at h0 ⊢
    -- earlier certificates in `L₁` reflect to `L₀`
    have hearly : (∀ (j : Nat) (hjg : j < g.val) (f : Fin (ι.ctors sSort c).nfields),
        Leap.EndStatement.splitFields ((dec₀.ctorPerm (.inl sSort) c).toMeta ⟨j, by omega⟩) = .inl f →
        Leap.EndStatement.SrcFieldMentioned ((dec₀.srcFields (.inl sSort) c).map stepPre.sigs) j →
        GenericProjOK L₁.E (η₀.map stepPre.sigs) (Head.here.map L₁.pre.sigs) sSort c hi ls
          ((((L₁.E.get (η₀.map stepPre.sigs)).block.ctors sSort c).ordinary f).level{ls}) (.inl f)) →
        (∀ (j : Nat) (hjg : j < g.val) (f : Fin (ι.ctors sSort c).nfields),
        Leap.EndStatement.splitFields ((dec₀.ctorPerm (.inl sSort) c).toMeta ⟨j, by omega⟩) = .inl f →
        Leap.EndStatement.SrcFieldMentioned (dec₀.srcFields (.inl sSort) c) j →
        GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
          ((((L₀.E.get η₀).block.ctors sSort c).ordinary f).level{ls}) (.inl f)) :=
      fun h1 j hjg f hsplit hment =>
        hReflect η₀ sSort c hi ls f (h1 j hjg f hsplit
          ((Leap.SessionTheory.srcFieldMentioned_map_iff stepPre _ j).mpr hment))
    generalize Leap.EndStatement.splitFields ((dec₀.ctorPerm (.inl sSort) c).toMeta g) = fi at h0 ⊢
    cases fi with
    | inl f =>
      intro hprev
      have h1 := Defeq.map stepPre (h0 (hearly hprev))
      rw [hCtxMap, hMotMap] at h1
      have hlvf : (((L₁.E.get (η₀.map stepPre.sigs)).block.ctors sSort c).ordinary f).level =
          (((L₀.E.get η₀).block.ctors sSort c).ordinary f).level := by
        rw [hblk]; rfl
      change L₁.E[_] ⊢ _ : Expr.sort _ at h1
      rw [hlvf]
      exact h1
    | inr r =>
      intro hprev
      obtain ⟨u_r, h0'⟩ := h0 (hearly hprev)
      have h1 := Defeq.map stepPre h0'
      rw [hCtxMap, hMotMap] at h1
      exact ⟨u_r, h1⟩
  · exact hnew

/-- **Composed `WorldAgreesC` Step-Extension Theorem (`worldAgrees_extend_step` + all four
lift lemmas):** wires `reservedBuiltins_lift_step`, `nativeSound_lift_step`,
`ctorCoordKind_lift_step`, and `propProjMotiveOK_lift_step` directly into `worldAgrees_extend_step`,
so callers only supply new-declaration obligations for each step. -/
theorem worldAgrees_extend_step_lifted {W₀ W₁ : World} {g₀ g₁ : GenContextC} {K₀ K₁ : U32 → Prop}
    {L₀ L₁ : LogicalWorld}
    (hL₀ : WorldAgreesC W₀ g₀ K₀ L₀)
    (stepPre : L₀.E.as ⟶ L₁.E.as)
    (hext : BindingTableExtends L₀.B L₁.B stepPre)
    (hnd : ∀ e nd, L₀.nodes e = some nd → L₁.nodes e = some nd)
    (hlev : ∀ l u, L₀.srcLevels l = some u → L₁.srcLevels l = some u)
    (hdecInj : ∀ {ι : IndSig} (η : Head L₀.ζ (.inductive ι)) (dec₁ : IndBlockDecor L₁.E (η.map stepPre.sigs)),
      L₁.B.indDecor (η.map stepPre.sigs) = some dec₁ →
      ∃ dec₀ : IndBlockDecor L₀.E η, L₀.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map stepPre)
    (hDeclNew : ∀ n d occ, W₁.decl n = some d → L₁.B.resolve n = some occ →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ) ∨ RowReadsAsC L₁ d occ)
    (hResolveSafe : ∀ n occ, L₁.B.resolve n = some occ → ∃ d, W₁.decl n = some d ∧ d.Safe)
    (hResolvesFoot : ∀ n d, CFootprint W₁ g₁ K₁ n → W₁.decl n = some d → d.Safe →
      ∃ occ, L₁.B.resolve n = some occ)
    (hSpellings : ∀ sp ∈ fixedSpellings,
      match g₁.resolve sp with
      | none => L₁.B.support sp = none
      | some n =>
        match W₁.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, L₁.B.resolve n = some occ ∧ L₁.B.support sp = some occ
          else L₁.B.support sp = none
        | none => L₁.B.support sp = none)
    (hKnown : GenKnownMatch W₁ g₁)
    (hNodesAgree : ∀ e nd, W₁.node e = some nd → L₁.nodes e.val = some nd)
    (hNodesAgreeInv : ∀ e nd, L₁.nodes e.val = some nd → W₁.node e = some nd)
    (hSrcLevels : ∀ l u, W₁.srcLevel l = some u → L₁.srcLevels l.val = some u)
    (hLevels : ∀ l u, W₁.level l = some u → RawUnivEval L₁.srcLevels l u)
    (hCtorSplit : ∀ n d occ {ι} (η : Head L₁.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
      (c : Fin (ι.nctors sSort)),
      W₁.decl n = some d → L₁.B.resolve n = some occ → L₁.B.coord occ = some (.ctor η sSort c) →
      (W₀.decl n = some d ∧ L₀.B.resolve n = some occ ∧ ∃ rc₀, L₀.B.coord occ = some rc₀) ∨
      ∃ ind np nf, d.kind = .Constructor ind np nf)
    (hNatNew : ∀ n d, g₁.resolve `Nat = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ natT : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr L₁.ζ 0 0, litN L₁.E L₁.B k = some t ∧ (L₁.E[.nil] ⊢ t : natT)))
    (hNatZeroNew : ∀ n d, g₁.resolve `Nat.zero = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.zero = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.zero List.nil = some t)
    (hNatSuccNew : ∀ n d, g₁.resolve `Nat.succ = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Nat.succ = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ t : Expr L₁.ζ 0 0, litC L₁.E L₁.B `Nat.succ List.nil = some t)
    (hBoolNew : ∀ n d, g₁.resolve `Bool = some n → W₁.decl n = some d → d.Safe →
      (g₀.resolve `Bool = some n ∧ ∃ d₀, W₀.decl n = some d₀ ∧ d₀.Safe) ∨
      ∃ boolT bt bf : Expr L₁.ζ 0 0,
        litC L₁.E L₁.B `Bool List.nil = some boolT ∧
        litC L₁.E L₁.B `Bool.true List.nil = some bt ∧
        litC L₁.E L₁.B `Bool.false List.nil = some bf ∧
        (L₁.E[.nil] ⊢ bt : boolT) ∧ (L₁.E[.nil] ⊢ bf : boolT))
    (hNativeSplit : ∀ cname op x y r occ rc,
      W₁.ClassIs cname .Definition → W₁.natOp cname = some op → W₁.authorized cname →
      NativeResult W₁ op x y r → L₁.B.resolve cname = some occ → L₁.B.coord occ = some rc →
      (∃ rc₀, W₀.ClassIs cname .Definition ∧ W₀.natOp cname = some op ∧ W₀.authorized cname ∧
        NativeResult W₀ op x y r ∧ L₀.B.resolve cname = some occ ∧
        L₀.B.coord occ = some rc₀ ∧ rc = rc₀.map stepPre.sigs) ∨
      ∃ (h' a' b' T r' : Expr L₁.ζ 0 0),
        denoteCoord L₁.E L₁.B rc List.nil = some h' ∧
        litN L₁.E L₁.B x = some a' ∧ litN L₁.E L₁.B y = some b' ∧
        (∀ z, r = .nat z → litN L₁.E L₁.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L₁.B.resolve bname = some bocc ∧ L₁.B.coord bocc = some brc ∧
            denoteCoord L₁.E L₁.B brc List.nil = some r') ∧
        (L₁.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T))
    (hReflect : ∀ {ι : IndSig} (η₀ : Head L₀.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
      (c : Fin (ι.nctors sSort)) (hi : IsEmpty (Fin (ι.nindices sSort)))
      {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (j : Fin (ι.ctors sSort c).nfields),
      GenericProjOK L₁.E (η₀.map stepPre.sigs) (Head.here.map L₁.pre.sigs) sSort c hi ls
        ((((L₁.E.get (η₀.map stepPre.sigs)).block.ctors sSort c).ordinary j).level{ls}) (.inl j) →
      GenericProjOK L₀.E η₀ (Head.here.map L₀.pre.sigs) sSort c hi ls
        ((((L₀.E.get η₀).block.ctors sSort c).ordinary j).level{ls}) (.inl j))
    (hPropSplit : ∀ {ι : IndSig} (η : Head L₁.ζ (.inductive ι)) (dec : IndBlockDecor L₁.E η),
      L₁.B.indDecor η = some dec →
      (∃ η₀ : Head L₀.ζ (.inductive ι), η = η₀.map stepPre.sigs) ∨
      Leap.SessionTheory.PropProjMotiveOKForDecor L₁.E L₁.pre η dec) :
    WorldAgreesC W₁ g₁ K₁ L₁ :=
  worldAgrees_extend_step hL₀ stepPre hext hnd hlev hdecInj hDeclNew hResolveSafe hResolvesFoot
    hSpellings hKnown hNodesAgree hNodesAgreeInv
    (ctorCoordKind_lift_step hL₀ stepPre hext hCtorSplit)
    hSrcLevels hLevels
    (reservedBuiltins_lift_step hL₀ stepPre hext hNatNew hNatZeroNew hNatSuccNew hBoolNew)
    (nativeSound_lift_step hL₀ stepPre hext hNativeSplit)
    (propProjMotiveOK_lift_step hL₀ stepPre hext hdecInj hReflect hPropSplit)

/-- An axiom row reads at its coordinate whenever the entry there has the denoted type. -/
theorem rowReadsAsC_axiom {L : LogicalWorld} {d : DeclInfo} {occ : Occurrence}
    {hnd : d.params.Nodup} {ℓ : Nat} (eq : ℓ = d.params.length)
    {η : Head L.ζ (.const .axiom ℓ)} {u : Level ℓ} {A : Expr L.ζ ℓ 0}
    (kind : d.kind = .Axiom) (coord : L.B.coord occ = some (.const .axiom ℓ η))
    (ty : (L.E.get η).constType = A)
    (read : ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none)
      d.ty (eq ▸ A))
    (proj : ExprProjTeleOK L.E L.B L.nodes d.ty (eq ▸ A : Expr L.ζ d.params.length 0))
    (typed : L.E[.nil] ⊢ A : .sort u) : RowReadsAsC L d occ := by
  subst ℓ
  refine ⟨.const .axiom d.params.length η, hnd, A, u,
    coord, read, proj, typed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    refine ⟨.const η lsFun, ?_, ?_⟩
    · simp [denoteCoord, Leap.EndStatement.listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun typed
      have hconst := Defeq.constDF (E := L.E) (Γ := .nil) (η := η)
        (ls := lsFun) (l := u{lsFun})
        (by simpa [ty, Expr.wkClosed] using hinst)
      rw [← ty]
      simpa [Expr.wkClosed] using hconst
  · intro _ _ hk; rw [kind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [kind] at hk; cases hk
  · intro _ _ _ hk; rw [kind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [kind] at hk; cases hk
  · intro _ hk; rw [kind] at hk; cases hk

/-- `RowReadsAsC` for a newly admitted `Axiom` declaration at
`E₁ = E₀.snoc (.axiom ty₀)`, `rc = .const .axiom d.params.length .here`. -/
theorem rowReadsAsC_new_axiom {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {d : DeclInfo} {hnd : d.params.Nodup} {ty₀ : Expr ζ₀ d.params.length 0}
    {hE₁ : EnvWF (E₀.snoc (.axiom ty₀))} {pre₁ : punitEnv.as ⟶ (E₀.snoc (.axiom ty₀)).as}
    {B₁ : BindingTable (E₀.snoc (.axiom ty₀)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {occ : Occurrence} {u : Level d.params.length}
    (hKind : d.kind = .Axiom)
    (hco : B₁.coord occ = some (.const .axiom d.params.length .here))
    (htyD : ExprDenotes (E₀.snoc (.axiom ty₀)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty
      (ty₀.map (.step .refl)))
    (htyP : ExprProjTeleOK (E₀.snoc (.axiom ty₀)) B₁ nodes₁ d.ty (ty₀.map (.step .refl)))
    (htyTy : (E₀.snoc (.axiom ty₀))[.nil] ⊢ ty₀.map (.step .refl) : .sort u) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.const .axiom d.params.length))
      (E₀.snoc (.axiom ty₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  exact rowReadsAsC_axiom (hnd := hnd) (A := ty₀.map (.step .refl)) (u := u) rfl
    hKind hco rfl htyD htyP htyTy

/-- `RowReadsAsC` for a newly admitted `Opaque` declaration at
`E₁ = E₀.snoc (.opaque ty₀)`, `rc = .const .opaque d.params.length .here`. -/
theorem rowReadsAsC_new_opaque {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {d : DeclInfo} {hnd : d.params.Nodup} {ty₀ : Expr ζ₀ d.params.length 0}
    {hE₁ : EnvWF (E₀.snoc (.opaque ty₀))} {pre₁ : punitEnv.as ⟶ (E₀.snoc (.opaque ty₀)).as}
    {B₁ : BindingTable (E₀.snoc (.opaque ty₀)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {occ : Occurrence} {u : Level d.params.length}
    (hKind : d.kind = .Opaque)
    (hco : B₁.coord occ = some (.const .opaque d.params.length .here))
    (htyD : ExprDenotes (E₀.snoc (.opaque ty₀)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty
      (ty₀.map (.step .refl)))
    (htyP : ExprProjTeleOK (E₀.snoc (.opaque ty₀)) B₁ nodes₁ d.ty (ty₀.map (.step .refl)))
    (htyTy : (E₀.snoc (.opaque ty₀))[.nil] ⊢ ty₀.map (.step .refl) : .sort u) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.const .opaque d.params.length))
      (E₀.snoc (.opaque ty₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  refine ⟨.const .opaque d.params.length .here, hnd, ty₀.map (.step .refl), u,
    hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [denoteCoord, Leap.EndStatement.listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun htyTy
      simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using
        (Defeq.constDF (E := E₀.snoc (.opaque ty₀)) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := u{lsFun})
          (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinst))
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

/-- `RowReadsAsC` for a newly admitted safe `Definition` at
`E₁ = E₀.snoc (.def ty₀ v₀)`, `rc = .const .def d.params.length .here`, discharging both
constant typing (`Defeq.constDF`) and δ-unfolding (`Defeq.delta`). -/
theorem rowReadsAsC_new_def {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {d : DeclInfo} {hnd : d.params.Nodup}
    {val : U32} {hints}
    {ty₀ v₀ : Expr ζ₀ d.params.length 0}
    {hE₁ : EnvWF (E₀.snoc (.def ty₀ v₀))} {pre₁ : punitEnv.as ⟶ (E₀.snoc (.def ty₀ v₀)).as}
    {B₁ : BindingTable (E₀.snoc (.def ty₀ v₀)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {occ : Occurrence} {u : Level d.params.length}
    (hKind : d.kind = .Definition val hints)
    (hco : B₁.coord occ = some (.const .def d.params.length .here))
    (htyD : ExprDenotes (E₀.snoc (.def ty₀ v₀)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty
      (ty₀.map (.step .refl)))
    (htyP : ExprProjTeleOK (E₀.snoc (.def ty₀ v₀)) B₁ nodes₁ d.ty (ty₀.map (.step .refl)))
    (htyTy : (E₀.snoc (.def ty₀ v₀))[.nil] ⊢ ty₀.map (.step .refl) : .sort u)
    (hvD : ExprDenotes (E₀.snoc (.def ty₀ v₀)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) val
      (v₀.map (.step .refl)))
    (hvP : ExprProjTeleOK (E₀.snoc (.def ty₀ v₀)) B₁ nodes₁ val (v₀.map (.step .refl)))
    (hvTy : (E₀.snoc (.def ty₀ v₀))[.nil] ⊢ v₀.map (.step .refl) : ty₀.map (.step .refl)) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.const .def d.params.length))
      (E₀.snoc (.def ty₀ v₀)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  refine ⟨.const .def d.params.length .here, hnd, ty₀.map (.step .refl), u,
    hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    refine ⟨.const .here lsFun, ?_, ?_⟩
    · simp [denoteCoord, Leap.EndStatement.listToFinFun, hlen, lsFun]
    · have hinst := Defeq.instLevel lsFun htyTy
      simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using
        (Defeq.constDF (E := E₀.snoc (.def ty₀ v₀)) (Γ := .nil) (η := .here)
          (ls := lsFun) (l := u{lsFun})
          (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinst))
  · intro val' hints' hk _
    rw [hKind] at hk; cases hk
    refine ⟨v₀.map (.step .refl), hvD, hvP, hvTy, ?_⟩
    intro ℓ ls hlen t
    dsimp only
    let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    intro hdt
    simp only [denoteCoord, Leap.EndStatement.listToFinFun, hlen, ↓reduceDIte,
      Option.map_some, Option.some.injEq] at hdt
    subst hdt
    have hinstTy := Defeq.instLevel lsFun htyTy
    have hinstV := Defeq.instLevel lsFun hvTy
    simpa [Entry.constType, Entry.defValue, Entry.map, Env.get, Expr.wkClosed] using
      (Defeq.delta (E := E₀.snoc (.def ty₀ v₀)) (Γ := .nil) (η := .here)
        (ls := lsFun) (u := u{lsFun})
        (by simpa [Entry.constType, Entry.map, Env.get, Expr.wkClosed] using hinstTy)
        (by simpa [Entry.constType, Entry.defValue, Entry.map, Env.get, Expr.wkClosed] using hinstV))
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

/-- `RowReadsAsC` for any newly admitted quotient primitive (`Quot`, `Quot.mk`, `Quot.lift`,
`Quot.ind`) at head `η : Head L₁.ζ .quot`, using `quotHeadSpec_wf` + `HeadSpec.term_hasType`. -/
theorem rowReadsAsC_new_quot {L₁ : LogicalWorld} {d : DeclInfo} {hnd : d.params.Nodup}
    {occ : Occurrence} {q : String} {η : Head L₁.ζ .quot} {rc : RoleCoord (ζ := L₁.ζ)}
    {ty₀ : Expr L₁.ζ d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .Quot q)
    (hco : L₁.B.coord occ = some rc)
    (hqRole : (q = "type" → rc = .quotTy η) ∧ (q = "ctor" → rc = .quotMk η) ∧
      (q = "lift" → rc = .quotLift η) ∧ (q = "ind" → rc = .quotInd η))
    (hrcKind : ∃ qk : KQuotKind,
      (rc = .quotTy η ∧ qk = .type) ∨ (rc = .quotMk η ∧ qk = .mk) ∨
      (rc = .quotLift η ∧ qk = .lift) ∨ (rc = .quotInd η ∧ qk = .ind))
    (htyD : ExprDenotes L₁.E .all L₁.B L₁.nodes L₁.srcLevels d.params hnd .nil (fun _ => none) d.ty ty₀)
    (htyP : ExprProjTeleOK L₁.E L₁.B L₁.nodes d.ty ty₀)
    (htyTy : L₁.E[.nil] ⊢ ty₀ : .sort u)
    (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length) (qk : KQuotKind),
      ((rc = .quotTy η ∧ qk = .type) ∨ (rc = .quotMk η ∧ qk = .mk) ∨
       (rc = .quotLift η ∧ qk = .lift) ∨ (rc = .quotInd η ∧ qk = .ind)) →
      ∃ H : HeadSpec L₁.ζ ℓ,
        quotHeadSpec L₁.E η qk ls = some H ∧
        (L₁.E[.nil] ⊢ H.type ≡ ty₀{fun i : Param d.params.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
    RowReadsAsC L₁ d occ := by
  refine ⟨rc, hnd, ty₀, u, hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    obtain ⟨qk, hqk⟩ := hrcKind
    obtain ⟨H, hH, hEq⟩ := hHeadTy ls hlen qk hqk
    have ⟨hTele, hBody⟩ := quotHeadSpec_wf L₁.hE hH
    have hTm : L₁.E[.nil] ⊢ H.term : H.type := by
      simpa [Expr.wkClosed] using H.term_hasType (Γ := .nil) hTele hBody
    refine ⟨H.term, ?_, TypeEq.conv hEq hTm⟩
    rcases hqk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [denoteCoord, hH]
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro q' hk; rw [hKind] at hk; cases hk; exact ⟨η, hqRole⟩

/-- `RowReadsAsC` for a newly admitted primary inductive type former in `E₁ = E₀.snoc (.inductive I)`,
discharging coordinate typing directly from `admitted_ind_hasType`. -/
theorem rowReadsAsC_new_inductive {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {hE₁ : EnvWF (E₀.snoc (.inductive I))}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {d : DeclInfo} {hnd : d.params.Nodup} {occ : Occurrence}
    {sSort : Fin ι.nsorts}
    {np ni : Usize} {ctors : alloc.vec.Vec U32} {rec refl : Bool} {nst : Usize}
    {all : alloc.vec.Vec U32} {res idx : U32}
    {ty₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .Inductive np ni ctors rec refl nst all res idx)
    (hco : B₁.coord occ = some (.ind .here sSort))
    (hdec : ∃ dec : IndBlockDecor (E₀.snoc (.inductive I)) .here,
      B₁.indDecor .here = some dec ∧
      (∀ c : Fin (ι.nctors sSort), Leap.SessionTheory.RowFieldExchange (E₀.snoc (.inductive I)) .here dec (.inl sSort) c))
    (hArity : np.val = ι.nparams ∧ ni.val = ι.nindices sSort ∧ all.val.length = ι.nsorts)
    (hCtors : ∃ hct : ctors.val.length = ι.nctors sSort,
      ∀ (j : Nat) (hj : j < ctors.val.length),
        ∃ occC, B₁.resolve (ctors.val[j]'hj) = some occC ∧
          B₁.coord occC = some (.ctor .here sSort ⟨j, hct ▸ hj⟩))
    (hNoRec : rec = false →
      ι.nnested = 0 ∧ ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0)
    (hNonProp : ((E₀.snoc (.inductive I)).get .here).block.level ≠ .zero →
      (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
        ((((E₀.snoc (.inductive I)).get .here).block.ctors s' c).ordinary f).level ≤
          ((E₀.snoc (.inductive I)).get .here).block.level) ∧
      (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c).nrecFields),
        ∃ u_r : Level ι.nlevels,
          ((E₀.snoc (.inductive I))[((E₀.snoc (.inductive I)).get .here).block.params ++
            (((E₀.snoc (.inductive I)).get .here).block.ctors s' c).ordinaryTele] ⊢
              Metalean.Checker.Value.recFieldBaseType (E₀.snoc (.inductive I)) .here s' c r : .sort u_r) ∧
          u_r ≤ ((E₀.snoc (.inductive I)).get .here).block.level))
    (hResLvl : ∃ (u_res : Lvl) (hEq : ι.nlevels = d.params.length),
      RawUnivEval srcLevels₁ res u_res ∧
      LvlDenotes d.params u_res (hEq ▸ ((E₀.snoc (.inductive I)).get .here).block.level))
    (htyD : ExprDenotes (E₀.snoc (.inductive I)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty ty₀)
    (htyP : ExprProjTeleOK (E₀.snoc (.inductive I)) B₁ nodes₁ d.ty ty₀)
    (htyTy : (E₀.snoc (.inductive I))[.nil] ⊢ ty₀ : .sort u)
    (hTypeEq : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
      let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
      ∃ hnl : ls.length = ι.nlevels,
        (E₀.snoc (.inductive I))[.nil] ⊢
          (indHeadSpec (E₀.snoc (.inductive I)) .here sSort (fun i => ls[i.val]'(by have := i.isLt; omega))).type ≡
          ty₀{lsFun} typ) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.inductive ι))
      (E₀.snoc (.inductive I)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  obtain ⟨dec, hdecSome, htm⟩ := hdec
  refine ⟨.ind .here sSort, hnd, ty₀, u, hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    obtain ⟨hnl, hteq⟩ := hTypeEq ls hlen
    have hty := admitted_ind_hasType hE₁ (Γ := .nil) sSort (fun i => ls[i.val]'(by have := i.isLt; omega))
    simp only [Expr.wkClosed] at hty
    refine ⟨(indHeadSpec (E₀.snoc (.inductive I)) .here sSort (fun i => ls[i.val]'(by have := i.isLt; omega))).term, ?_,
      TypeEq.conv hteq hty⟩
    simp [denoteCoord, Leap.EndStatement.listToFinFun, hnl]
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro np' ni' ctors' rec' refl' nst' all' res' idx' hk
    rw [hKind] at hk; cases hk
    exact ⟨ι, .here, sSort, dec, rfl, hdecSome, hArity.1, hArity.2.1, hArity.2.2,
      hCtors, hNoRec, htm, hNonProp, hResLvl⟩
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

/-- `RowReadsAsC` for a newly admitted primary constructor in `E₁ = E₀.snoc (.inductive I)`,
discharging coordinate typing directly from `admitted_ctor_hasType`. -/
theorem rowReadsAsC_new_constructor {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {hE₁ : EnvWF (E₀.snoc (.inductive I))}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {d : DeclInfo} {hnd : d.params.Nodup} {occ occInd : Occurrence}
    {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {ind : U32} {np nf : Usize}
    {ty₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .Constructor ind np nf)
    (hco : B₁.coord occ = some (.ctor .here sSort c))
    (hIndRes : B₁.resolve ind = some occInd)
    (hIndCo : B₁.coord occInd = some (.ind .here sSort))
    (hArity : np.val = ι.nparams ∧ nf.val = ι.allCtorArity (.inl sSort) c)
    (hDec : ∃ dec : IndBlockDecor (E₀.snoc (.inductive I)) .here,
      B₁.indDecor .here = some dec ∧
      (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
        let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
        ∃ hnl : ls.length = ι.nlevels,
          let lsI : Fin ι.nlevels → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
          ((E₀.snoc (.inductive I))[((E₀.snoc (.inductive I)).get .here).block.params{lsI} ++
            (dec.srcFields (.inl sSort) c){lsI}] ⊢ ok) ∧
          (dec.ctorPerm (.inl sSort) c).TeleMatch
            (((((E₀.snoc (.inductive I)).get .here).block.ctors sSort c).fieldTele
              ((E₀.snoc (.inductive I)).get .here).block .here lsI .var).castEnd (Nat.add_assoc ..))
            ((dec.srcFields (.inl sSort) c){lsI}) ∧
          ((E₀.snoc (.inductive I))[.nil] ⊢
            (ctorHeadSpec (E₀.snoc (.inductive I)) .here sSort c lsI
              (dec.ctorPerm (.inl sSort) c) ((dec.srcFields (.inl sSort) c){lsI})).type ≡
            ty₀{lsFun} typ)))
    (hPropCtor : ((E₀.snoc (.inductive I)).get .here).block.level = .zero →
      (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hi : IsEmpty (Fin (ι.nindices sSort))) →
      ∀ dec, B₁.indDecor .here = some dec →
        ∃ (hEq : ι.nlevels = d.params.length),
          Leap.SessionTheory.WrittenCtorTele Layered.Session.index (E₀.snoc (.inductive I)) .here
            (Layered.Session.tableT B₁) (Layered.Session.nodesV nodes₁) d.ty sSort c hi dec (hEq ▸ ty₀))
    (htyD : ExprDenotes (E₀.snoc (.inductive I)) .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) d.ty ty₀)
    (htyP : ExprProjTeleOK (E₀.snoc (.inductive I)) B₁ nodes₁ d.ty ty₀)
    (htyTy : (E₀.snoc (.inductive I))[.nil] ⊢ ty₀ : .sort u) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.inductive ι))
      (E₀.snoc (.inductive I)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  obtain ⟨dec, hdecSome, hDecTy⟩ := hDec
  refine ⟨.ctor .here sSort c, hnd, ty₀, u, hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    obtain ⟨hnl, hfieldsOK, hmatch, hteq⟩ := hDecTy ls hlen
    let lsI : Fin ι.nlevels → Level ℓ := fun i => ls[i.val]'(by have := i.isLt; omega)
    have hty := admitted_ctor_hasType hE₁ (Γ := .nil) sSort c lsI
      (dec.ctorPerm (.inl sSort) c) ((dec.srcFields (.inl sSort) c){lsI})
      hfieldsOK hmatch
    simp only [Expr.wkClosed] at hty
    refine ⟨(ctorHeadSpec (E₀.snoc (.inductive I)) .here sSort c lsI
      (dec.ctorPerm (.inl sSort) c) ((dec.srcFields (.inl sSort) c){lsI})).term,
      ?_, TypeEq.conv hteq hty⟩
    simp [denoteCoord, hdecSome, Leap.EndStatement.listToFinFun, hnl, lsI]
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro ind' np' nf' hk
    rw [hKind] at hk; cases hk
    exact ⟨ι, .here, sSort, c, occInd, rfl, hIndRes, hIndCo, hArity.1, hArity.2, hPropCtor⟩
  · intro _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ hk; rw [hKind] at hk; cases hk

/-- `RowReadsAsC` for a newly admitted recursor (primary or auxiliary sort `sSort`) in
`E₁ = E₀.snoc (.inductive I)`. -/
theorem rowReadsAsC_new_recursor {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {hE₁ : EnvWF (E₀.snoc (.inductive I))}
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.inductive I)).as}
    {B₁ : BindingTable (E₀.snoc (.inductive I)) pre₁}
    {nodes₁ : Nat → Option expr_ast.Node} {srcLevels₁ : Nat → Option level_ast.Univ}
    {ps₁ : List U32} {hnodup₁ : ps₁.Nodup} {u₁ p₁ : Bool}
    {d : DeclInfo} {hnd : d.params.Nodup} {occ occInd : Occurrence}
    {sSort : ι.SortIdx} {dec : IndBlockDecor (E₀.snoc (.inductive I)) .here}
    {np ni nm nmin : Usize} {rules : alloc.vec.Vec env.Rule} {k : Bool} {ind : U32}
    {ty₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0} {u : Level d.params.length}
    (hKind : d.kind = .Recursor np ni nm nmin rules k ind)
    (hpsLen : d.params.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (hco : B₁.coord occ = some (.recr .here sSort))
    (hdecSome : B₁.indDecor .here = some dec)
    (hIndRes : B₁.resolve ind = some occInd)
    (hIndCo : match sSort with
      | .inl s => B₁.coord occInd = some (.ind .here s)
      | .inr a =>
        let aux := ((E₀.snoc (.inductive I)).get .here).block.auxSorts a
        B₁.coord occInd = some (.ind aux.head aux.sort))
    (hArity : np.val = ι.nparams ∧ ni.val = ι.allNindices sSort ∧
      nm.val = ι.nsorts + ι.nnested ∧ nmin.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors)
    (hkProp : k = true →
      (∀ ν, ((E₀.snoc (.inductive I)).get .here).block.level.eval ν = 0) ∧
      ι.nsorts = 1 ∧ ι.nnested = 0 ∧
      ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
        ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0)
    (hRules :
      let E₁ := E₀.snoc (.inductive I)
      let ls : Fin ι.nlevels → Level d.params.length := fun j =>
        if hop : dec.onlyProp then .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        else .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
      let l : Level d.params.length :=
        if hop : dec.onlyProp then .zero else .param ⟨0, by simp [hop] at hpsLen; omega⟩
      ∀ r ∈ rules.val,
        ∃ (c : Fin (ι.allNctors sSort)) (occC : Occurrence)
          (rhs₀ : Expr (ζ₀.snoc (.inductive ι)) d.params.length 0),
          r.nfields.val = ι.allCtorArity sSort c ∧
          B₁.resolve r.ctor = some occC ∧
          (match sSort, c with
           | .inl s, c => B₁.coord occC = some (.ctor .here s c)
           | .inr a, c =>
             let aux := (E₁.get .here).block.auxSorts a
             let c_aux := c.cast aux.nctors_eq.symm
             B₁.coord occC = some (.ctor aux.head aux.sort c_aux) ∧
             ∀ dec_aux, B₁.indDecor aux.head = some dec_aux →
               (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                 ((dec.ctorPerm (.inr a) c).toMeta j).val =
                   ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                     have hj := j.isLt; have h := aux.ctorArity_eq c
                     dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                     omega⟩).val) ∧
               (dec.srcFields (.inr a) c =
                 (Metalean.Ctx.substN ((E₁.get .here).block.auxParams .here a Level.param .var)
                   (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                   ((dec_aux.srcFields (.inl aux.sort) c_aux){(E₁.get .here).block.auxLevels a Level.param})).castEnd
                   (by
                     have h := aux.ctorArity_eq c
                     dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                     omega))) ∧
          ExprDenotes E₁ .all B₁ nodes₁ srcLevels₁ d.params hnd .nil (fun _ => none) r.rhs rhs₀ ∧
          ExprProjTeleOK E₁ B₁ nodes₁ r.rhs rhs₀ ∧
          (E₁[.nil] ⊢ rhs₀ : Leap.EndStatement.publicRuleRedexPiType E₁ .here ls l dec sSort c) ∧
          (E₁[Leap.EndStatement.publicRuleRedexCtx E₁ .here ls l dec sSort c] ⊢
            rhs₀.wkClosed.apps (fun v => .var v) ≡
              Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec sSort c :
            Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec sSort c))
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
      let H := Leap.EndStatement.recrHeadSpecWithPerm E₁ .here sSort lsI l dec
      (E₁[H.tele] ⊢ ok) ∧ (E₁[H.tele] ⊢ H.body : H.ret) ∧ (E₁[.nil] ⊢ H.type ≡ ty₀{lsFun} typ)) :
    RowReadsAsC (LogicalWorld.mk (ζ₀.snoc (.inductive ι))
      (E₀.snoc (.inductive I)) hE₁ pre₁ B₁ nodes₁ srcLevels₁ ps₁ hnodup₁ u₁ p₁) d occ := by
  refine ⟨.recr .here sSort, hnd, ty₀, u, hco, htyD, htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    dsimp only
    obtain ⟨hTele, hBody, hteq⟩ := hRecSpecTy ls hlen
    let E₁ := E₀.snoc (.inductive I)
    let lsI : Fin ι.nlevels → Level ℓ := fun j =>
      if hop : dec.onlyProp then ls[j.val]'(by have := j.isLt; simp [hop] at hpsLen; omega)
      else ls[j.val + 1]'(by have := j.isLt; simp [hop] at hpsLen; omega)
    let l : Level ℓ :=
      if hop : dec.onlyProp then .zero else ls[0]'(by simp [hop] at hpsLen; omega)
    let H := Leap.EndStatement.recrHeadSpecWithPerm E₁ .here sSort lsI l dec
    have hty : E₁[.nil] ⊢ H.term : H.type := by
      simpa [Expr.wkClosed] using H.term_hasType (Γ := .nil) hTele hBody
    refine ⟨H.term, ?_, TypeEq.conv hteq hty⟩
    by_cases hop : dec.onlyProp = true
    · have hlenI : ls.length = ι.nlevels := by simp [hop] at hpsLen; omega
      simp [denoteCoord, hdecSome, hop, Leap.EndStatement.listToFinFun, hlenI, H, E₁, lsI, l]
    · have hfalse : dec.onlyProp = false := Bool.eq_false_iff.mpr hop
      have hlenP : ls.length = ι.nlevels + 1 := by simp [hfalse] at hpsLen; omega
      cases ls with
      | nil => simp at hlenP
      | cons l0 rest =>
        have hlenR : rest.length = ι.nlevels := by simp at hlenP; omega
        simp [denoteCoord, hdecSome, hfalse, Leap.EndStatement.listToFinFun, hlenR, H, E₁, lsI, l]
  · intro _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ _ _ _ _ _ _ hk; rw [hKind] at hk; cases hk
  · intro _ _ _ hk; rw [hKind] at hk; cases hk
  · intro np' ni' nm' nmin' rules' k' ind' hk
    rw [hKind] at hk; cases hk
    refine ⟨ι, .here, sSort, dec, occInd, hpsLen, rfl, hdecSome, hIndRes, ?_,
      hArity.1, hArity.2.1, hArity.2.2.1, hArity.2.2.2, hkProp, ?_⟩
    · cases sSort <;> exact hIndCo
    · cases sSort <;> exact hRules
  · intro _ hk; rw [hKind] at hk; cases hk

private theorem recr_subst_public_slots {ζ : Sigs} {ι : IndSig} {ℓ n : Nat}
    (η : Head ζ (.inductive ι)) (sort : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (mins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr ζ ℓ (ι.recrEnd sort))
    (prefixVars : Fin ι.casesEnd → Expr ζ ℓ n)
    (indices : Fin (ι.allNindices sort) → Expr ζ ℓ n) (major : Expr ζ ℓ n) :
    let args : Subst ζ ℓ (ι.recrEnd sort) n := Fin.snoc (Fin.append prefixVars indices) major
    let params := fun q : Fin ι.nparams =>
      prefixVars ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let motives := fun t : ι.SortIdx =>
      match t with
      | .inl j => prefixVars ⟨ι.nparams + j.val, by have := j.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr j => prefixVars ⟨ι.nparams + ι.nsorts + j.val, by have := j.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    (Expr.recr η sort ls l
      (fun p => .var (IndSig.RecrBinder.param (s := sort) p).resolve)
      (fun t => .var (IndSig.RecrBinder.motive (s := sort) t).resolve) mins
      (fun i => .var (IndSig.RecrBinder.index (s := sort) i).resolve)
      (.var (IndSig.RecrBinder.major (s := sort)).resolve)).subst args =
    Expr.recr η sort ls l params motives (fun t c => (mins t c).subst args) indices major := by
  intro args params motives
  have hArgParam : ∀ q : Fin ι.nparams, args (IndSig.RecrBinder.param (s := sort) q).resolve = prefixVars ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩ := by
    intro q
    have hlt : q.val < ι.casesEnd := by
      have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
    have h1 : (IndSig.RecrBinder.param (s := sort) q).resolve =
        Fin.castSucc (Fin.castAdd (ι.allNindices sort) ⟨q.val, hlt⟩) := by
      ext; simp [IndSig.RecrBinder.resolve]
    rw [h1]; dsimp only [args]; rw [Fin.snoc_castSucc, Fin.append_left]
  have hArgMotive : ∀ t : ι.SortIdx, args (IndSig.RecrBinder.motive (s := sort) t).resolve = (match t with
      | .inl j => prefixVars ⟨ι.nparams + j.val, by have := j.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr j => prefixVars ⟨ι.nparams + ι.nsorts + j.val, by have := j.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩) := by
    intro t
    cases t with
    | inl s₀ =>
      have hlt : ι.nparams + s₀.val < ι.casesEnd := by
        have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h1 : (IndSig.RecrBinder.motive (s := sort) (.inl s₀)).resolve =
          Fin.castSucc (Fin.castAdd (ι.allNindices sort) ⟨ι.nparams + s₀.val, hlt⟩) := by
        ext; simp [IndSig.RecrBinder.resolve]
      rw [h1]; dsimp only [args]; rw [Fin.snoc_castSucc, Fin.append_left]
    | inr a =>
      have hlt : ι.nparams + ι.nsorts + a.val < ι.casesEnd := by
        have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega
      have h1 : (IndSig.RecrBinder.motive (s := sort) (.inr a)).resolve =
          Fin.castSucc (Fin.castAdd (ι.allNindices sort) ⟨ι.nparams + ι.nsorts + a.val, hlt⟩) := by
        ext; simp [IndSig.RecrBinder.resolve]
      rw [h1]; dsimp only [args]; rw [Fin.snoc_castSucc, Fin.append_left]
  have hArgIndex : ∀ i : Fin (ι.allNindices sort),
      args (IndSig.RecrBinder.index (s := sort) i).resolve = indices i := by
    intro i
    have h1 : (IndSig.RecrBinder.index (s := sort) i).resolve =
        Fin.castSucc (Fin.natAdd ι.casesEnd i) := by
      ext; simp [IndSig.RecrBinder.resolve]
    rw [h1]; dsimp only [args]; rw [Fin.snoc_castSucc, Fin.append_right]
  have hArgMajor : args (IndSig.RecrBinder.major (s := sort)).resolve = major := by
    have h1 : (IndSig.RecrBinder.major (s := sort)).resolve = Fin.last (ι.casesEnd + ι.allNindices sort) := by
      ext; simp [IndSig.RecrBinder.resolve]
    rw [h1]; dsimp only [args]; rw [Fin.snoc_last]
  change Expr.recr η sort ls l
      (fun p => args (IndSig.RecrBinder.param (s := sort) p).resolve)
      (fun t => args (IndSig.RecrBinder.motive (s := sort) t).resolve)
      (fun t c => (mins t c).subst args)
      (fun i => args (IndSig.RecrBinder.index (s := sort) i).resolve)
      (args (IndSig.RecrBinder.major (s := sort)).resolve) = _
  rw [funext hArgParam, funext hArgMotive, funext hArgIndex, hArgMajor]

/-- **Primary Public-Order Computation-Rule Soundness (`admitted_iota_sound`):** reduces
`publicRuleSaturatedRedex E₁ .here ls l dec (.inl s) c` via `HeadSpec.term_saturate_defeq` +
`admitted_iota_sound` directly to `B.iotaRhs` at `publicRuleRedexRet`. -/
theorem publicRule_iota_sound_primary {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hE₁ : EnvWF (E₀.snoc (.inductive I)))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    let E₁ := E₀.snoc (.inductive I)
    let B := (E₁.get .here).block
    let Γ := Leap.EndStatement.publicRuleRedexCtx E₁ .here ls l dec (.inl s) c
    let arity := ι.allCtorArity (.inl s) c
    let p := dec.ctorPerm (.inl s) c
    let ps' : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let ms' : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) := fun
      | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.ctors s c).nfields → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.ctors s c).nrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) := fun r =>
      .var ⟨ι.casesEnd + (p.toLean ⟨(ι.ctors s c).nfields + r.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val,
        by have := (p.toLean ⟨(ι.ctors s c).nfields + r.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).isLt; omega⟩
    let is := fun i => E₁.allTargetIndex .here ls ps' (.inl s) c fds i
    let ctorApp : Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) := .ctor .here s c ls ps' fds recFds
    let prefixVars : Fin ι.casesEnd → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) :=
      fun v => .var ⟨v.val, by omega⟩
    let args : Fin (ι.recrEnd (.inl s)) → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) :=
      Fin.snoc (Fin.append prefixVars is) ctorApp
    let adaptMins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) :=
      fun t c₁ =>
        let nIhs := ι.allCtorNIhs t c₁
        let caseTele := E₁.allCaseTele .here ls
          (fun q => .var (IndSig.RecrBinder.param (s := .inl s) q).resolve)
          (fun t' => .var (IndSig.RecrBinder.motive (s := .inl s) t').resolve) t c₁
        let minorVar : Expr (ζ₀.snoc (.inductive ι)) ℓ
            (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) :=
          .var ⟨(IndSig.RecrBinder.case (s := .inl s) t c₁).resolve.val,
            by have h := (IndSig.RecrBinder.case (s := .inl s) t c₁).resolve.isLt; omega⟩
        let pubFieldArgs : Fin (ι.allCtorArity t c₁) → Expr (ζ₀.snoc (.inductive ι)) ℓ
            (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun j =>
          let pos := (dec.ctorPerm t c₁).toMeta j
          .var ⟨ι.recrEnd (.inl s) + pos.val, by have := pos.isLt; dsimp [IndSig.allCtorArity] at *; omega⟩
        let pubIhArgs : Fin nIhs → Expr (ζ₀.snoc (.inductive ι)) ℓ
            (ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun k =>
          let coreIdx := Leap.EndStatement.publicIhCoreIdx dec t c₁ k
          .var ⟨ι.recrEnd (.inl s) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + coreIdx.val,
            by have := coreIdx.isLt; omega⟩
        (caseTele.lam ((minorVar.apps pubFieldArgs).apps pubIhArgs)).subst args
    (E₁[Γ] ⊢ ok) →
    B.RecAllowed ls l →
    (E₁[Γ] ⊢ Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inl s) c :
      Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c) →
    (∀ q, E₁[Γ] ⊢ ps' q : B.paramType ls ps' q) →
    (∀ t, E₁[Γ] ⊢ ms' t : E₁.allMotiveType .here ls ps' l t) →
    (∀ t c₁, E₁[Γ] ⊢ adaptMins t c₁ : E₁.allCaseFnType .here ls ps' ms' t c₁) →
    (∀ f, E₁[Γ] ⊢ fds f :
      ((B.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps' fun prev : Fin f.val => fds (prev.castLE f.isLt.le))) →
    (∀ f, E₁[Γ] ⊢ recFds f :
      ((B.ctors s c).recursive f).instantiatedType B .here ls ps' (Fin.append ps' fds)) →
    (E₁[Γ] ⊢ Fin.append ps' fds ⊣ (B.params ++ (B.ctors s c).ordinaryTele){ls}) →
    (E₁[Γ] ⊢ B.iotaType .here ls ps' ms' s c fds recFds : .sort l) →
    E₁[Γ] ⊢ Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inl s) c ≡
      B.iotaRhs .here ls l ps' ms' adaptMins s c fds recFds :
      Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c := by
  intro E₁ B Γ arity p ps' ms' fds recFds is ctorApp prefixVars args adaptMins
    hΓ hallow hRedexTy hps hms hmins hfds hrecFds hσ hres
  let H := Leap.EndStatement.recrHeadSpecWithPerm E₁ .here (.inl s) ls l dec
  have hAppsEq : Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inl s) c =
      H.term.wkClosed.apps args := by
    rw [Expr.apps_last]
    have h1 : (fun i : Fin (ι.casesEnd + ι.allNindices (.inl s)) => args i.castSucc) =
        Fin.append prefixVars is := by
      funext i; exact Fin.snoc_castSucc ..
    rw [h1]
    have h2 : args (Fin.last (ι.casesEnd + ι.allNindices (.inl s))) = ctorApp := Fin.snoc_last ..
    rw [h2, Expr.apps_append]
    rfl
  have hBeta : E₁[Γ] ⊢ Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inl s) c ≡
      H.body.subst args : Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inl s) c := by
    rw [hAppsEq]
    exact H.term_saturate_defeq hE₁ hΓ (hAppsEq ▸ hRedexTy)
  have hBodyEq : H.body.subst args =
      B.iotaLhs .here ls l ps' ms' adaptMins s c fds recFds := by
    exact recr_subst_public_slots .here (.inl s) ls l _ prefixVars is ctorApp
  have hIota := admitted_iota_sound hE₁ s c ls l ps' ms' adaptMins fds recFds
    hΓ hallow hps hms hmins hfds hrecFds hσ hres
  rw [hBodyEq] at hBeta
  exact hBeta.trans hIota

/-- **Auxiliary Public-Order Computation-Rule Soundness (`admitted_auxIota_sound`):** reduces
`publicRuleSaturatedRedex E₁ .here ls l dec (.inr a) c` via `HeadSpec.term_saturate_defeq` +
`admitted_auxIota_sound` directly to `B.auxIotaRhs` at `publicRuleRedexRet`. -/
theorem publicRule_iota_sound_aux {ζ₀ : Sigs} {ι : IndSig} {E₀ : Env ζ₀} {I : Inductive ζ₀ ι}
    (hE₁ : EnvWF (E₀.snoc (.inductive I)))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (dec : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (a : Fin ι.nnested) (c : Fin (ι.auxNctors a)) :
    let E₁ := E₀.snoc (.inductive I)
    let B := (E₁.get .here).block
    let aux := B.auxSorts a
    let I_a := (E₁.get aux.head).block
    let c' := c.cast aux.nctors_eq.symm
    let Γ := Leap.EndStatement.publicRuleRedexCtx E₁ .here ls l dec (.inr a) c
    let arity := ι.allCtorArity (.inr a) c
    let p := dec.ctorPerm (.inr a) c
    let ps' : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) :=
      fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let ms' : ι.SortIdx → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) := fun
      | .inl s₀ => .var ⟨ι.nparams + s₀.val, by have := s₀.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
      | .inr b => .var ⟨ι.nparams + ι.nsorts + b.val, by have := b.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    let fds : Fin (ι.auxCtors a c).ctorNfields → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) := fun f =>
      .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).val,
        by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields]; omega⟩).isLt; omega⟩
    let recFds : Fin (ι.auxCtors a c).ctorNrecFields → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) := fun r =>
      .var ⟨ι.casesEnd + (p.toLean ⟨(ι.auxCtors a c).ctorNfields + r.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).val,
        by have := (p.toLean ⟨(ι.auxCtors a c).ctorNfields + r.val, by dsimp [arity, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields]; omega⟩).isLt; omega⟩
    let is := fun i => E₁.allTargetIndex .here ls ps' (.inr a) c fds i
    let h := aux.ctorArity_eq c
    let ctorApp : Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) :=
      .ctor aux.head aux.sort c' (B.auxLevels a ls) (B.auxParams .here a ls ps')
        (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
    let prefixVars : Fin ι.casesEnd → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) :=
      fun v => .var ⟨v.val, by omega⟩
    let args : Fin (ι.recrEnd (.inr a)) → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) :=
      Fin.snoc (Fin.append prefixVars is) ctorApp
    let adaptMins : (t : ι.SortIdx) → Fin (ι.allNctors t) → Expr (ζ₀.snoc (.inductive ι)) ℓ (ι.casesEnd + arity) :=
      fun t c₁ =>
        let nIhs := ι.allCtorNIhs t c₁
        let caseTele := E₁.allCaseTele .here ls
          (fun q => .var (IndSig.RecrBinder.param (s := .inr a) q).resolve)
          (fun t' => .var (IndSig.RecrBinder.motive (s := .inr a) t').resolve) t c₁
        let minorVar : Expr (ζ₀.snoc (.inductive ι)) ℓ
            (ι.recrEnd (.inr a) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) :=
          .var ⟨(IndSig.RecrBinder.case (s := .inr a) t c₁).resolve.val,
            by have h := (IndSig.RecrBinder.case (s := .inr a) t c₁).resolve.isLt; omega⟩
        let pubFieldArgs : Fin (ι.allCtorArity t c₁) → Expr (ζ₀.snoc (.inductive ι)) ℓ
            (ι.recrEnd (.inr a) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun j =>
          let pos := (dec.ctorPerm t c₁).toMeta j
          .var ⟨ι.recrEnd (.inr a) + pos.val, by have := pos.isLt; dsimp [IndSig.allCtorArity] at *; omega⟩
        let pubIhArgs : Fin nIhs → Expr (ζ₀.snoc (.inductive ι)) ℓ
            (ι.recrEnd (.inr a) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + nIhs) := fun k =>
          let coreIdx := Leap.EndStatement.publicIhCoreIdx dec t c₁ k
          .var ⟨ι.recrEnd (.inr a) + ι.allCtorNfields t c₁ + ι.allCtorNrecFields t c₁ + coreIdx.val,
            by have := coreIdx.isLt; omega⟩
        (caseTele.lam ((minorVar.apps pubFieldArgs).apps pubIhArgs)).subst args
    (E₁[Γ] ⊢ ok) →
    B.RecAllowed ls l →
    (E₁[Γ] ⊢ Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inr a) c :
      Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inr a) c) →
    (∀ q, E₁[Γ] ⊢ ps' q : B.paramType ls ps' q) →
    (∀ t, E₁[Γ] ⊢ ms' t : E₁.allMotiveType .here ls ps' l t) →
    (∀ t c₁, E₁[Γ] ⊢ adaptMins t c₁ : E₁.allCaseFnType .here ls ps' ms' t c₁) →
    (∀ f : Fin (ι.auxCtors a c).ctorNfields, E₁[Γ] ⊢ fds f :
      ((I_a.ctors aux.sort c').ordinary (f.cast h.1.symm)).type{B.auxLevels a ls}.subst
        (Fin.append (B.auxParams .here a ls ps') fun prev : Fin f.val => fds (prev.castLE f.isLt.le))) →
    (∀ f : Fin (ι.auxCtors a c).ctorNrecFields, E₁[Γ] ⊢ recFds f :
      ((I_a.ctors aux.sort c').recursive (f.cast h.2.symm)).instantiatedType
        I_a aux.head (B.auxLevels a ls) (B.auxParams .here a ls ps')
        (Fin.append (B.auxParams .here a ls ps') fun g => fds (g.cast h.1))) →
    E₁[Γ] ⊢ Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inr a) c ≡
      B.auxIotaRhs .here ls l ps' ms' adaptMins a c fds recFds :
      Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inr a) c := by
  intro E₁ B aux I_a c' Γ arity p ps' ms' fds recFds is h ctorApp prefixVars args adaptMins
    hΓ hallow hRedexTy hps hms hmins hfds hrecFds
  let H := Leap.EndStatement.recrHeadSpecWithPerm E₁ .here (.inr a) ls l dec
  have hAppsEq : Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inr a) c =
      H.term.wkClosed.apps args := by
    rw [Expr.apps_last]
    have h1 : (fun i : Fin (ι.casesEnd + ι.allNindices (.inr a)) => args i.castSucc) =
        Fin.append prefixVars is := by
      funext i; exact Fin.snoc_castSucc ..
    rw [h1]
    have h2 : args (Fin.last (ι.casesEnd + ι.allNindices (.inr a))) = ctorApp := Fin.snoc_last ..
    rw [h2, Expr.apps_append]
    rfl
  have hBeta : E₁[Γ] ⊢ Leap.EndStatement.publicRuleSaturatedRedex E₁ .here ls l dec (.inr a) c ≡
      H.body.subst args : Leap.EndStatement.publicRuleRedexRet E₁ .here ls dec (.inr a) c := by
    rw [hAppsEq]
    exact H.term_saturate_defeq hE₁ hΓ (hAppsEq ▸ hRedexTy)
  have hBodyEq : H.body.subst args =
      E₁.auxIotaLhs .here ls l ps' ms' adaptMins a c fds recFds := by
    exact recr_subst_public_slots .here (.inr a) ls l _ prefixVars is ctorApp
  have hIota := admitted_auxIota_sound hE₁ a c ls l ps' ms' adaptMins fds recFds
    hΓ hallow hps hms hmins hfds hrecFds
  rw [hBodyEq] at hBeta
  exact hBeta.trans hIota

/-- Helper: build a `U32 → Nat` valuation matching `ν : Param ps.length → Nat` on duplicate-free `ps`. -/
theorem exists_u32_valuation {ps : List U32} (hnd : ps.Nodup) (ν : Param ps.length → Nat) :
    ∃ φ : U32 → Nat, ∀ i : Param ps.length, φ (ps[i.val]'i.isLt) = ν i := by
  classical
  refine ⟨fun u => if h : ∃ i : Param ps.length, ps[i.val] = u then ν h.choose else 0, fun i => ?_⟩
  have hex : ∃ j : Param ps.length, ps[j.val] = ps[i.val] := ⟨i, rfl⟩
  simp only [hex, ↓reduceDIte]
  congr 1
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hex.choose_spec)

theorem lvlDenotes_eval_eq {ps : List U32} (hnd : ps.Nodup) {ul : Lvl}
    {lv₁ lv₂ : Level ps.length}
    (h1 : LvlDenotes ps ul lv₁) (h2 : LvlDenotes ps ul lv₂) :
    ∀ ν : Param ps.length → Nat, lv₁.eval ν = lv₂.eval ν := by
  intro ν
  obtain ⟨φ, hφ⟩ := exists_u32_valuation hnd ν
  rw [← h1 ν φ hφ, h2 ν φ hφ]

theorem ctxEquiv_append_right {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {P : Level ℓ → Prop} {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 a} {Δ : Metalean.Ctx ζ ℓ a b}
    (hEq : CtxEquiv E Γ₁ Γ₂) (hΔ : TeleWF E P Γ₁ Δ) :
    CtxEquiv E (Γ₁ ++ Δ) (Γ₂ ++ Δ) := by
  induction Δ with
  | nil => exact hEq
  | snoc Δ₀ B ih =>
    cases hΔ with
    | snoc hpre hB =>
      obtain ⟨_, _, hBu⟩ := hB
      exact .snoc (ih hpre) (TypeEq.ofDefEq hBu)

theorem teleWF_ctxOK {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} {P : Level ℓ → Prop}
    {Γ : Metalean.Ctx ζ ℓ 0 a} {Δ : Metalean.Ctx ζ ℓ a b}
    (hΓ : E[Γ] ⊢ ok) (hΔ : TeleWF E P Γ Δ) : E[Γ ++ Δ] ⊢ ok := by
  induction hΔ with
  | nil => exact hΓ
  | snoc _ hA ih =>
    obtain ⟨u, _, hAu⟩ := hA
    exact .snoc ih ⟨u, hAu⟩

theorem teleWF_ctxOK_nil {ζ : Sigs} {E : Env ζ} {ℓ m : Nat} {P : Level ℓ → Prop}
    {Δ : Metalean.Ctx ζ ℓ 0 m} (hΔ : TeleWF E P .nil Δ) : E[Δ] ⊢ ok := by
  have h := teleWF_ctxOK .nil hΔ
  rwa [Tele.nil_append] at h

theorem splitTele0Aux_fst_castEnd_eq {ζ : Sigs} {ℓ p q m₁ m₂ : Nat}
    (h12 : m₁ = m₂) (hm : m₂ = p + q) (Δ : Metalean.Ctx ζ ℓ 0 m₁) :
    (splitTele0Aux (p := p) hm (Δ.castEnd h12)).1 = (splitTele0Aux (p := p) (h12.trans hm) Δ).1 := by
  subst h12; rfl

theorem splitTele0Aux_fst_q_eq {ζ : Sigs} {ℓ p q₁ q₂ m : Nat}
    (hq : q₁ = q₂) (h1 : m = p + q₁) (h2 : m = p + q₂) (Δ : Metalean.Ctx ζ ℓ 0 m) :
    (splitTele0Aux (p := p) h1 Δ).1 = (splitTele0Aux (p := p) h2 Δ).1 := by
  subst hq; rfl

theorem teleWF_entry_ok_aux {ζ : Sigs} {E : Env ζ} {ℓ k : Nat} {P : Level ℓ → Prop} :
    ∀ {q m : Nat} (hm : m = k + (q + 1)) (Δ : Metalean.Ctx ζ ℓ 0 m),
      TeleWF E P .nil Δ →
      let Δ_pre : Metalean.Ctx ζ ℓ 0 k := (splitTele0Aux (p := k) hm Δ).1
      (E[Δ_pre] ⊢ ok) ∧ ∃ u : Level ℓ, P u ∧
        (E[Δ_pre] ⊢ Metalean.Ctx.entry Δ (Nat.zero_le k) (by omega) : .sort u)
  | 0, _, hm, .nil, _ => absurd hm (by omega)
  | 0, _, hm, .snoc Δ₀ A, hΔ => by
    have hkn : _ = k := Nat.succ.inj hm
    subst hkn
    cases hΔ with
    | snoc hpre hA =>
      obtain ⟨u, hPu, hAu⟩ := hA
      rw [Tele.nil_append] at hAu
      refine ⟨teleWF_ctxOK_nil hpre, u, hPu, ?_⟩
      simpa [splitTele0Aux, Tele.castEnd, Metalean.Ctx.entry] using hAu
  | q + 1, _, hm, .nil, _ => absurd hm (by omega)
  | q + 1, m₀ + 1, hm, .snoc Δ₀ A, hΔ => by
    cases hΔ with
    | snoc hpre _ =>
      have hm' : m₀ = k + (q + 1) := Nat.succ.inj hm
      obtain ⟨hOK, u, hPu, hAu⟩ := teleWF_entry_ok_aux hm' Δ₀ hpre
      refine ⟨hOK, u, hPu, ?_⟩
      have hne : k ≠ m₀ := by omega
      simpa [splitTele0Aux, Metalean.Ctx.entry, hne] using hAu

theorem teleWF_entry_ok {ζ : Sigs} {E : Env ζ} {ℓ m : Nat} {P : Level ℓ → Prop}
    {Δ : Metalean.Ctx ζ ℓ 0 m} (hΔ : TeleWF E P .nil Δ) :
    ∀ (k : Nat) (hk : k < m),
      let Δ_pre : Metalean.Ctx ζ ℓ 0 k :=
        (splitTele0 (p := k) (q := m - k) (Δ.castEnd (by omega))).1
      (E[Δ_pre] ⊢ ok) ∧ ∃ u : Level ℓ, P u ∧ (E[Δ_pre] ⊢ Metalean.Ctx.entry Δ (Nat.zero_le k) hk : .sort u) := by
  intro k hk
  have hq : m - k = (m - k - 1) + 1 := by omega
  have hPreEq : (splitTele0 (p := k) (q := m - k) (Δ.castEnd (by omega))).1 =
      (splitTele0Aux (p := k) (q := (m - k - 1) + 1) (by omega) Δ).1 := by
    unfold splitTele0
    rw [splitTele0Aux_fst_castEnd_eq]
    exact splitTele0Aux_fst_q_eq hq _ _ Δ
  obtain ⟨hOK, u, hPu, hAu⟩ := teleWF_entry_ok_aux (k := k) (q := m - k - 1) (by omega) Δ hΔ
  exact ⟨by rw [hPreEq]; exact hOK, u, hPu, by rw [hPreEq]; exact hAu⟩

theorem ctxEquiv_pi_typeEq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat}
    {Γ₁ Γ₂ : Metalean.Ctx ζ ℓ 0 n} (hΓ₁ : E[Γ₁] ⊢ ok) (hEq : CtxEquiv E Γ₁ Γ₂)
    {B₁ B₂ : Expr ζ ℓ n} (hB : E[Γ₁] ⊢ B₁ ≡ B₂ typ) :
    E[.nil] ⊢ Γ₁.pi B₁ ≡ Γ₂.pi B₂ typ := by
  induction hEq with
  | nil => exact hB
  | snoc hpre hA ih =>
    cases hΓ₁ with
    | snoc hΓ₀ _ =>
      exact ih hΓ₀ (TypeEq.forallE_congr' hE hΓ₀ hA hB)

theorem splitTele0_self {ζ : Sigs} {ℓ n : Nat} (Δ : Metalean.Ctx ζ ℓ 0 n) :
    (splitTele0 (p := n) (q := n - n) (Δ.castEnd (by omega))).1 = Δ := by
  have hAux : ∀ {q : Nat} (hq : q = 0) (hm : n = n + q),
      (splitTele0Aux (p := n) (q := q) rfl (Δ.castEnd hm)).1 = Δ := by
    intro q hq hm; subst hq; rfl
  exact hAux (q := n - n) (by omega) (by omega)

theorem splitTele0_append_left {ζ : Sigs} {ℓ np ni : Nat}
    (Δ₁ : Metalean.Ctx ζ ℓ 0 np) (Δ₂ : Metalean.Ctx ζ ℓ np (np + ni)) :
    (splitTele0 (p := np) (q := (np + ni) - np) ((Δ₁ ++ Δ₂).castEnd (by omega))).1 = Δ₁ := by
  have hAux : ∀ {m q : Nat} (hm : m = np + q) (Δ : Metalean.Ctx ζ ℓ np m),
      (splitTele0Aux (p := np) (q := q) hm (Δ₁ ++ Δ)).1 = Δ₁ := by
    intro m q
    induction q generalizing m with
    | zero =>
      intro hm Δ
      cases Δ with
      | nil => cases hm; rfl
      | snoc Δ' _ =>
        have : np < _ := Nat.lt_succ_of_le (Tele.le Δ')
        omega
    | succ q ih =>
      intro hm Δ
      cases Δ with
      | nil => omega
      | snoc Δ' B =>
        have h' : _ = np + q := Nat.succ.inj hm
        exact ih h' Δ'
  have hCast : ∀ {q : Nat} (hm : np + ni = np + q),
      (splitTele0Aux (p := np) (q := q) rfl ((Δ₁ ++ Δ₂).castEnd hm)).1 =
        (splitTele0Aux (p := np) (q := q) hm (Δ₁ ++ Δ₂)).1 := by
    intro q hm
    have hq : q = ni := by omega
    subst hq; rfl
  rw [splitTele0, hCast (q := (np + ni) - np) (by omega)]
  exact hAux (q := (np + ni) - np) (by omega) Δ₂

theorem splitTele0_succ {ζ : Sigs} {ℓ : Nat} :
    ∀ {np : Nat} (Δ : Metalean.Ctx ζ ℓ 0 np) (k : Nat) (hk : k < np),
      (splitTele0 (p := k + 1) (q := np - (k + 1)) (Δ.castEnd (by omega))).1 =
        ((splitTele0 (p := k) (q := np - k) (Δ.castEnd (by omega))).1).snoc
          (Metalean.Ctx.entry Δ (Nat.zero_le k) hk)
  | 0, .nil, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, .snoc Δ' B, k, hk => by
    by_cases hkm : k = m
    · subst hkm
      rw [splitTele0_self (Δ'.snoc B), splitTele0_snoc_last Δ' B,
        Metalean.Ctx.entry_snoc_self Δ' B (Nat.zero_le k) hk]
    · have hlt : k < m := by omega
      rw [splitTele0_snoc_lt hlt Δ' B,
        Metalean.Ctx.entry_snoc_of_lt Δ' B (Nat.zero_le k) hk hlt]
      by_cases hkm1 : k + 1 = m
      · rw [show (splitTele0 (p := k + 1) (q := m + 1 - (k + 1)) ((Δ'.snoc B).castEnd (by omega))).1 =
            (splitTele0 (p := k + 1) (q := m - (k + 1)) (Δ'.castEnd (by omega))).1 by
          subst hkm1
          rw [splitTele0_snoc_last Δ' B, splitTele0_self Δ']]
        exact splitTele0_succ Δ' k hlt
      · have hlt1 : k + 1 < m := by omega
        rw [splitTele0_snoc_lt hlt1 Δ' B]
        exact splitTele0_succ Δ' k hlt


end Layered.Check
