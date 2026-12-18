import Layered.Check.SameTerm
import Layered.Nbe.Sound.ProjectionAndEtaRules

/-!
# Supplied Recursors Read as the Generated Ones (`inductive.rs:1878-2000`)

`verify_recs` accepts a supplied recursor when its type and rule right-hand sides, instantiated at the
generated recursor's parameter levels, are `same_term` to the generated ones. The two parameter lists
have the same length and may differ in names. Universe parameters are positional in `Metalean`, so the
supplied term reads as the generated one with the parameters renamed position by position: from a
reading of the generated handle under the generated parameters, the supplied handle reads, under its
own parameters, as that reading instantiated at the renaming. The supplied term's levels must have
readings under its own parameters, which the universe-scope checks give.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Terms Layered.Nbe Layered.Nbe.Sound Metalean Metalean.Checker.Value CategoryTheory

namespace Layered.Check

/-! ### Levels -/

theorem rawUnivEval_of_lvlEval {levels : Nat → Option level_ast.Univ} {l : U32} {u : Lvl}
    (h : LvlEval levels l u) : RawUnivEval levels l u := by
  induction h with
  | zero h => exact .zero h
  | param h => exact .param h
  | succ h _ ih => exact .succ h ih
  | max h _ _ iha ihb => exact .max h iha ihb
  | imax h _ _ iha ihb => exact .imax h iha ihb



/-! ### Local telescopes -/

/-- Instantiate the universe parameters of every entry of a local telescope. -/
def _root_.Leap.EndStatement.LocalContext.instL {ζ : Sigs} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ') :
    {n m : Nat} → Leap.EndStatement.LocalContext ζ ℓ n m → Leap.EndStatement.LocalContext ζ ℓ' n m
  | _, _, .nil => .nil
  | _, _, .snocVar Ξ A => .snocVar (Ξ.instL ls) A{ls}
  | _, _, .snocLet Ξ A v => .snocLet (Ξ.instL ls) A{ls} v{ls}

theorem _root_.Leap.EndStatement.LocalContext.letSubst_instL {ζ : Sigs} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ')
    {n m : Nat} (Ξ : Leap.EndStatement.LocalContext ζ ℓ n m) : (Ξ.instL ls).letSubst = Ξ.letSubst{ls} := by
  induction Ξ with
  | nil => exact funext fun v => v.elim0
  | snocVar Ξ A ih => simp only [LocalContext.instL, LocalContext.letSubst, Subst.instL_lift, ih]
  | snocLet Ξ A v ih =>
    simp only [LocalContext.instL, LocalContext.letSubst, Subst.instL_extend, Expr.instL_subst, ih]

theorem _root_.Leap.EndStatement.LocalContext.toCtx_instL {ζ : Sigs} {ℓ ℓ' : Nat} (ls : Param ℓ → Level ℓ')
    {n m : Nat} (Ξ : Leap.EndStatement.LocalContext ζ ℓ n m) : (Ξ.instL ls).toCtx = Ξ.toCtx{ls} := by
  induction Ξ with
  | nil => rfl
  | snocVar Ξ A ih =>
    simp only [LocalContext.instL, LocalContext.toCtx, Ctx.inst_snoc, Expr.instL_subst, LocalContext.letSubst_instL, ih]
  | snocLet Ξ A v ih => simp only [LocalContext.instL, LocalContext.toCtx, ih]

/-! ### Readings -/

theorem rtd_bound_cell {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm} {k : Nat}
    (h : RawTermDenotes nodes e r) (hr : r = .bound k) : ∃ i : U32, nodes e.val = some (.Bound i) ∧ i.val = k := by
  cases h <;> cases hr
  exact ⟨_, ‹_›, rfl⟩

theorem rtd_natLit_cell {nodes : Nat → Option expr_ast.Node} {e : U32} {r : RawTerm} {k : Nat}
    (h : RawTermDenotes nodes e r) (hr : r = .natLit k) :
    ∃ n : alloc.sync.Arc num_bigint.biguint.BigUint, nodes e.val = some (.Nat n) ∧ n.val = k := by
  cases h <;> cases hr
  exact ⟨_, ‹_›, rfl⟩

private theorem forall₂_univ_rename {levels : Nat → Option level_ast.Univ} {ps₁ ps₂ : List U32}
    {hnd₁ : ps₁.Nodup} {hnd₂ : ps₂.Nodup} {R : U32 → U32 → Prop} {ls : Param ps₂.length → Level ps₁.length}
    (hR : ∀ l₁ l₂ u₂, R l₁ l₂ → UnivDenotes levels ps₂ hnd₂ l₂ u₂ → (∃ u, UnivDenotes levels ps₁ hnd₁ l₁ u) →
      UnivDenotes levels ps₁ hnd₁ l₁ (u₂{ls})) :
    ∀ {xs ys : List U32} {us : List (Level ps₂.length)}, List.Forall₂ R xs ys →
      List.Forall₂ (UnivDenotes levels ps₂ hnd₂) ys us → (∀ l ∈ xs, ∃ u, UnivDenotes levels ps₁ hnd₁ l u) →
      List.Forall₂ (UnivDenotes levels ps₁ hnd₁) xs (us.map (·{ls}))
  | [], [], [], .nil, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs, .cons h2 hus, hL =>
    .cons (hR _ _ _ h1 h2 (hL _ (List.mem_cons_self))) (forall₂_univ_rename hR hs hus
      (fun l hl => hL l (List.mem_cons_of_mem _ hl)))

/-- The reading of a handle `h₂` under the parameters `ps₂` transports to a handle `h₁` whose raw term
is `h₂`'s up to the level relation `R`: under `ps₁`, `h₁` reads as the reading instantiated at `ls`,
provided `R` transports level readings along `ls` and `h₁`'s levels have readings under `ps₁`. -/
theorem exprDenotes_rename {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps₁ ps₂ : List U32} {hnd₁ : ps₁.Nodup} {hnd₂ : ps₂.Nodup} (ls : Param ps₂.length → Level ps₁.length)
    {R : U32 → U32 → Prop}
    (hR : ∀ l₁ l₂ u₂, R l₁ l₂ → UnivDenotes levels ps₂ hnd₂ l₂ u₂ → (∃ u, UnivDenotes levels ps₁ hnd₁ l₁ u) →
      UnivDenotes levels ps₁ hnd₁ l₁ (u₂{ls}))
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps₂.length n m} {φ : U32 → Option (Var n)} {h₂ : U32}
    {e₂ : Expr ζ ps₂.length n} (hd : ExprDenotes E K B nodes levels ps₂ hnd₂ Ξ φ h₂ e₂) :
    ∀ (h₁ : U32) (raw₁ raw₂ : RawTerm), RawTermDenotes nodes h₁ raw₁ → RawTermDenotes nodes h₂ raw₂ →
      RawLvlMap R raw₁ raw₂ → raw₁.LevelsOK (fun l => ∃ u, UnivDenotes levels ps₁ hnd₁ l u) →
      ExprDenotes E K B nodes levels ps₁ hnd₁ (Ξ.instL ls) φ h₁ e₂{ls} := by
  induction hd with
  | bound hlt hc =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap _
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    obtain ⟨i, hc₁, hi⟩ := rtd_bound_cell hr₁ rfl
    obtain rfl : i = _ := UScalar.eq_of_val_eq hi
    exact .bound hlt hc₁
  | free hc hφ =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap _
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    cases hr₁ with
    | free hc₁ => exact .free hc₁ hφ
  | sort hc hu =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap hL
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap with
    | sort hRl =>
      cases hr₁ with
      | sort hc₁ => exact .sort hc₁ (hR _ _ _ hRl hu hL)
  | const hc hres hco hls hdt =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap hL
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap with
    | const hRl =>
      cases hr₁ with
      | const hc₁ =>
        rw [Expr.instL_wkClosed]
        exact .const hc₁ hres hco (forall₂_univ_rename hR hRl hls hL) (denoteCoord_instL ls hdt)
  | app hc _ _ ihf iha =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap hL
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr₂
    cases hmap with
    | app hmf hma =>
      cases hr₁ with
      | app hc₁ hf₁ ha₁ => exact .app hc₁ (ihf _ _ _ hf₁ hf hmf hL.1) (iha _ _ _ ha₁ ha hma hL.2)
  | lam hc _ _ iht ihb =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap hL
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr₂
    cases hmap with
    | lam hmt hmb =>
      cases hr₁ with
      | lam hc₁ ht₁ hb₁ => exact .lam hc₁ (iht _ _ _ ht₁ ht hmt hL.1) (ihb _ _ _ hb₁ hb hmb hL.2)
  | pi hc _ _ iht ihb =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap hL
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr₂
    cases hmap with
    | pi hmt hmb =>
      cases hr₁ with
      | pi hc₁ ht₁ hb₁ => exact .pi hc₁ (iht _ _ _ ht₁ ht hmt hL.1) (ihb _ _ _ hb₁ hb hmb hL.2)
  | letE hc _ _ _ iht ihv ihb =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap hL
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr₂
    cases hmap with
    | letE hmt hmv hmb =>
      cases hr₁ with
      | letE hc₁ ht₁ hv₁ hb₁ =>
        exact .letE hc₁ (iht _ _ _ ht₁ ht hmt hL.1) (ihv _ _ _ hv₁ hv hmv hL.2.1) (ihb _ _ _ hb₁ hb hmb hL.2.2)
  | natLit hc hlit =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap _
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    obtain ⟨k₁, hc₁, hk⟩ := rtd_natLit_cell hr₁ rfl
    rw [Expr.instL_wkClosed]
    exact .natLit hc₁ (by rw [hk]; exact litN_instL ls hlit)
  | strLit hc hlit =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap _
    have hraw := raw_inv hc hr₂
    simp only [RawOfNode] at hraw
    subst hraw
    cases hmap
    cases hr₁ with
    | strLit hc₁ =>
      rw [Expr.instL_wkClosed]
      exact .strLit hc₁ (litS_instL ls hlit)
  | proj hc hres hco hdec huniq hlt hfi _ hty hK hgp ihs =>
    intro h₁ raw₁ raw₂ hr₁ hr₂ hmap hL
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr₂
    cases hmap with
    | proj hms =>
      cases hr₁ with
      | proj hc₁ hs₁ =>
        rw [canonicalProjTerm_instL]
        refine .proj hc₁ hres hco hdec huniq hlt hfi (ihs _ _ _ hs₁ hs hms hL) ?_ hK (hgp.instL ls)
        have := DefeqR.instLevel ls hty
        rw [LocalContext.toCtx_instL, LocalContext.letSubst_instL]
        simp only [Expr.instL_subst] at this
        convert this using 1
        congr 1
        all_goals funext a
        all_goals first
          | exact isEmptyElim a
          | exact (Expr.instL_subst ls _ _).symm


end Layered.Check
