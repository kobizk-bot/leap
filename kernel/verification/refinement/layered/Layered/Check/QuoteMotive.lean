import Layered.Check.Scoping
import Layered.Check.TermLevelsIn
import Layered.Nbe.Motives
import Layered.Nbe.Physical.OuterNbe
import Layered.Nbe.Sound.MetaleanHelpers
import Layered.Nbe.Sound.SpinesAndCheckRules

/-!
# The Read-Back Motive

What `Engine::quote` (`nbe.rs:5442-5510`) establishes about its result. The reading coordinates `(Γ, ρ, Ξ, φ, sub)` are fixed by the caller.
Read-back writes the rigid level `j` as `Bound (d - 1 - j)`, which reads as the slot `k - d + j` of
`Ξ`. The world and the local frame are taken after the call, since read-back allocates nodes and can
materialize locals. The result's universe levels use only the frame's parameters: the store may hold
levels over a declaration's own parameters, so this is a premise on the returned term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms
open Metalean Metalean.Checker.Value CategoryTheory Layered.Nbe Layered.Nbe.Physical
open Layered.Nbe.Sound
open Leap.SessionTheory (CtxEquiv SubstEquiv ctxEquiv_toLeft substEquiv_symm substEquiv_lift canonicalProjTerm_typing_inv)

namespace Layered.Check

/-- A reading frame at binder depth `d`: a well-formed context `Γ` with the variable map `ρ`, a telescope
`Ξ` and free map `φ` coupled to it through `sub`, valid locals of the frame `Δ'`, and the rigid levels
below `d` at the slots `k - d + j` of `Ξ`. -/
def QuoteFrame (W : Nbe.World) (L : LogicalWorld) (Δ' : Ctx) (d : Nat) {k n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n) : Prop :=
  (L.E[Γ] ⊢ ok) ∧ CtxEquiv L.E Ξ.toCtx Γ ∧ SubstEquiv L.E Γ sub Ξ.letSubst ∧ FreeMapAgrees ρ.loc φ sub ∧
    LocalsPartialOK W L Γ ρ Δ'.locals ∧ RigidDomBelow ρ.rigid d ∧
    ∃ hdk : d ≤ k, ∀ j x (hj : j < d), ρ.rigid j = some x → sub ⟨k - d + j, by omega⟩ = .var x

/-- The term `r` reads under `(Ξ, φ)` as `r'` with `e ≡ r'[sub]` at every type of `e`, and every
other reading of `r` agrees with `r'`. -/
def ReadsBack (L : LogicalWorld) {k n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n)
    (r : U32) (e : Expr L.ζ L.ps.length n) : Prop :=
  ∃ r' : Expr L.ζ L.ps.length k,
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ r r' ∧
    ExprProjTeleOK L.E L.B L.nodes r r' ∧
    (∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ r'.subst sub : T) ∧
    ∀ r₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ r r₂ →
      ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ r'.subst sub ≡ r₂.subst sub : T

/-- `ReadsBack` for a type, at sort types. -/
def ReadsBackType (L : LogicalWorld) {k n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
    (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n)
    (r : U32) (e : Expr L.ζ L.ps.length n) : Prop :=
  ∃ r' : Expr L.ζ L.ps.length k,
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ r r' ∧
    ExprProjTeleOK L.E L.B L.nodes r r' ∧
    (∀ u, L.E[Γ] ⊢ e : .sort u → L.E[Γ] ⊢ e ≡ r'.subst sub : .sort u) ∧
    ∀ r₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ r r₂ →
      ∀ u, L.E[Γ] ⊢ e : .sort u → L.E[Γ] ⊢ r'.subst sub ≡ r₂.subst sub : .sort u

/-- The read-back motive: the term `r` quoted from a value `a` at binder depth `d` reads, in every
later world and local frame and in every reading frame, as every typed term `a` represents. -/
def MotiveQuote (g : GenContextC) (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (d : Nat) (a : CVal) (r : U32) :
    Prop :=
  ∀ (W : Nbe.World) (T : LocalTable) (Δ' : Ctx) (L : LogicalWorld),
    WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T →
    OFrame T Δ (.dependent Δ.context) Δ' →
    WorldAgreesC W g (fun c => CValNames W.node a c ∨ CCtxNames W.node Δ' c) L →
    L.ps = Δ.params → L.unsafe_ = false → TermLevelsIn W Δ.params r →
    ∀ {k n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n),
      QuoteFrame W L Δ' d Γ ρ Ξ φ sub →
      ∀ e : Expr L.ζ L.ps.length n, RepC W L Γ ρ a e → (∃ T', L.E[Γ] ⊢ e : T') →
      ReadsBack L Γ Ξ φ sub r e

/-- The motive of `quote_body` on a binder value `a` and the fresh variable `b`: the quoted body of a
λ reads as the application of `a` to `b`, and the quoted codomain of a Π reads as its instantiation at
`b`. -/
def MotiveQuoteBody (g : GenContextC) (en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (d : Nat) (a b : CVal)
    (r : U32) : Prop :=
  ∀ (W : Nbe.World) (T : LocalTable) (Δ' : Ctx) (L : LogicalWorld),
    WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T →
    OFrame T Δ (.dependent Δ.context) Δ' →
    WorldAgreesC W g (fun c => CValNames W.node a c ∨ CValNames W.node b c ∨ CCtxNames W.node Δ' c) L →
    L.ps = Δ.params → L.unsafe_ = false → TermLevelsIn W Δ.params r →
    ∀ {k n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n),
      QuoteFrame W L Δ' d Γ ρ Ξ φ sub →
      (∀ (f' x' : Expr L.ζ L.ps.length n), (∃ dom σ body, a = .lam dom σ body) →
        RepC W L Γ ρ a f' → RepC W L Γ ρ b x' → (∃ T', L.E[Γ] ⊢ .app f' x' : T') →
        ReadsBack L Γ Ξ φ sub r (.app f' x')) ∧
      (∀ (D : Expr L.ζ L.ps.length n) (B' : Expr L.ζ L.ps.length (n + 1)) (u : Level L.ps.length)
        (x' : Expr L.ζ L.ps.length n), IsPi a →
        RepC W L Γ ρ a (.forallE D B') → (L.E[Γ] ⊢ .forallE D B' : .sort u) → (L.E[Γ] ⊢ x' : D) →
        RepC W L Γ ρ b x' → ReadsBackType L Γ Ξ φ sub r (B'.subst (Subst.id.extend x')))

/-- The motive of the spine loop of `quote` from engine `en`: given that the term `e` built so far reads
back as `pre`, the final term `e'` reads back as `pre` applied to the terms the spine arguments from
`iter.start` on represent. -/
def MotiveQuoteLoop (g : GenContextC) (en en' : nbe.Engine) (G' : Ghost) (Δ : Ctx) (d : Nat)
    (iter : core.ops.range.Range Usize) (start e e' : U32) : Prop :=
  ∀ (W : Nbe.World) (T : LocalTable) (Δ' : Ctx) (L : LogicalWorld),
    WorldExtends (engineWorld en') W → LocalTable.Grows G'.locals T →
    OFrame T Δ (.dependent Δ.context) Δ' →
    WorldAgreesC W g (fun c => CCtxNames W.node Δ' c ∨ ∃ j w a, iter.start.val ≤ j ∧ j < iter.«end».val ∧
      en.s.spine_args.val[start.val + j]? = some w ∧ ReadsVal (EngineRd en) w a ∧ CValNames W.node a c) L →
    L.ps = Δ.params → L.unsafe_ = false → TermLevelsIn W Δ.params e' →
    ∀ {k n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n),
      QuoteFrame W L Δ' d Γ ρ Ξ φ sub →
      ∀ (pre : Expr L.ζ L.ps.length n) (rest : List (Expr L.ζ L.ps.length n)),
        rest.length = iter.«end».val - iter.start.val →
        (∀ j w a, iter.start.val ≤ j → j < iter.«end».val → en.s.spine_args.val[start.val + j]? = some w →
          ReadsVal (EngineRd en) w a → ∃ x, rest[j - iter.start.val]? = some x ∧ RepC W L Γ ρ a x) →
        (∃ T', L.E[Γ] ⊢ applyArgs pre rest : T') →
        ReadsBack L Γ Ξ φ sub e pre → ReadsBack L Γ Ξ φ sub e' (applyArgs pre rest)

/-! ### Leaves -/

section
variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
  {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ} {ps : List U32}
  {hnodup : ps.Nodup} {k m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : U32 → Option (Var k)}
  {e : U32} {r : Expr ζ ps.length k}

theorem exprDenotes_nat_inv {b : num_bigint.biguint.BigUint} (hc : nodes e.val = some (.Nat b))
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e r) :
    ∃ t, litN E B b.val = some t ∧ r = t.wkClosed := by
  cases h with
  | natLit hc' hl => rw [hc] at hc'; cases hc'; exact ⟨_, hl, rfl⟩
  | _ => simp_all

theorem exprDenotes_str_inv {s} (hc : nodes e.val = some (.Str s))
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e r) :
    ∃ t, litS E B s = some t ∧ r = t.wkClosed := by
  cases h with
  | strLit hc' hl => rw [hc] at hc'; cases hc'; exact ⟨_, hl, rfl⟩
  | _ => simp_all

theorem exprDenotes_sort_inv {l : U32} (hc : nodes e.val = some (.«Sort» l))
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e r) :
    ∃ u, UnivDenotes levels ps hnodup l u ∧ r = .sort u := by
  cases h with
  | sort hc' hu => rw [hc] at hc'; cases hc'; exact ⟨_, hu, rfl⟩
  | _ => simp_all

end

theorem TermLevelsIn.sort_inv {W : Nbe.World} {ps : List U32} {e l : U32} (hc : W.node e = some (.«Sort» l))
    (h : TermLevelsIn W ps e) : W.LevelUsesOnly l ps := by
  cases h with
  | sort hc' hu => rw [hc] at hc'; cases hc'; exact hu
  | _ => simp_all

/-- A closed reading `c` that every representation and every reading of the result agree on. -/
theorem motiveQuote_conclusion {L : LogicalWorld} {k n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    {r : U32} {e : Expr L.ζ L.ps.length n} {c : Expr L.ζ L.ps.length 0}
    (he : e = c.wkClosed)
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ r c.wkClosed)
    (hpt : ExprProjTeleOK L.E L.B L.nodes r (c.wkClosed : Expr L.ζ L.ps.length k))
    (huniq : ∀ r₂, ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ r r₂ → r₂ = c.wkClosed) :
    ReadsBack L Γ Ξ φ sub r e := by
  subst he
  refine ⟨_, hden, hpt, fun T' h => by rw [Expr.wkClosed_subst]; exact h, fun r₂ h₂ T' h => ?_⟩
  rw [huniq r₂ h₂, Expr.wkClosed_subst]
  exact h

/-- Read-back of a number. -/
theorem motiveQuote_nat {g : GenContextC} {en' : nbe.Engine} {G' : Ghost} {Δ : Ctx} {d : Nat} {r : U32}
    {b : num_bigint.biguint.BigUint} (hc : (engineWorld en').node r = some (.Nat b)) :
    MotiveQuote g en' G' Δ d (.nat b.val) r := by
  intro W T Δ' L hX _ _ hL _ _ _ k n Γ ρ Ξ φ sub _ e hrep _
  have hcL := hL.nodesAgree r _ (hX.node r _ hc)
  cases hrep with
  | nat ht =>
    refine motiveQuote_conclusion rfl (.natLit hcL ht) (.natLit hcL) fun r₂ h₂ => ?_
    obtain ⟨t₂, ht₂, rfl⟩ := exprDenotes_nat_inv hcL h₂
    rw [ht] at ht₂; cases ht₂; rfl

/-- Read-back of a string literal returns its node. -/
theorem motiveQuote_str {g : GenContextC} {en' : nbe.Engine} {G' : Ghost} {Δ : Ctx} {d : Nat} {r : U32} :
    MotiveQuote g en' G' Δ d (.str r) r := by
  intro W T Δ' L _ _ _ hL _ _ _ k n Γ ρ Ξ φ sub _ e hrep _
  cases hrep with
  | str hs ht =>
    have hcL := hL.nodesAgree r _ hs
    refine motiveQuote_conclusion rfl (.strLit hcL ht) (.strLit hcL) fun r₂ h₂ => ?_
    obtain ⟨t₂, ht₂, rfl⟩ := exprDenotes_str_inv hcL h₂
    rw [ht] at ht₂; cases ht₂; rfl

/-- Read-back of a sort, whose exported level `l` evaluates as the value's level. -/
theorem motiveQuote_sort {g : GenContextC} {en' : nbe.Engine} {G' : Ghost} {Δ : Ctx} {d : Nat} {r l : U32}
    {u : Lvl} (hc : (engineWorld en').node r = some (.«Sort» l))
    (hev : LvlEval (arenaCell en'.t.u.levels) l u) :
    MotiveQuote g en' G' Δ d (.sort u) r := by
  intro W T Δ' L hX _ _ hL hps _ hlev k n Γ ρ Ξ φ sub _ e hrep _
  have hcW := hX.node r _ hc
  have hcL := hL.nodesAgree r _ hcW
  have huse : W.LevelUsesOnly l L.ps := hps ▸ hlev.sort_inv hcW
  obtain ⟨rr, hrr⟩ := levelUsesOnly_toRawUnivDenotes hL L.hnodup huse
  have hre : RawUnivEval L.srcLevels l u :=
    hL.levelsAgree l u (hX.level l u (engineWorld_level.mpr hev))
  have hld := rawUnivDenotes_lvlDenotes hrr hre
  cases hrep with
  | sort hlv =>
    have hlv' := LvlDenotes.unique L.hnodup hlv hld
    subst hlv'
    refine motiveQuote_conclusion (c := .sort ⟦rr⟧) (by simp) (by simpa using .sort hcL ⟨rr, hrr, rfl⟩)
      (by simpa using (ExprProjTeleOK.sort hcL : ExprProjTeleOK L.E L.B L.nodes r (Expr.sort ⟦rr⟧ : Expr L.ζ L.ps.length k)))
      fun r₂ h₂ => ?_
    obtain ⟨u₂, hu₂, rfl⟩ := exprDenotes_sort_inv hcL h₂
    rw [LvlDenotes.unique L.hnodup (UnivDenotes_lvlDenotes hu₂ hre) hld]
    simp

/-! ### Application -/

section
variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
  {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ} {ps : List U32}
  {hnodup : ps.Nodup} {k m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : U32 → Option (Var k)}

theorem exprDenotes_app_inv {e f a : U32} {r : Expr ζ ps.length k} (hc : nodes e.val = some (.App f a))
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e r) :
    ∃ f' a', r = .app f' a' ∧ ExprDenotes E K B nodes levels ps hnodup Ξ φ f f' ∧
      ExprDenotes E K B nodes levels ps hnodup Ξ φ a a' := by
  cases h with
  | app hc' hf ha => rw [hc] at hc'; cases hc'; exact ⟨_, _, rfl, hf, ha⟩
  | _ => simp_all

end

/-- Application congruence at every type of the application. -/
theorem app_congr_all {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n}
    {f a f₁ a₁ : Expr ζ ℓ n}
    (hf : ∀ T, E[Γ] ⊢ f : T → E[Γ] ⊢ f ≡ f₁ : T) (ha : ∀ T, E[Γ] ⊢ a : T → E[Γ] ⊢ a ≡ a₁ : T) :
    ∀ T, E[Γ] ⊢ .app f a : T → E[Γ] ⊢ .app f a ≡ .app f₁ a₁ : T := by
  intro T ht
  have ⟨_, _, hft, hat, hres⟩ := Defeq.app_inv ht
  have ⟨_, hπ⟩ := hft.regular
  have ⟨⟨_, ht₁⟩, ⟨_, ht'⟩⟩ := hπ.forallE_inv
  have hmf := hf _ hft
  have hma := ha _ hat
  exact hres.symm.conv (.appDF ht₁ ht' hmf hma (ht'.inst_congr hma))

/-- An `App` node over two read-back terms reads back as the application. -/
theorem readsBack_app {L : LogicalWorld} {k n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    {r e q : U32} {f' a' : Expr L.ζ L.ps.length n} (hc : L.nodes r.val = some (.App e q))
    (hf : ReadsBack L Γ Ξ φ sub e f') (ha : ReadsBack L Γ Ξ φ sub q a') :
    ReadsBack L Γ Ξ φ sub r (.app f' a') := by
  obtain ⟨rf, hdf, hpf, hef, haf⟩ := hf
  obtain ⟨ra, hda, hpa, hea, haa⟩ := ha
  refine ⟨.app rf ra, .app hc hdf hda, .app hc hpf hpa, app_congr_all hef hea, fun r₂ h₂ T ht => ?_⟩
  obtain ⟨f₂, a₂, rfl, hdf₂, hda₂⟩ := exprDenotes_app_inv hc h₂
  have h1 := app_congr_all hef hea T ht
  have h2 := app_congr_all (f₁ := f₂.subst sub) (a₁ := a₂.subst sub)
    (fun T' h' => (hef T' h').trans (haf f₂ hdf₂ T' h')) (fun T' h' => (hea T' h').trans (haa a₂ hda₂ T' h')) T ht
  exact h1.symm.trans h2


/-! ### Heads -/

section
variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
  {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ} {ps : List U32}
  {hnodup : ps.Nodup} {k m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : U32 → Option (Var k)}
  {e : U32} {r : Expr ζ ps.length k}

theorem exprDenotes_bound_inv {i : U32} (hc : nodes e.val = some (.Bound i))
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e r) :
    ∃ hlt : i.val < k, r = .var ⟨k - 1 - i.val, by omega⟩ := by
  cases h with
  | bound hlt hc' => rw [hc] at hc'; cases hc'; exact ⟨hlt, rfl⟩
  | _ => simp_all

theorem exprDenotes_free_inv {fv : U32} (hc : nodes e.val = some (.Free fv))
    (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e r) :
    ∃ v, φ fv = some v ∧ r = .var v := by
  cases h with
  | free hc' hv => rw [hc] at hc'; cases hc'; exact ⟨_, hv, rfl⟩
  | _ => simp_all

end

/-- The `Bound` node read-back writes for the rigid level `lvl` reads back as its variable. -/
theorem readsBack_bound {W : Nbe.World} {L : LogicalWorld} {Δ' : Ctx} {d k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    (hfr : QuoteFrame W L Δ' d Γ ρ Ξ φ sub) {r i : U32} {lvl : Nat} {x : Var n}
    (hc : L.nodes r.val = some (.Bound i)) (hi : i.val = d - 1 - lvl) (hlvl : lvl < d)
    (hx : ρ.rigid lvl = some x) : ReadsBack L Γ Ξ φ sub r (.var x) := by
  obtain ⟨-, -, -, -, -, -, hdk, hslot⟩ := hfr
  have hlt : i.val < k := by omega
  have hv : (⟨k - 1 - i.val, by omega⟩ : Var k) = ⟨k - d + lvl, by omega⟩ := Fin.ext (by dsimp; omega)
  have hsub : sub ⟨k - 1 - i.val, by omega⟩ = .var x := by rw [hv]; exact hslot lvl x hlvl hx
  refine ⟨.var ⟨k - 1 - i.val, by omega⟩, .bound hlt hc, .bound hc, fun T h => ?_, fun r₂ h₂ T h => ?_⟩
  · rwa [Expr.subst_var, hsub]
  · obtain ⟨_, rfl⟩ := exprDenotes_bound_inv hc h₂
    rwa [Expr.subst_var, hsub]

/-- The `Free` node of a local reads back as the term the frame assigns the local. -/
theorem readsBack_free {W : Nbe.World} {L : LogicalWorld} {Δ' : Ctx} {d k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    (hfr : QuoteFrame W L Δ' d Γ ρ Ξ φ sub) {r fv : U32} {e : Expr L.ζ L.ps.length n}
    (hc : L.nodes r.val = some (.Free fv)) (he : ρ.loc fv.val = some e) : ReadsBack L Γ Ξ φ sub r e := by
  obtain ⟨-, -, -, hfa, -⟩ := hfr
  obtain ⟨v, hv, hsv⟩ := hfa.2 fv e he
  refine ⟨.var v, .free hc hv, .free hc, fun T h => ?_, fun r₂ h₂ T h => ?_⟩
  · rwa [Expr.subst_var, hsv]
  · obtain ⟨v₂, hv₂, rfl⟩ := exprDenotes_free_inv hc h₂
    rw [hv] at hv₂; cases hv₂
    rwa [Expr.subst_var, hsv]

section
variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
  {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ} {ps : List U32}
  {hnodup : ps.Nodup} {k m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length k m} {φ : U32 → Option (Var k)}
  {e : U32} {r : Expr ζ ps.length k}

theorem exprDenotes_const_inv {c : U32} {us : expr_ast.universe_args.UniverseArgs}
    (hc : nodes e.val = some (.Const c us)) (h : ExprDenotes E K B nodes levels ps hnodup Ξ φ e r) :
    ∃ occ rc ls t, B.resolve c = some occ ∧ B.coord occ = some rc ∧
      List.Forall₂ (UnivDenotes levels ps hnodup) (UniverseArgs.toList us) ls ∧
      denoteCoord E B rc ls = some t ∧ r = t.wkClosed := by
  cases h with
  | const hc' hres hco hls hdt => rw [hc] at hc'; cases hc'; exact ⟨_, _, _, _, hres, hco, hls, hdt, rfl⟩
  | _ => simp_all

end

/-- Universe arguments that denote levels and evaluate as `us` denote the levels `us` denotes. -/
theorem univDenotes_of_lvlDenotes {ps : List U32} {hnd : ps.Nodup} {src : Nat → Option level_ast.Univ} :
    ∀ {js : List U32} {us : List Lvl} {ls : List (Level ps.length)},
      List.Forall₂ (fun j u => (∃ lv, UnivDenotes src ps hnd j lv) ∧ RawUnivEval src j u) js us →
      List.Forall₂ (LvlDenotes ps) us ls → List.Forall₂ (UnivDenotes src ps hnd) js ls
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons ⟨⟨lv, hlv⟩, hev⟩ h1, .cons hl h2 =>
    .cons (by rw [← LvlDenotes.unique hnd (UnivDenotes_lvlDenotes hlv hev) hl]; exact hlv)
      (univDenotes_of_lvlDenotes h1 h2)

theorem univDenotes_unique {ps : List U32} {hnd : ps.Nodup} {src : Nat → Option level_ast.Univ} :
    ∀ {js : List U32} {us : List Lvl} {ls ls' : List (Level ps.length)},
      List.Forall₂ (RawUnivEval src) js us →
      List.Forall₂ (UnivDenotes src ps hnd) js ls → List.Forall₂ (UnivDenotes src ps hnd) js ls' → ls = ls'
  | [], [], [], [], .nil, .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons hev h0, .cons hl h1, .cons hl' h2 => by
    rw [LvlDenotes.unique hnd (UnivDenotes_lvlDenotes hl hev) (UnivDenotes_lvlDenotes hl' hev),
      univDenotes_unique h0 h1 h2]

/-- A constant node over universe arguments that denote and evaluate as the head's levels reads back as
the constant the head represents. -/
theorem readsBack_const {W : Nbe.World} {L : LogicalWorld} {k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    {r c : U32} {ua : expr_ast.universe_args.UniverseArgs} {us : List Lvl} {cls : nbe.Class}
    {h' : Expr L.ζ L.ps.length n} (hc : L.nodes r.val = some (.Const c ua))
    (hlv : List.Forall₂ (fun j u => (∃ lv, UnivDenotes L.srcLevels L.ps L.hnodup j lv) ∧
      RawUnivEval L.srcLevels j u) (UniverseArgs.toList ua) us)
    (hh : CHeadRep W L Γ ρ (.const c us cls) h') : ReadsBack L Γ Ξ φ sub r h' := by
  cases hh with
  | const hres hco hls hdt =>
    have hden := univDenotes_of_lvlDenotes hlv hls
    refine motiveQuote_conclusion rfl (.const hc hres hco hden hdt) (.const hc) fun r₂ h₂ => ?_
    obtain ⟨occ₂, rc₂, ls₂, t₂, hres₂, hco₂, hls₂, hdt₂, rfl⟩ := exprDenotes_const_inv hc h₂
    rw [hres] at hres₂; cases hres₂
    rw [hco] at hco₂; cases hco₂
    rw [univDenotes_unique (hlv.imp (fun _ _ h => h.2)) hls₂ hden, hdt] at hdt₂
    cases hdt₂; rfl

/-! ### Alternate readings and projections -/

/-- In a reading frame, a reading definitionally equal to `e` reads back `e`: every other reading agrees
with it by `exprDenotes_unique_defeq`. -/
theorem readsBack_of_eq {L : LogicalWorld} {k n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    {r : U32} {e : Expr L.ζ L.ps.length n} {r' : Expr L.ζ L.ps.length k}
    (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsub : SubstEquiv L.E Γ sub Ξ.letSubst)
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ r r')
    (hpt : ExprProjTeleOK L.E L.B L.nodes r r')
    (heq : ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ r'.subst sub : T) : ReadsBack L Γ Ξ φ sub r e :=
  ⟨r', hden, hpt, heq, fun _ h₂ T hT => exprDenotes_unique_defeq hΓ hctx hsub hden h₂ (heq T hT).right⟩

/-- A `Proj` node over a read-back major premise reads back as the projection the head represents: its
parameters are pulled back to the telescope through `localTeleEmb`. -/
theorem readsBack_proj {W : Nbe.World} {L : LogicalWorld} {Δ' : Ctx} {d k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    (hfr : QuoteFrame W L Δ' d Γ ρ Ξ φ sub) {r owner idx sn : U32} {recv : CVal}
    {h' : Expr L.ζ L.ps.length n} (hc : L.nodes r.val = some (.Proj owner idx sn))
    (hh : CHeadRep W L Γ ρ (.proj owner idx.val recv) h')
    (hrec : ∀ recv', RepC W L Γ ρ recv recv' → (∃ T, L.E[Γ] ⊢ recv' : T) → ReadsBack L Γ Ξ φ sub sn recv') :
    ReadsBack L Γ Ξ φ sub r h' := by
  obtain ⟨hΓ, hctx, hsub, -⟩ := hfr
  cases hh with
  | @proj ι η _ _ _ recv' occ sSort c hi ls v ps_raw fieldIdx dec hres hco hdec huniq hlt hfi hrep hrecvTy hst hgp hpt =>
    obtain ⟨s', hsd, hspt, hseq, -⟩ := hrec recv' hrep ⟨_, hrecvTy⟩
    have hlet : ∀ p, ((ps_raw p).rename (localTeleEmb Ξ)).subst Ξ.letSubst = ps_raw p :=
      fun p => localTele_subst_rename_emb Ξ (ps_raw p)
    have hmaj1 := hseq _ hrecvTy
    have hmajLet := Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub hmaj1.right
    have hs_let : L.E[Ξ.toCtx] ⊢ s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => ((ps_raw p).rename (localTeleEmb Ξ)).subst Ξ.letSubst) hi.elim := by
      simp only [hlet]
      exact ctxEquiv_toLeft hctx hmajLet.right
    refine readsBack_of_eq hΓ hctx hsub (.proj hc hres hco hdec huniq hlt hfi hsd hs_let hst ⟨hfi ▸ hgp, hpt⟩)
      (.proj hc hres hco hdec huniq hlt hfi hspt hpt) fun T hT => ?_
    rw [Metalean.Checker.Value.canonicalProjTerm_subst]
    obtain ⟨hps, -⟩ := canonicalProjTerm_typing_inv L.hE hT
    have hpsEq : ∀ p, L.E[Γ] ⊢ ps_raw p ≡ ((ps_raw p).rename (localTeleEmb Ξ)).subst sub :
        (L.E.get η).block.paramType ls ps_raw p := fun p => by
      have := Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ (substEquiv_symm hsub)
        (by rw [hlet]; exact hps p)
      rwa [hlet] at this
    exact Defeq.retype L.hE hΓ (hgp.congr L.hE hpsEq hmaj1) hT

/-! ### Binders -/

theorem repC_lam_shape {W : Nbe.World} {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {ρ : VarMap L.ζ L.ps.length n} {a : CVal} {e : Expr L.ζ L.ps.length n}
    (hl : ∃ d σ b, a = .lam d σ b) (h : RepC W L Γ ρ a e) : ∃ D B, e = .lam D B := by
  obtain ⟨d, σ, b, rfl⟩ := hl
  cases h
  exact ⟨_, _, rfl⟩

theorem repC_pi_shape {W : Nbe.World} {L : LogicalWorld} {n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {ρ : VarMap L.ζ L.ps.length n} {a : CVal} {e : Expr L.ζ L.ps.length n}
    (hp : IsPi a) (h : RepC W L Γ ρ a e) : ∃ D B, e = .forallE D B := by
  cases h <;> simp_all [IsPi]

/-- A value below the depth `d` keeps its representation when the frame opens the rigid level `d`. -/
theorem repC_extendRigid {W : Nbe.World} {L : LogicalWorld} {n d : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    (D : Expr L.ζ L.ps.length n) {ρ : VarMap L.ζ L.ps.length n} {a : CVal} {e : Expr L.ζ L.ps.length n}
    (hb : a.Below d) (h : RepC W L Γ ρ a e) : RepC W L (Γ.snoc D) (ρ.extendRigid d) a e.wk :=
  repC_frame L d (Γ.snoc D) ρ.wk (ρ.extendRigid d) a e.wk hb rfl
    (fun lvl hlvl => by simp [VarMap.wk, VarMap.extendRigid, Layered.Nbe.extendRigid, show lvl ≠ d by omega])
    (repC_wk L Γ D ρ a e h)

/-- The reading frame under a binder whose represented domain `Drep` reads back as `Dr'`. -/
theorem QuoteFrame.snoc {W : Nbe.World} {L : LogicalWorld} {Δ' : Ctx} {d k n : Nat}
    {Γ : Metalean.Ctx L.ζ L.ps.length 0 n} {ρ : VarMap L.ζ L.ps.length n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    (hfr : QuoteFrame W L Δ' d Γ ρ Ξ φ sub) {Drep : Expr L.ζ L.ps.length n} {Dr' : Expr L.ζ L.ps.length k}
    {u : Level L.ps.length} (hDe : L.E[Γ] ⊢ Drep ≡ Dr'.subst sub : .sort u) :
    QuoteFrame W L Δ' (d + 1) (Γ.snoc Drep) (ρ.extendRigid d) (Ξ.snocVar Dr') (liftFree φ) sub.lift := by
  obtain ⟨hΓ, hctx, hsub, hfa, hloc, hrig, hdk, hslot⟩ := hfr
  have hsl := Metalean.Checker.Value.Defeq.subst_congr_or_eq L.hE hΓ hsub hDe.right
  have hld : L.E[Γ] ⊢ Dr'.subst Ξ.letSubst ≡ Drep : .sort u := hsl.symm.trans hDe.symm
  refine ⟨hΓ.snoc ⟨u, hDe.left⟩, .snoc hctx (.ofDefEq (ctxEquiv_toLeft hctx hld)), substEquiv_lift hsub,
    hfa.lift, hloc.extendRigid, hrig.extend, by omega, fun j x hj hx => ?_⟩
  by_cases hjd : j = d
  · subst hjd
    simp only [VarMap.extendRigid, Layered.Nbe.extendRigid, ↓reduceIte, Option.some.injEq] at hx
    subst hx
    have : (⟨k + 1 - (j + 1) + j, by omega⟩ : Var (k + 1)) = Fin.last k := Fin.ext (by simp; omega)
    rw [this, Subst.lift_last]
  · simp only [VarMap.extendRigid, Layered.Nbe.extendRigid, hjd, ↓reduceIte] at hx
    obtain ⟨x0, hx0, rfl⟩ := Option.map_eq_some_iff.mp hx
    have : (⟨k + 1 - (d + 1) + j, by omega⟩ : Var (k + 1)) = Fin.castSucc ⟨k - d + j, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rw [this, Subst.lift_castSucc, hslot j x0 (by omega) hx0]
    exact Expr.var_wk _

/-- Read-back of `e₁` reads back every `e₂` convertible to it at every type of `e₂`. -/
theorem readsBack_trans {L : LogicalWorld} {k n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    {r : U32} {e₁ e₂ : Expr L.ζ L.ps.length n} (h : ReadsBack L Γ Ξ φ sub r e₁)
    (hconv : ∀ T, L.E[Γ] ⊢ e₂ : T → L.E[Γ] ⊢ e₂ ≡ e₁ : T) : ReadsBack L Γ Ξ φ sub r e₂ := by
  obtain ⟨r', hd, hp, he, ha⟩ := h
  exact ⟨r', hd, hp, fun T hT => (hconv T hT).trans (he T (hconv T hT).right),
    fun r₂ h₂ T hT => ha r₂ h₂ T (hconv T hT).right⟩

/-- A `Lam` node over a read-back domain and body reads back as the λ. -/
theorem readsBack_lam {L : LogicalWorld} {k n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsub : SubstEquiv L.E Γ sub Ξ.letSubst)
    {r rd rb : U32} (hc : L.nodes r.val = some (.Lam rd rb))
    {D Drep : Expr L.ζ L.ps.length n} {B : Expr L.ζ L.ps.length (n + 1)} {u : Level L.ps.length}
    {Dr' : Expr L.ζ L.ps.length k} (hDD : L.E[Γ] ⊢ D ≡ Drep : .sort u)
    (hdd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ rd Dr')
    (hdp : ExprProjTeleOK L.E L.B L.nodes rd Dr') (hde : L.E[Γ] ⊢ Drep ≡ Dr'.subst sub : .sort u)
    (hbody : ReadsBack L (Γ.snoc Drep) (Ξ.snocVar Dr') (liftFree φ) sub.lift rb B) :
    ReadsBack L Γ Ξ φ sub r (.lam D B) := by
  obtain ⟨Br', hbd, hbp, hbe, -⟩ := hbody
  refine readsBack_of_eq hΓ hctx hsub (.lam hc hdd hbd) (.lam hc hdp hbp) fun T hT => ?_
  have ⟨B0, hbodyT, hT_inv⟩ := Defeq.lam_inv hT hΓ
  have ⟨_, hπ⟩ := hT_inv.right
  have ⟨⟨_, hDT⟩, ⟨_, hBT⟩⟩ := hπ.forallE_inv
  have hD2 := Defeq.retype L.hE hΓ (hDD.trans hde) hDT
  have hB1 := Defeq.snocConv hDD.symm (hbe _ (Defeq.snocConv hDD hbodyT))
  exact hT_inv.symm.conv (.lamDF hD2 hBT (Defeq.snocConv hD2 hBT) hB1 (Defeq.snocConv hD2 hB1))

/-- A `Pi` node over a read-back domain and codomain reads back as the Π. -/
theorem readsBack_pi {L : LogicalWorld} {k n : Nat} {Γ : Metalean.Ctx L.ζ L.ps.length 0 n}
    {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n} {φ : U32 → Option (Var k)} {sub : Subst L.ζ L.ps.length k n}
    (hΓ : L.E[Γ] ⊢ ok) (hctx : CtxEquiv L.E Ξ.toCtx Γ) (hsub : SubstEquiv L.E Γ sub Ξ.letSubst)
    {r rd rb : U32} (hc : L.nodes r.val = some (.Pi rd rb))
    {D Drep : Expr L.ζ L.ps.length n} {B : Expr L.ζ L.ps.length (n + 1)} {u : Level L.ps.length}
    {Dr' : Expr L.ζ L.ps.length k} (hDD : L.E[Γ] ⊢ D ≡ Drep : .sort u)
    (hdd : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ rd Dr')
    (hdp : ExprProjTeleOK L.E L.B L.nodes rd Dr') (hde : L.E[Γ] ⊢ Drep ≡ Dr'.subst sub : .sort u)
    (hbody : ReadsBackType L (Γ.snoc Drep) (Ξ.snocVar Dr') (liftFree φ) sub.lift rb B) :
    ReadsBack L Γ Ξ φ sub r (.forallE D B) := by
  obtain ⟨Br', hbd, hbp, hbe, -⟩ := hbody
  refine readsBack_of_eq hΓ hctx hsub (.pi hc hdd hbd) (.pi hc hdp hbp) fun T hT => ?_
  have ⟨_, _, hDT, hBT, hT_inv⟩ := Defeq.forallE_ty_inv hT
  have hD2 := Defeq.retype L.hE hΓ (hDD.trans hde) hDT
  have hB1 := Defeq.snocConv hDD.symm (hbe _ (Defeq.snocConv hDD hBT))
  exact hT_inv.symm.conv (.forallEDF hD2 hB1 (Defeq.snocConv hD2 hB1))

/-! ### Subterms -/

/-- The term `e'` is `e` applied to zero or more arguments. -/
inductive AppSpineOver (W : Nbe.World) (e : U32) : U32 → Prop where
  | refl : AppSpineOver W e e
  | app {f a e'} : W.node e' = some (.App f a) → AppSpineOver W e f → AppSpineOver W e e'

theorem AppSpineOver.mono {W W' : Nbe.World} (hX : WorldExtends W W') {e e' : U32}
    (h : AppSpineOver W e e') : AppSpineOver W' e e' := by
  induction h with
  | refl => exact .refl
  | app hc _ ih => exact .app (hX.node _ _ hc) ih

theorem AppSpineOver.trans {W : Nbe.World} {e₁ e₂ e₃ : U32} (h₁ : AppSpineOver W e₁ e₂)
    (h₂ : AppSpineOver W e₂ e₃) : AppSpineOver W e₁ e₃ := by
  induction h₂ with
  | refl => exact h₁
  | app hc _ ih => exact .app hc ih

section
variable {W : Nbe.World} {ps : List U32} {e : U32}

theorem TermLevelsIn.app_inv {f a : U32} (hc : W.node e = some (.App f a)) (h : TermLevelsIn W ps e) :
    TermLevelsIn W ps f ∧ TermLevelsIn W ps a := by
  cases h with
  | app hc' hf ha => rw [hc] at hc'; cases hc'; exact ⟨hf, ha⟩
  | _ => simp_all

theorem TermLevelsIn.lam_inv {t b : U32} (hc : W.node e = some (.Lam t b)) (h : TermLevelsIn W ps e) :
    TermLevelsIn W ps t ∧ TermLevelsIn W ps b := by
  cases h with
  | lam hc' ht hb => rw [hc] at hc'; cases hc'; exact ⟨ht, hb⟩
  | _ => simp_all

theorem TermLevelsIn.pi_inv {t b : U32} (hc : W.node e = some (.Pi t b)) (h : TermLevelsIn W ps e) :
    TermLevelsIn W ps t ∧ TermLevelsIn W ps b := by
  cases h with
  | pi hc' ht hb => rw [hc] at hc'; cases hc'; exact ⟨ht, hb⟩
  | _ => simp_all

theorem TermLevelsIn.proj_inv {o i s : U32} (hc : W.node e = some (.Proj o i s)) (h : TermLevelsIn W ps e) :
    TermLevelsIn W ps s := by
  cases h with
  | proj hc' hs => rw [hc] at hc'; cases hc'; exact hs
  | _ => simp_all

theorem TermLevelsIn.const_inv {c : U32} {us : expr_ast.universe_args.UniverseArgs}
    (hc : W.node e = some (.Const c us)) (h : TermLevelsIn W ps e) :
    ∀ j ∈ UniverseArgs.toList us, W.LevelUsesOnly j ps := by
  cases h with
  | const hc' hu => rw [hc] at hc'; cases hc'; exact hu
  | _ => simp_all

theorem TermLevelsIn.of_spine {e' : U32} (h : AppSpineOver W e e') (hl : TermLevelsIn W ps e') :
    TermLevelsIn W ps e := by
  induction h with
  | refl => exact hl
  | app hc _ ih => exact ih (hl.app_inv hc).1

end

end Layered.Check
