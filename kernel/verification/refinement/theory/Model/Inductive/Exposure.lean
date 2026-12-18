module

public import Model.Inductive.BlockWF
public import Model.Inductive.Generate
public import Model.Inductive.ReadsTheory
public import Model.Inductive.RecBuild
meta import Model.ProofParts

/-!
# Canonical head exposure, `defAuxEnv`, and container specialization (`Model.Inductive.Exposure`)

- `dexprToOpen`, `openAtDepth`, `dexprOpenAt`, and `OpenTermH.LvlMapEq` structural lemmas.
- `ExposeStepCanon`, `exposeStepCanon_det`, `exposeStepCanon_not_pi`, `exposeStepT_to_canon`,
  `exposeStepCanon_lvlMapEq`, `lvlMapEq_peel`, `unannotatesT_lvlMapEq`.
- `DefRowsRead`, `reads_substOne`, `reads_substLevels`, `reads_exposeStepCanon`,
  `reads_unannotates`, `reads_lvlMapEq_defeq`, `reads_lvlMapEq_exists`, `reads_ctxEquiv`.
- `defAuxSigs`, `defAuxHead`, `defAuxEnv`, `defAuxRoles`, `unfoldDefAux`, `defAuxEnv_envWF`,
  `defAuxEnv_defRowsRead`, `unfoldDefAux_pub`, `unfoldDefAux_defeq`, `defAux_to_noRec`,
  `defAux_reads_meet`, `Expr.avoidsVar_rename`.
- `specOpen`, commutation lemmas, `unannotatesT_total`, `univCopy_lvlEq`,
  `specOpen_lvlMapEq_copyLevels_instTerms`, `reads_openAtDepth_iff`, `specOpen_reads`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Leap.SessionTheory (DExpr SessionHead AuxEntryAt AuxKeyAt univCopy univOffset univIsNotZero
  univMaxHas univMkMax univMkImax famAxSigs famAxPrefix famAxHeadOf axEnvPrefix axEnvPrefix_sigs
  CtxEquiv sigsPrefix_eq)
open Layered.Check (localTeleMap)
open Leap.SessionTheory (ctxEquiv_refl ctxEquiv_toRight app_typed_congr canonicalProjTerm_typing_inv)

/-! ### 0. `dexprToOpen`, `openAtDepth`, `dexprOpenAt`, and `LvlMapEq` lemmas -/

/-- Convert a `DExpr SessionHead` to an `OpenTerm` structurally (inverse of `OpenTerm.toClosedDExpr`
on closed terms; definitionally equal to `OpenTerm.ofDExpr`). -/
abbrev dexprToOpen : DExpr SessionHead → OpenTerm := OpenTerm.ofDExpr

/-- Open the `xs.length` outer block parameters sitting immediately above `cb` inner binders. -/
def openAtDepth (cb : Nat) (xs : List Nat) (t : OpenTerm) : OpenTerm :=
  t.mapVars
    (fun d i =>
      if h : cb + d ≤ i ∧ i - (cb + d) < xs.length then
        .free (xs[xs.length - 1 - (i - (cb + d))]'(by omega))
      else .bound i)
    (fun _ x => .free x) 0

/-- Open a registry entry's abstracted parameter tree (`cb = 0`) at the block parameter IDs `P`. -/
def dexprOpenAt (P : List OpenBinderT) (d : DExpr SessionHead) : OpenTerm :=
  openAtDepth 0 (P.map Prod.fst) (dexprToOpen d)

theorem openTermH_lvlMapEq_refl {Hd : Type} : ∀ e : OpenTermH Hd, OpenTermH.LvlMapEq e e
  | .bound _ => .bound
  | .free _ => .free
  | .sort _ => .sort fun _ => rfl
  | .const _ us => .const (by
      induction us with
      | nil => exact .nil
      | cons _ _ ih => exact .cons (fun _ => rfl) ih)
  | .app f a => .app (openTermH_lvlMapEq_refl f) (openTermH_lvlMapEq_refl a)
  | .lam t b => .lam (openTermH_lvlMapEq_refl t) (openTermH_lvlMapEq_refl b)
  | .pi t b => .pi (openTermH_lvlMapEq_refl t) (openTermH_lvlMapEq_refl b)
  | .letE t v b => .letE (openTermH_lvlMapEq_refl t) (openTermH_lvlMapEq_refl v) (openTermH_lvlMapEq_refl b)
  | .proj _ _ s => .proj (openTermH_lvlMapEq_refl s)
  | .natLit _ => .natLit
  | .strLit _ => .strLit

theorem openTermH_lvlMapEq_symm {Hd : Type} {x y : OpenTermH Hd}
    (h : OpenTermH.LvlMapEq x y) : OpenTermH.LvlMapEq y x := by
  induction h with
  | bound => exact .bound
  | free => exact .free
  | sort hl => exact .sort fun φ => (hl φ).symm
  | const hls =>
    exact .const (by
      induction hls with
      | nil => exact .nil
      | cons h1 _ ih => exact .cons (fun φ => (h1 φ).symm) ih)
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .letE ih1 ih2 ih3
  | proj _ ih => exact .proj ih
  | natLit => exact .natLit
  | strLit => exact .strLit

theorem openTermH_lvlMapEq_trans {Hd : Type} {x y z : OpenTermH Hd}
    (h1 : OpenTermH.LvlMapEq x y) (h2 : OpenTermH.LvlMapEq y z) : OpenTermH.LvlMapEq x z := by
  induction h1 generalizing z with
  | bound => cases h2; exact .bound
  | free => cases h2; exact .free
  | sort hl1 =>
    cases h2 with
    | sort hl2 => exact .sort fun φ => (hl1 φ).trans (hl2 φ)
  | const hls1 =>
    cases h2 with
    | @const _ _ ls₃ hls2 =>
      exact .const (by
        clear * - hls1 hls2
        induction hls1 generalizing ls₃ with
        | nil => cases hls2; exact .nil
        | cons ha _ ih =>
          cases hls2 with
          | cons hb htl => exact .cons (fun φ => (ha φ).trans (hb φ)) (ih htl))
  | app _ _ ih1 ih2 =>
    cases h2 with
    | app ha hb => exact .app (ih1 ha) (ih2 hb)
  | lam _ _ ih1 ih2 =>
    cases h2 with
    | lam ha hb => exact .lam (ih1 ha) (ih2 hb)
  | pi _ _ ih1 ih2 =>
    cases h2 with
    | pi ha hb => exact .pi (ih1 ha) (ih2 hb)
  | letE _ _ _ ih1 ih2 ih3 =>
    cases h2 with
    | letE ha hb hc => exact .letE (ih1 ha) (ih2 hb) (ih3 hc)
  | proj _ ih =>
    cases h2 with
    | proj hs => exact .proj (ih hs)
  | natLit => cases h2; exact .natLit
  | strLit => cases h2; exact .strLit

theorem openTermH_lvlMapEq_apps {Hd : Type} {f₁ f₂ : OpenTermH Hd}
    {xs₁ xs₂ : List (OpenTermH Hd)}
    (hf : OpenTermH.LvlMapEq f₁ f₂) (hxs : List.Forall₂ OpenTermH.LvlMapEq xs₁ xs₂) :
    OpenTermH.LvlMapEq (f₁.apps xs₁) (f₂.apps xs₂) := by
  induction hxs generalizing f₁ f₂ with
  | nil => exact hf
  | cons h1 _ ih => exact ih (.app hf h1)

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {l₁ l₁' : List α} {l₂ l₂' : List β}
    (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ R l₁' l₂') :
    List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂') := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem openTermH_lvlMapEq_spine {Hd : Type} {x y : OpenTermH Hd}
    (h : OpenTermH.LvlMapEq x y) :
    OpenTermH.LvlMapEq x.spine.1 y.spine.1 ∧
    List.Forall₂ OpenTermH.LvlMapEq x.spine.2 y.spine.2 := by
  induction h with
  | app _ ha ihf _ =>
    exact ⟨ihf.1, forall₂_append ihf.2 (.cons ha .nil)⟩
  | bound => exact ⟨.bound, .nil⟩
  | free => exact ⟨.free, .nil⟩
  | sort hl => exact ⟨.sort hl, .nil⟩
  | const hls => exact ⟨.const hls, .nil⟩
  | lam h1 h2 => exact ⟨.lam h1 h2, .nil⟩
  | pi h1 h2 => exact ⟨.pi h1 h2, .nil⟩
  | letE h1 h2 h3 => exact ⟨.letE h1 h2 h3, .nil⟩
  | proj hs => exact ⟨.proj hs, .nil⟩
  | natLit => exact ⟨.natLit, .nil⟩
  | strLit => exact ⟨.strLit, .nil⟩

theorem openTermH_lvlMapEq_mapVars {Hd : Type}
    (fb₁ fb₂ : Nat → Nat → OpenTermH Hd) (ff₁ ff₂ : Nat → Nat → OpenTermH Hd)
    (hfb : ∀ d i, OpenTermH.LvlMapEq (fb₁ d i) (fb₂ d i))
    (hff : ∀ d x, OpenTermH.LvlMapEq (ff₁ d x) (ff₂ d x))
    {x y : OpenTermH Hd} (d : Nat) (h : OpenTermH.LvlMapEq x y) :
    OpenTermH.LvlMapEq (x.mapVars fb₁ ff₁ d) (y.mapVars fb₂ ff₂ d) := by
  induction h generalizing d with
  | bound => exact hfb d _
  | free => exact hff d _
  | sort hl => exact .sort hl
  | const hls => exact .const hls
  | app _ _ ih1 ih2 => exact .app (ih1 d) (ih2 d)
  | lam _ _ ih1 ih2 => exact .lam (ih1 d) (ih2 (d + 1))
  | pi _ _ ih1 ih2 => exact .pi (ih1 d) (ih2 (d + 1))
  | letE _ _ _ ih1 ih2 ih3 => exact .letE (ih1 d) (ih2 d) (ih3 (d + 1))
  | proj _ ih => exact .proj (ih d)
  | natLit => exact .natLit
  | strLit => exact .strLit

theorem openTermH_lvlMapEq_shift {Hd : Type} {x y : OpenTermH Hd}
    (h : OpenTermH.LvlMapEq x y) (n : Nat) :
    OpenTermH.LvlMapEq (x.shift n) (y.shift n) :=
  openTermH_lvlMapEq_mapVars _ _ _ _
    (fun _ _ => .bound) (fun _ _ => .free) 0 h

theorem openTermH_lvlMapEq_substOne {Hd : Type} {b₁ b₂ v₁ v₂ : OpenTermH Hd}
    (hb : OpenTermH.LvlMapEq b₁ b₂) (hv : OpenTermH.LvlMapEq v₁ v₂) (d : Nat) :
    OpenTermH.LvlMapEq (b₁.substOne v₁ d) (b₂.substOne v₂ d) :=
  openTermH_lvlMapEq_mapVars _ _ _ _
    (fun d' i => by
      split
      · exact .bound
      · split
        · exact openTermH_lvlMapEq_shift hv d'
        · exact .bound)
    (fun _ _ => .free) d hb

theorem ulevel_subst_eval_congr {ps : List Name} {us₁ us₂ : List ULevel}
    (hus : List.Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ) us₁ us₂) :
    ∀ (l : ULevel) (φ : Name → Nat),
      (l.subst ps us₁).eval φ = (l.subst ps us₂).eval φ
  | .zero, _ => rfl
  | .succ l, φ => congrArg (· + 1) (ulevel_subst_eval_congr hus l φ)
  | .max a b, φ =>
      congrArg₂ Nat.max (ulevel_subst_eval_congr hus a φ) (ulevel_subst_eval_congr hus b φ)
  | .imax a b, φ => by
      simp only [ULevel.subst, ULevel.eval, ulevel_subst_eval_congr hus a φ,
        ulevel_subst_eval_congr hus b φ]
  | .param n, φ => by
      simp only [ULevel.subst]
      cases hidx : ps.idxOf? n with
      | none => rfl
      | some i =>
        dsimp only
        by_cases hi : i < us₁.length
        · have hi₂ : i < us₂.length := hus.length_eq ▸ hi
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi₂, Option.getD_some, Option.getD_some]
          exact (List.forall₂_iff_get.mp hus).2 i hi hi₂ φ
        · have hi₂ : ¬ i < us₂.length := hus.length_eq ▸ hi
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
              List.getElem?_eq_none (Nat.le_of_not_lt hi₂)]

theorem openTermH_lvlMapEq_substLevels {Hd : Type} {ps : List Name} {us₁ us₂ : List ULevel}
    (hus : List.Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ) us₁ us₂) :
    ∀ e : OpenTermH Hd, OpenTermH.LvlMapEq (e.substLevels ps us₁) (e.substLevels ps us₂)
  | .bound _ => .bound
  | .free _ => .free
  | .sort l => .sort (ulevel_subst_eval_congr hus l)
  | .const _ ls => .const (by
      induction ls with
      | nil => exact .nil
      | cons l _ ih => exact .cons (ulevel_subst_eval_congr hus l) ih)
  | .app f a => .app (openTermH_lvlMapEq_substLevels hus f) (openTermH_lvlMapEq_substLevels hus a)
  | .lam t b => .lam (openTermH_lvlMapEq_substLevels hus t) (openTermH_lvlMapEq_substLevels hus b)
  | .pi t b => .pi (openTermH_lvlMapEq_substLevels hus t) (openTermH_lvlMapEq_substLevels hus b)
  | .letE t v b =>
      .letE (openTermH_lvlMapEq_substLevels hus t) (openTermH_lvlMapEq_substLevels hus v)
        (openTermH_lvlMapEq_substLevels hus b)
  | .proj _ _ s => .proj (openTermH_lvlMapEq_substLevels hus s)
  | .natLit _ => .natLit
  | .strLit _ => .strLit

theorem openTermH_closedAt_mono {Hd : Type} {t : OpenTermH Hd} :
    ∀ {d₁ d₂ : Nat}, d₁ ≤ d₂ → t.ClosedAt d₁ → t.ClosedAt d₂ := by
  induction t with
  | bound i => intro _ _ hle h; exact Nat.lt_of_lt_of_le h hle
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ _ _; trivial
  | app _ _ ih1 ih2 => intro _ _ hle ⟨h1, h2⟩; exact ⟨ih1 hle h1, ih2 hle h2⟩
  | lam _ _ ih1 ih2 => intro _ _ hle ⟨h1, h2⟩; exact ⟨ih1 hle h1, ih2 (Nat.succ_le_succ hle) h2⟩
  | pi _ _ ih1 ih2 => intro _ _ hle ⟨h1, h2⟩; exact ⟨ih1 hle h1, ih2 (Nat.succ_le_succ hle) h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro _ _ hle ⟨h1, h2, h3⟩; exact ⟨ih1 hle h1, ih2 hle h2, ih3 (Nat.succ_le_succ hle) h3⟩
  | proj _ _ _ ih => intro _ _ hle h; exact ih hle h

theorem openTermH_shift_of_closedAt {Hd : Type} {t : OpenTermH Hd} :
    ∀ {k d : Nat}, t.ClosedAt d →
      t.mapVars (fun d' i => .bound (if i < d' then i else i + k)) (fun _ x => .free x) d = t := by
  induction t with
  | bound i => intro k d h; dsimp [OpenTermH.ClosedAt] at h; simp [OpenTermH.mapVars, h]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _ _; rfl
  | app _ _ ih1 ih2 => intro _ _ ⟨h1, h2⟩; simp only [OpenTermH.mapVars, ih1 h1, ih2 h2]
  | lam _ _ ih1 ih2 => intro _ _ ⟨h1, h2⟩; simp only [OpenTermH.mapVars, ih1 h1, ih2 h2]
  | pi _ _ ih1 ih2 => intro _ _ ⟨h1, h2⟩; simp only [OpenTermH.mapVars, ih1 h1, ih2 h2]
  | letE _ _ _ ih1 ih2 ih3 => intro _ _ ⟨h1, h2, h3⟩; simp only [OpenTermH.mapVars, ih1 h1, ih2 h2, ih3 h3]
  | proj _ _ _ ih => intro _ _ h; simp only [OpenTermH.mapVars, ih h]

theorem openTermH_shift_eq_self {Hd : Type} {t : OpenTermH Hd} (ht : t.ClosedAt 0) (k : Nat) :
    t.shift k = t :=
  openTermH_shift_of_closedAt ht

theorem openTermH_substOne_of_closedAt {Hd : Type} {v : OpenTermH Hd} {t : OpenTermH Hd} :
    ∀ {d : Nat}, t.ClosedAt d → t.substOne v d = t := by
  induction t with
  | bound i => intro d h; dsimp [OpenTermH.ClosedAt] at h; simp [OpenTermH.substOne, OpenTermH.mapVars, h]
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; rfl
  | app _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact congrArg₂ OpenTermH.app (ih1 h1) (ih2 h2)
  | lam _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact congrArg₂ OpenTermH.lam (ih1 h1) (ih2 h2)
  | pi _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact congrArg₂ OpenTermH.pi (ih1 h1) (ih2 h2)
  | letE _ _ _ ih1 ih2 ih3 =>
    intro _ ⟨h1, h2, h3⟩
    exact congrArg₂ (OpenTermH.letE · · _) (ih1 h1) (ih2 h2) |>.trans (congrArg (OpenTermH.letE _ _) (ih3 h3))
  | proj _ _ _ ih => intro _ h; exact congrArg (OpenTermH.proj _ _) (ih h)

theorem openTermH_closedAt_substOne {Hd : Type} {v : OpenTermH Hd} (hv : v.ClosedAt 0) {b : OpenTermH Hd} :
    ∀ {d : Nat}, b.ClosedAt (d + 1) → (b.substOne v d).ClosedAt d := by
  induction b with
  | bound i =>
    intro d h
    dsimp [OpenTermH.ClosedAt] at h
    simp only [OpenTermH.substOne, OpenTermH.mapVars]
    split
    · exact ‹i < d›
    · split
      · rw [openTermH_shift_eq_self hv]
        exact openTermH_closedAt_mono (Nat.zero_le d) hv
      · dsimp [OpenTermH.ClosedAt]; omega
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
  | app _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro _ ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => intro _ h; exact ih h

theorem openTermH_closedAt_apps {Hd : Type} {f : OpenTermH Hd} {xs : List (OpenTermH Hd)} {d : Nat}
    (hf : f.ClosedAt d) (hxs : ∀ x ∈ xs, x.ClosedAt d) : (f.apps xs).ClosedAt d := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
      exact ih ⟨hf, hxs x (List.mem_cons_self ..)⟩ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

theorem openTermH_closedAt_spine {Hd : Type} : ∀ {e : OpenTermH Hd} {d : Nat},
    e.ClosedAt d → e.spine.1.ClosedAt d ∧ ∀ x ∈ e.spine.2, x.ClosedAt d
  | .app f a, d, ⟨hf, ha⟩ => by
      have ⟨h1, h2⟩ := openTermH_closedAt_spine hf
      exact ⟨h1, fun x hx => (List.mem_append.mp hx).elim (h2 x) (fun h => by rw [List.mem_singleton.mp h]; exact ha)⟩
  | .bound _, _, h => ⟨h, fun _ hx => nomatch hx⟩
  | .free _, _, _ => ⟨trivial, fun _ hx => nomatch hx⟩
  | .sort _, _, _ => ⟨trivial, fun _ hx => nomatch hx⟩
  | .const _ _, _, _ => ⟨trivial, fun _ hx => nomatch hx⟩
  | .lam _ _, _, h => ⟨h, fun _ hx => nomatch hx⟩
  | .pi _ _, _, h => ⟨h, fun _ hx => nomatch hx⟩
  | .letE _ _ _, _, h => ⟨h, fun _ hx => nomatch hx⟩
  | .proj _ _ _, _, h => ⟨h, fun _ hx => nomatch hx⟩
  | .natLit _, _, _ => ⟨trivial, fun _ hx => nomatch hx⟩
  | .strLit _, _, _ => ⟨trivial, fun _ hx => nomatch hx⟩

theorem openTermH_closedAt_substLevels {Hd : Type} {ps : List Name} {us : List ULevel} {t : OpenTermH Hd} :
    ∀ {d : Nat}, t.ClosedAt d → (t.substLevels ps us).ClosedAt d := by
  induction t with
  | bound _ => intro _ h; exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _ _; trivial
  | app _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | lam _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | pi _ _ ih1 ih2 => intro _ ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | letE _ _ _ ih1 ih2 ih3 => intro _ ⟨h1, h2, h3⟩; exact ⟨ih1 h1, ih2 h2, ih3 h3⟩
  | proj _ _ _ ih => intro _ h; exact ih h

theorem openTermH_spine_apps_eq {Hd : Type} : ∀ e : OpenTermH Hd, e.spine.1.apps e.spine.2 = e
  | .app f a => by
      have hfold : ∀ (g : OpenTermH Hd) (xs : List (OpenTermH Hd)) (y : OpenTermH Hd),
          g.apps (xs ++ [y]) = (g.apps xs).app y := by
        intro g xs y
        induction xs generalizing g with
        | nil => rfl
        | cons x xs ih => exact ih (.app g x)
      unfold OpenTermH.spine
      dsimp only
      rw [hfold, openTermH_spine_apps_eq f]
  | .bound _ | .free _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _
  | .proj _ _ _ | .natLit _ | .strLit _ => rfl

/-! ### 1. Canonical head exposure (`ExposeStepCanon`) and `LvlMapEq` bisimulation -/

/-- Canonical one-step head exposure (β, ζ, or δ using exact `substLevels` without `LvlMapEq`). -/
def ExposeStepCanon (rows₀ : List Row) (x y : OpenTerm) : Prop :=
  (∃ A b v rest, x.spine = (.lam A b, v :: rest) ∧ y = (b.substOne v 0).apps rest) ∨
  (∃ A v b rest, x.spine = (.letE A v b, rest) ∧ y = (b.substOne v 0).apps rest) ∨
  (∃ n us rest r v h, x.spine = (.const (.name n) us, rest) ∧
    r ∈ rows₀ ∧ r.name = n ∧ r.kind = .definition v h ∧
    r.unsafeFlag = false ∧ r.partialFlag = false ∧ us.length = r.params.length ∧
    y = (v.toOpen.substLevels r.params us).apps rest)

private theorem row_eq_of_name_eq_exp {rows : List Row} (hnd : (rows.map (·.name)).Nodup)
    {r₁ r₂ : Row} (h₁ : r₁ ∈ rows) (h₂ : r₂ ∈ rows) (hnm : r₁.name = r₂.name) :
    r₁ = r₂ := by
  induction rows with
  | nil => cases h₁
  | cons r rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁'
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨r₂, h₂', hnm.symm⟩) hnd.1
    · rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact absurd (List.mem_map.mpr ⟨r₁, h₁', hnm⟩) hnd.1
      · exact ih hnd.2 h₁' h₂'

/-- `ExposeStepCanon` is deterministic when `rows₀` has unique names. -/
theorem exposeStepCanon_det {rows₀ : List Row} (hnd : (rows₀.map (·.name)).Nodup)
    {x y₁ y₂ : OpenTerm}
    (h₁ : ExposeStepCanon rows₀ x y₁) (h₂ : ExposeStepCanon rows₀ x y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨A₁, b₁, v₁, rest₁, hsp₁, rfl⟩ | ⟨A₁, v₁, b₁, rest₁, hsp₁, rfl⟩ |
      ⟨n₁, us₁, rest₁, r₁, v₁, h₁', hsp₁, hr₁, hnm₁, hk₁, _, _, _, rfl⟩
  · rcases h₂ with ⟨A₂, b₂, v₂, rest₂, hsp₂, rfl⟩ | ⟨A₂, v₂, b₂, rest₂, hsp₂, rfl⟩ |
        ⟨n₂, us₂, rest₂, _, _, _, hsp₂, _⟩
    · rw [hsp₁] at hsp₂; injection hsp₂ with h1 h2; injection h1; injection h2; subst_vars; rfl
    · rw [hsp₁] at hsp₂; cases hsp₂
    · rw [hsp₁] at hsp₂; cases hsp₂
  · rcases h₂ with ⟨A₂, b₂, v₂, rest₂, hsp₂, rfl⟩ | ⟨A₂, v₂, b₂, rest₂, hsp₂, rfl⟩ |
        ⟨n₂, us₂, rest₂, _, _, _, hsp₂, _⟩
    · rw [hsp₁] at hsp₂; cases hsp₂
    · rw [hsp₁] at hsp₂; injection hsp₂ with h1 h2; injection h1; subst_vars; rfl
    · rw [hsp₁] at hsp₂; cases hsp₂
  · rcases h₂ with ⟨A₂, b₂, v₂, rest₂, hsp₂, rfl⟩ | ⟨A₂, v₂, b₂, rest₂, hsp₂, rfl⟩ |
        ⟨n₂, us₂, rest₂, r₂, v₂, h₂', hsp₂, hr₂, hnm₂, hk₂, _, _, _, rfl⟩
    · rw [hsp₁] at hsp₂; cases hsp₂
    · rw [hsp₁] at hsp₂; cases hsp₂
    · rw [hsp₁] at hsp₂
      injection hsp₂ with h1 h2
      injection h1 with hnEq husEq
      injection hnEq with hnEq
      subst hnEq; subst husEq; subst h2
      have hrEq := row_eq_of_name_eq_exp hnd hr₁ hr₂ (hnm₁.trans hnm₂.symm)
      subst hrEq
      rw [hk₁] at hk₂
      injection hk₂ with hvEq
      subst hvEq
      rfl

/-- `.pi` is never an `ExposeStepCanon` redex. -/
theorem exposeStepCanon_not_pi {rows₀ : List Row} {A B y : OpenTerm} :
    ¬ ExposeStepCanon rows₀ (.pi A B) y := by
  rintro (⟨_, _, _, _, hsp, _⟩ | ⟨_, _, _, _, hsp, _⟩ | ⟨_, _, _, _, _, _, hsp, _⟩) <;>
    simp [OpenTermH.spine] at hsp

/-- `ExposeStepT` bisimulates `ExposeStepCanon` up to `OpenTermH.LvlMapEq`. -/
theorem exposeStepT_to_canon {rows₀ : List Row} {x₀ x y : OpenTerm}
    (hlvl : OpenTermH.LvlMapEq x₀ x) (hstep : ExposeStepT rows₀ x y) :
    ∃ y₀, ExposeStepCanon rows₀ x₀ y₀ ∧ OpenTermH.LvlMapEq y₀ y := by
  have ⟨hHd, hArgs⟩ := openTermH_lvlMapEq_spine hlvl
  generalize hhd0 : x₀.spine.1 = hd₀ at hHd
  generalize hargs0 : x₀.spine.2 = args₀ at hArgs
  rcases hstep with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
      ⟨n, us, rest, r, v, h, V', hsp, hr, hnm, hk, hu, hp, hlen, hV', rfl⟩
  · rw [hsp] at hHd hArgs
    cases hHd with
    | @lam A₀ b₀ _ _ _ hb =>
      cases hArgs with
      | @cons v₀ _ rest₀ _ hv hrest =>
        exact ⟨(b₀.substOne v₀ 0).apps rest₀,
          Or.inl ⟨A₀, b₀, v₀, rest₀, Prod.ext hhd0 hargs0, rfl⟩,
          openTermH_lvlMapEq_apps (openTermH_lvlMapEq_substOne hb hv 0) hrest⟩
  · rw [hsp] at hHd hArgs
    cases hHd with
    | @letE A₀ v₀ b₀ _ _ _ _ hv hb =>
      exact ⟨(b₀.substOne v₀ 0).apps args₀,
        Or.inr (Or.inl ⟨A₀, v₀, b₀, args₀, Prod.ext hhd0 hargs0, rfl⟩),
        openTermH_lvlMapEq_apps (openTermH_lvlMapEq_substOne hb hv 0) hArgs⟩
  · rw [hsp] at hHd hArgs
    cases hHd with
    | @const _ us₀ _ hus =>
      exact ⟨(v.toOpen.substLevels r.params us₀).apps args₀,
        Or.inr (Or.inr ⟨n, us₀, args₀, r, v, h, Prod.ext hhd0 hargs0,
          hr, hnm, hk, hu, hp, hus.length_eq.trans hlen, rfl⟩),
        openTermH_lvlMapEq_apps
          (openTermH_lvlMapEq_trans (openTermH_lvlMapEq_substLevels hus v.toOpen) hV') hArgs⟩

/-- `ExposeStepCanon` bisimulates itself up to `OpenTermH.LvlMapEq`. -/
theorem exposeStepCanon_lvlMapEq {rows₀ : List Row} {x₁ x₂ y₁ : OpenTerm}
    (hlvl : OpenTermH.LvlMapEq x₁ x₂) (hstep : ExposeStepCanon rows₀ x₁ y₁) :
    ∃ y₂, ExposeStepCanon rows₀ x₂ y₂ ∧ OpenTermH.LvlMapEq y₁ y₂ := by
  have hT : ExposeStepT rows₀ x₁ y₁ := by
    rcases hstep with h1 | h2 | ⟨n, us, rest, r, v, h, hsp, hr, hnm, hk, hu, hp, hlen, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨n, us, rest, r, v, h, v.toOpen.substLevels r.params us,
        hsp, hr, hnm, hk, hu, hp, hlen, openTermH_lvlMapEq_refl _, rfl⟩)
  obtain ⟨y₂, hstep₂, hlvl₂⟩ := exposeStepT_to_canon (openTermH_lvlMapEq_symm hlvl) hT
  exact ⟨y₂, hstep₂, openTermH_lvlMapEq_symm hlvl₂⟩

/-- `OpenTermH.LvlMapEq` commutes with `.pi` peeling. -/
theorem lvlMapEq_peel {A₁ B₁ x₂ : OpenTerm}
    (hlvl : OpenTermH.LvlMapEq (.pi A₁ B₁) x₂) :
    ∃ A₂ B₂, x₂ = .pi A₂ B₂ ∧ OpenTermH.LvlMapEq A₁ A₂ ∧ OpenTermH.LvlMapEq B₁ B₂ ∧
      ∀ i : Nat, OpenTermH.LvlMapEq (B₁.substOne (.free i) 0) (B₂.substOne (.free i) 0) := by
  cases hlvl with
  | pi hA hB =>
    exact ⟨_, _, rfl, hA, hB, fun i => openTermH_lvlMapEq_substOne hB .free 0⟩

private theorem gadgetArg_lvlMapEq {unary binary : List Name} {x₀ x a : OpenTerm}
    (hlvl : OpenTermH.LvlMapEq x₀ x) (hg : OpenTerm.gadgetArg unary binary x = some a) :
    ∃ a₀, OpenTerm.gadgetArg unary binary x₀ = some a₀ ∧ OpenTermH.LvlMapEq a₀ a := by
  have ⟨hHd, hArgs⟩ := openTermH_lvlMapEq_spine hlvl
  generalize hhd0 : x₀.spine.1 = hd₀ at hHd
  generalize hargs0 : x₀.spine.2 = args₀ at hArgs
  unfold OpenTerm.gadgetArg at hg ⊢
  cases hsp : x.spine with
  | mk hd args =>
    rw [hsp] at hg hHd hArgs
    cases hd with
    | const ch ls =>
      cases ch with
      | name n =>
        cases hHd with
        | @const _ ls₀ _ _ =>
          cases args with
          | nil => cases hg
          | cons arg1 rest =>
            cases hArgs with
            | @cons a₀ _ rest₀ _ ha hrest =>
              cases rest with
              | nil =>
                cases hrest with
                | nil =>
                  dsimp only at hg
                  split at hg
                  · injection hg with hEq; subst hEq
                    have hsp0 : x₀.spine = (.const (.name n) ls₀, ([a₀])) :=
                      Prod.ext hhd0 hargs0
                    rw [hsp0]; simp only [*, ↓reduceIte]; exact ⟨a₀, rfl, ha⟩
                  · cases hg
              | cons arg2 rest2 =>
                cases hrest with
                | @cons a₁ _ rest₁ _ _ hrest2 =>
                  cases rest2 with
                  | nil =>
                    cases hrest2 with
                    | nil =>
                      dsimp only at hg
                      split at hg
                      · injection hg with hEq; subst hEq
                        have hsp0 : x₀.spine = (.const (.name n) ls₀, ([a₀, a₁])) :=
                          Prod.ext hhd0 hargs0
                        rw [hsp0]; simp only [*, ↓reduceIte]; exact ⟨a₀, rfl, ha⟩
                      · cases hg
                  | cons _ _ => cases hg
      | priv _ => cases hg
    | bound _ | free _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _
    | proj _ _ _ | natLit _ | strLit _ => cases hg

private theorem gadgetArg_lvlMapEq_none {unary binary : List Name} {x₀ x : OpenTerm}
    (hlvl : OpenTermH.LvlMapEq x₀ x) (hg : OpenTerm.gadgetArg unary binary x = none) :
    OpenTerm.gadgetArg unary binary x₀ = none := by
  cases hg0 : OpenTerm.gadgetArg unary binary x₀ with
  | none => rfl
  | some a₀ =>
    obtain ⟨a, ha, _⟩ := gadgetArg_lvlMapEq (openTermH_lvlMapEq_symm hlvl) hg0
    rw [hg] at ha; cases ha

/-- `UnannotatesT` respects `OpenTermH.LvlMapEq`. -/
theorem unannotatesT_lvlMapEq {unary binary : List Name} {x₀ x y : OpenTerm}
    (hlvl : OpenTermH.LvlMapEq x₀ x) (hu : UnannotatesT unary binary x y) :
    ∃ y₀, UnannotatesT unary binary x₀ y₀ ∧ OpenTermH.LvlMapEq y₀ y := by
  induction hu generalizing x₀ with
  | done hnone =>
      exact ⟨x₀, .done (gadgetArg_lvlMapEq_none hlvl hnone), hlvl⟩
  | strip harg _ ih =>
      obtain ⟨a₀, harg₀, haLvl⟩ := gadgetArg_lvlMapEq hlvl harg
      obtain ⟨y₀, hu₀, hyLvl⟩ := ih haLvl
      exact ⟨y₀, .strip harg₀ hu₀, hyLvl⟩

/-! ### 2. One-step exposure and unannotation soundness on `Reads` -/

/-- Every safe total definition row in `rows₀` has a typed reading and δ-unfolding law in `(E, ρ)`. -/
def DefRowsRead {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) (rows₀ : List Row) : Prop :=
  ∀ r ∈ rows₀, ∀ val hints, r.kind = .definition val hints →
    r.unsafeFlag = false → r.partialFlag = false →
    ∃ (rc : RoleCoord (ζ := ζ)) (hnd : r.params.Nodup)
      (ty₀ v₀ : Expr ζ r.params.length 0),
      ρ.coord r.name = some rc ∧
      Reads E .all ρ r.params hnd .nil (fun _ => none) val v₀ ∧
      (E[.nil] ⊢ v₀ : ty₀) ∧
      (∃ (ls : List (Level 0)) (t : Expr ζ 0 0), ls.length = r.params.length ∧ ρ.denote rc ls = some t) ∧
      ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = r.params.length)
        (t : Expr ζ ℓ 0),
        let lsFun : Param r.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
        ρ.denote rc ls = some t → (E[.nil] ⊢ t ≡ v₀{lsFun} : ty₀{lsFun})

/-! #### 2.1 Substitution and renaming under local binders -/

private theorem localRen_id {ζ : Sigs} {E : Env ζ} {ℓ m : Nat} {Γ : Ctx ζ ℓ 0 m} :
    SubstRen E .all Γ Γ Subst.id :=
  fun v => .renamed v rfl (by simp)

private theorem localRen_wkRight {ζ : Sigs} {E : Env ζ} {ℓ n m : Nat}
    {Γ₁ : Ctx ζ ℓ 0 n} {Γ₂ : Ctx ζ ℓ 0 m} {σ : Subst ζ ℓ n m}
    (h : SubstRen E .all Γ₁ Γ₂ σ) (A : Expr ζ ℓ m) :
    SubstRen E .all Γ₁ (Γ₂.snoc A) (fun v => (σ v).wk) := fun v => by
  have hsub : ((Γ₁.get v).subst σ).wk = (Γ₁.get v).subst (fun w => (σ w).wk) := by
    simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
  cases h v with
  | typed d => exact .typed (by rw [← hsub]; exact d.wk A)
  | renamed w hw htype =>
    refine .renamed w.castSucc (by simp [hw, Expr.wk]) ?_
    rw [← hsub, ← htype]; simp

private structure LocalTeleRen {ζ : Sigs} (E : Env ζ) {ℓ n₁ m₁ n₂ m₂ : Nat}
    (Ξ₁ : LocalContext ζ ℓ n₁ m₁) (Ξ₂ : LocalContext ζ ℓ n₂ m₂)
    (σ : Subst ζ ℓ n₁ n₂) (τ : Subst ζ ℓ m₁ m₂) : Prop where
  ren : SubstRen E .all Ξ₁.toCtx Ξ₂.toCtx τ
  comm : ∀ v : Var n₁, (Ξ₁.letSubst v).subst τ = (σ v).subst Ξ₂.letSubst

private theorem LocalTeleRen.snocVar {ζ : Sigs} {E : Env ζ} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : LocalContext ζ ℓ n₁ m₁} {Ξ₂ : LocalContext ζ ℓ n₂ m₂}
    {σ : Subst ζ ℓ n₁ n₂} {τ : Subst ζ ℓ m₁ m₂}
    (h : LocalTeleRen E Ξ₁ Ξ₂ σ τ) (A : Expr ζ ℓ n₁) :
    LocalTeleRen E (Ξ₁.snocVar A) (Ξ₂.snocVar (A.subst σ)) σ.lift τ.lift where
  ren := by
    have hAeq : (A.subst Ξ₁.letSubst).subst τ = (A.subst σ).subst Ξ₂.letSubst := by
      rw [Expr.subst_subst, Expr.subst_subst]
      exact congrArg (Expr.subst · A) (funext h.comm)
    simpa only [LocalContext.toCtx, hAeq] using h.ren.lift (t := A.subst Ξ₁.letSubst)
  comm v := by
    simp only [LocalContext.letSubst]
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last]
    | cast w =>
      simp only [Subst.lift_castSucc]
      rw [Expr.wk_subst_lift, Expr.wk_subst_lift, h.comm w]

private theorem LocalTeleRen.snocLet {ζ : Sigs} {E : Env ζ} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : LocalContext ζ ℓ n₁ m₁} {Ξ₂ : LocalContext ζ ℓ n₂ m₂}
    {σ : Subst ζ ℓ n₁ n₂} {τ : Subst ζ ℓ m₁ m₂}
    (h : LocalTeleRen E Ξ₁ Ξ₂ σ τ) (A v : Expr ζ ℓ n₁) :
    LocalTeleRen E (Ξ₁.snocLet A v) (Ξ₂.snocLet (A.subst σ) (v.subst σ)) σ.lift τ where
  ren := h.ren
  comm w := by
    simp only [LocalContext.letSubst]
    cases w using Fin.lastCases with
    | last =>
      simp only [Subst.extend_last, Subst.lift_last, Expr.subst_var]
      rw [Expr.subst_subst, Expr.subst_subst]
      exact congrArg (Expr.subst · v) (funext h.comm)
    | cast u =>
      simp only [Subst.extend_castSucc, Subst.lift_castSucc]
      rw [h.comm u]
      simp only [Expr.wk, Expr.wkFrom_subst]
      congr 1; funext x
      have hx : Ren.wkFrom n₂ x = x.castSucc := by ext; simp [Ren.wkFrom, show x.val < n₂ by omega]
      rw [hx, Subst.extend_castSucc]

private theorem LocalTeleRen.wkRight {ζ : Sigs} {E : Env ζ} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : LocalContext ζ ℓ n₁ m₁} {Ξ₂ : LocalContext ζ ℓ n₂ m₂}
    {σ : Subst ζ ℓ n₁ n₂} {τ : Subst ζ ℓ m₁ m₂}
    (h : LocalTeleRen E Ξ₁ Ξ₂ σ τ) (A : Expr ζ ℓ n₂) :
    LocalTeleRen E Ξ₁ (Ξ₂.snocVar A) (fun v => (σ v).wk) (fun v => (τ v).wk) where
  ren := localRen_wkRight h.ren (A.subst Ξ₂.letSubst)
  comm v := by
    have h1 : (Ξ₁.letSubst v).subst (fun w => (τ w).wk) = ((Ξ₁.letSubst v).subst τ).wk := by
      simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]; rfl
    rw [h1, h.comm v]
    simp only [LocalContext.letSubst]
    exact (Expr.wk_subst_lift Ξ₂.letSubst (σ v)).symm

private theorem LocalTeleRen.snocLetRight {ζ : Sigs} {E : Env ζ} {ℓ n₁ m₁ n₂ m₂ : Nat}
    {Ξ₁ : LocalContext ζ ℓ n₁ m₁} {Ξ₂ : LocalContext ζ ℓ n₂ m₂}
    {σ : Subst ζ ℓ n₁ n₂} {τ : Subst ζ ℓ m₁ m₂}
    (h : LocalTeleRen E Ξ₁ Ξ₂ σ τ) (A v : Expr ζ ℓ n₂) :
    LocalTeleRen E Ξ₁ (Ξ₂.snocLet A v) (fun w => (σ w).wk) τ where
  ren := h.ren
  comm w := by
    rw [h.comm w]
    simp only [LocalContext.letSubst, Expr.wk, Expr.wkFrom_subst]
    congr 1; funext x
    have hx : Ren.wkFrom n₂ x = x.castSucc := by ext; simp [Ren.wkFrom, show x.val < n₂ by omega]
    rw [hx, Subst.extend_castSucc]

private theorem reads_wk_closed {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name} :
    ∀ {t : OpenTerm} {n d k m₁ m₂ : Nat}
      {Ξ₁ : LocalContext ζ ps.length (n + k) m₁}
      {Ξ₂ : LocalContext ζ ps.length (n + d + k) m₂}
      {τ : Subst ζ ps.length m₁ m₂}
      {φ₁ : Nat → Option (Var (n + k))} {φ₂ : Nat → Option (Var (n + d + k))}
      {e : Expr ζ ps.length (n + k)},
      t.ClosedAt k →
      (∀ x v, φ₁ x = some v → φ₂ x = some (Ren.liftN (Fin.castAdd d) k v)) →
      LocalTeleRen E Ξ₁ Ξ₂ (fun v => .var (Ren.liftN (Fin.castAdd d) k v)) τ →
      Reads E .all ρ ps hnd Ξ₁ φ₁ (OpenTerm.close priv t) e →
      Reads E .all ρ ps hnd Ξ₂ φ₂ (OpenTerm.close priv t) (e.rename (Ren.liftN (Fin.castAdd d) k)) := by
  intro t
  induction t with
  | bound i =>
    intro n d k m₁ m₂ Ξ₁ Ξ₂ τ φ₁ φ₂ e hcl _ _ hrd
    cases hrd with
    | bound hlt =>
      have hi : i < k := hcl
      have hvar : Ren.liftN (Fin.castAdd (n := n) d) k ⟨n + k - 1 - i, by omega⟩ =
          ⟨n + d + k - 1 - i, by omega⟩ := by
        have h1 : (⟨n + k - 1 - i, by omega⟩ : Var (n + k)) = Fin.natAdd n ⟨k - 1 - i, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [h1]
        have hnat : ∀ (k : Nat) (ρ : Ren n (n + d)) (j : Fin k), ρ.liftN k (j.natAdd n) = j.natAdd (n + d) := by
          intro k ρ
          induction k with
          | zero => intro j; exact j.elim0
          | succ k ih =>
            intro j
            cases j using Fin.lastCases with
            | last =>
              have ha : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := Fin.ext rfl
              have hb : Fin.natAdd (n + d) (Fin.last k) = Fin.last (n + d + k) := Fin.ext rfl
              rw [ha, hb]; simp [Ren.liftN, Ren.lift]
            | cast j =>
              have ha : Fin.natAdd n j.castSucc = (Fin.natAdd n j).castSucc := Fin.ext rfl
              have hb : Fin.natAdd (n + d) j.castSucc = (Fin.natAdd (n + d) j).castSucc := Fin.ext rfl
              rw [ha, hb]
              have hlt' : ((Fin.natAdd n j).castSucc : Fin (n + k + 1)).val < n + k := by simp
              change (ρ.liftN k).lift (Fin.natAdd n j).castSucc = _
              simp only [Ren.lift, hlt', ↓reduceDIte]
              exact congrArg Fin.castSucc (ih j)
        rw [hnat]
        exact Fin.ext (by simp; omega)
      change Reads _ _ _ _ _ _ _ _ (.var (Ren.liftN (Fin.castAdd d) k ⟨n + k - 1 - i, by omega⟩))
      rw [hvar]
      exact .bound (by omega)
  | free x =>
    intro n d k m₁ m₂ Ξ₁ Ξ₂ τ φ₁ φ₂ e _ hφ _ hrd
    cases hrd with
    | free hf => exact .free (hφ x _ hf)
  | sort l =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd
    cases hrd with | sort hu => exact .sort hu
  | const hd us =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd
    cases hrd with
    | const hls hhd =>
      rw [Expr.wkClosed_rename]
      exact .const hls hhd
  | natLit k =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd
    cases hrd with
    | natLit hl => rw [Expr.wkClosed_rename]; exact .natLit hl
  | strLit s =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd
    cases hrd with
    | strLit hl => rw [Expr.wkClosed_rename]; exact .strLit hl
  | app f a ihf iha =>
    intro n d k m₁ m₂ Ξ₁ Ξ₂ τ φ₁ φ₂ e hcl hφ hren hrd
    cases hrd with
    | app hf ha => exact .app (ihf hcl.1 hφ hren hf) (iha hcl.2 hφ hren ha)
  | lam A b ihA ihb =>
    intro n d k m₁ m₂ Ξ₁ Ξ₂ τ φ₁ φ₂ e hcl hφ hren hrd
    cases hrd with
    | @lam _ _ _ _ _ _ A' b' hA hb =>
      have hφ' : ∀ x v, liftFree φ₁ x = some v →
          liftFree φ₂ x = some (Ren.liftN (Fin.castAdd d) (k + 1) v) := by
        intro x v hv
        simp only [liftFree, Option.map_eq_some_iff] at hv ⊢
        obtain ⟨w, hw, rfl⟩ := hv
        refine ⟨Ren.liftN (Fin.castAdd d) k w, hφ x w hw, ?_⟩
        change (Ren.liftN (Fin.castAdd d) k w).castSucc = (Ren.liftN (Fin.castAdd d) k).lift w.castSucc
        simp [Ren.lift, w.isLt]
      have hren' : LocalTeleRen E (Ξ₁.snocVar A') (Ξ₂.snocVar (A'.rename (Ren.liftN (Fin.castAdd d) k)))
          (fun v => .var (Ren.liftN (Fin.castAdd d) (k + 1) v)) τ.lift := by
        have h1 := hren.snocVar A'
        simp only [Expr.subst_vars, Subst.lift_vars] at h1
        exact h1
      exact .lam (ihA hcl.1 hφ hren hA) (ihb hcl.2 hφ' hren' hb)
  | pi A b ihA ihb =>
    intro n d k m₁ m₂ Ξ₁ Ξ₂ τ φ₁ φ₂ e hcl hφ hren hrd
    cases hrd with
    | @pi _ _ _ _ _ _ A' b' hA hb =>
      have hφ' : ∀ x v, liftFree φ₁ x = some v →
          liftFree φ₂ x = some (Ren.liftN (Fin.castAdd d) (k + 1) v) := by
        intro x v hv
        simp only [liftFree, Option.map_eq_some_iff] at hv ⊢
        obtain ⟨w, hw, rfl⟩ := hv
        refine ⟨Ren.liftN (Fin.castAdd d) k w, hφ x w hw, ?_⟩
        change (Ren.liftN (Fin.castAdd d) k w).castSucc = (Ren.liftN (Fin.castAdd d) k).lift w.castSucc
        simp [Ren.lift, w.isLt]
      have hren' : LocalTeleRen E (Ξ₁.snocVar A') (Ξ₂.snocVar (A'.rename (Ren.liftN (Fin.castAdd d) k)))
          (fun v => .var (Ren.liftN (Fin.castAdd d) (k + 1) v)) τ.lift := by
        have h1 := hren.snocVar A'
        simp only [Expr.subst_vars, Subst.lift_vars] at h1
        exact h1
      exact .pi (ihA hcl.1 hφ hren hA) (ihb hcl.2 hφ' hren' hb)
  | letE A v b ihA ihv ihb =>
    intro n d k m₁ m₂ Ξ₁ Ξ₂ τ φ₁ φ₂ e hcl hφ hren hrd
    cases hrd with
    | @letE _ _ _ _ _ _ _ A' v' b' hA hv hb =>
      have hφ' : ∀ x v, liftFree φ₁ x = some v →
          liftFree φ₂ x = some (Ren.liftN (Fin.castAdd d) (k + 1) v) := by
        intro x v hv
        simp only [liftFree, Option.map_eq_some_iff] at hv ⊢
        obtain ⟨w, hw, rfl⟩ := hv
        refine ⟨Ren.liftN (Fin.castAdd d) k w, hφ x w hw, ?_⟩
        change (Ren.liftN (Fin.castAdd d) k w).castSucc = (Ren.liftN (Fin.castAdd d) k).lift w.castSucc
        simp [Ren.lift, w.isLt]
      have hren' : LocalTeleRen E (Ξ₁.snocLet A' v')
          (Ξ₂.snocLet (A'.rename (Ren.liftN (Fin.castAdd d) k)) (v'.rename (Ren.liftN (Fin.castAdd d) k)))
          (fun v => .var (Ren.liftN (Fin.castAdd d) (k + 1) v)) τ := by
        have h1 := hren.snocLet A' v'
        simp only [Expr.subst_vars, Subst.lift_vars] at h1
        exact h1
      exact .letE (ihA hcl.1 hφ hren hA) (ihv hcl.2.1 hφ hren hv) (ihb hcl.2.2 hφ' hren' hb)
  | proj o i s ihs =>
    intro n d k m₁ m₂ Ξ₁ Ξ₂ τ φ₁ φ₂ e hcl hφ hren hrd
    cases hrd with
    | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
      have hrenProj : (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s').rename
            (Ren.liftN (Fin.castAdd d) k) =
          canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v
            (fun p => (ps_raw p).rename (Ren.liftN (Fin.castAdd d) k)) fieldIdx
            (s'.rename (Ren.liftN (Fin.castAdd d) k)) := by
        rw [← Expr.subst_vars, canonicalProjTerm_subst]
        simp only [Expr.subst_vars]
      rw [hrenProj]
      have hsty2 := DefeqR.substRen hren.ren hsty
      have hcomm : ∀ x : Expr ζ ps.length (n + k),
          (x.subst Ξ₁.letSubst).subst τ = (x.rename (Ren.liftN (Fin.castAdd d) k)).subst Ξ₂.letSubst := by
        intro x
        rw [Expr.subst_subst, ← Expr.subst_vars, Expr.subst_subst]
        exact congrArg (Expr.subst · x) (funext hren.comm)
      rw [hcomm s'] at hsty2
      have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim).subst τ =
          .ind η sSort ls (fun p => ((ps_raw p).rename (Ren.liftN (Fin.castAdd d) k)).subst Ξ₂.letSubst) hi.elim := by
        simp only [Expr.subst_ind]
        congr 1
        · funext p; exact hcomm (ps_raw p)
        · funext j; exact hi.elim j
      rw [hpsEq] at hsty2
      exact .proj hco hdec huniq hlt hfi (ihs hcl hφ hren hs) hsty2 (fun _ => trivial) hgp

private theorem reads_substOne_gen {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name}
    {n m₀ : Nat} {Ξ₀ : LocalContext ζ ps.length n m₀} {φ₀ : Nat → Option (Var n)}
    {v' : Expr ζ ps.length n} {v : OpenTerm}
    (hv_cl : v.ClosedAt 0) (hrv : Reads E .all ρ ps hnd Ξ₀ φ₀ (OpenTerm.close priv v) v') :
    ∀ {b : OpenTerm} {d m₁ m₂ : Nat}
      {Ξ₁ : LocalContext ζ ps.length (n + 1 + d) m₁}
      {Ξ₂ : LocalContext ζ ps.length (n + d) m₂}
      {τ : Subst ζ ps.length m₁ m₂}
      {τ₀ : Subst ζ ps.length m₀ m₂}
      {φ₁ : Nat → Option (Var (n + 1 + d))}
      {φ₂ : Nat → Option (Var (n + d))}
      {b' : Expr ζ ps.length (n + 1 + d)},
      (∀ x w, φ₀ x = some w → φ₂ x = some (w.castAdd d)) →
      (∀ x w, φ₁ x = some w → ∃ w₂ : Var (n + d), φ₂ x = some w₂ ∧ ((Subst.id.extend v').liftN d) w = .var w₂) →
      LocalTeleRen E Ξ₁ Ξ₂ ((Subst.id.extend v').liftN d) τ →
      LocalTeleRen E Ξ₀ Ξ₂ (fun w => .var (w.castAdd d)) τ₀ →
      Reads E .all ρ ps hnd Ξ₁ φ₁ (OpenTerm.close priv b) b' →
      Reads E .all ρ ps hnd Ξ₂ φ₂ (OpenTerm.close priv (b.substOne v d)) (b'.subst ((Subst.id.extend v').liftN d)) := by
  intro b
  induction b with
  | bound i =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ τ₀ φ₁ φ₂ b' hφ₀ hφ₁ hren hren₀ hrd
    cases hrd with
    | bound hlt =>
      simp only [OpenTermH.substOne, OpenTermH.mapVars]
      split
      · rename_i hid
        have h1 : (⟨n + 1 + d - 1 - i, by omega⟩ : Var (n + 1 + d)) =
            Fin.natAdd (n + 1) ⟨d - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
        change Reads _ _ _ _ _ _ _ _ (((Subst.id.extend v').liftN d) ⟨n + 1 + d - 1 - i, by omega⟩)
        rw [h1, Subst.liftN_var]
        have h2 : Fin.natAdd n (⟨d - 1 - i, by omega⟩ : Fin d) = ⟨n + d - 1 - i, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [h2]
        exact .bound (by omega)
      · split
        · rename_i hge heq
          subst heq
          rw [openTermH_shift_eq_self hv_cl]
          have h1 : (⟨n + 1 + i - 1 - i, by omega⟩ : Var (n + 1 + i)) =
              Fin.castAdd i (Fin.last n) := Fin.ext (by simp)
          change Reads _ _ _ _ _ _ _ _ (((Subst.id.extend v').liftN i) ⟨n + 1 + i - 1 - i, by omega⟩)
          rw [h1, Subst.liftN_castAdd, Subst.extend_last, Expr.wkN_eq_rename]
          have hrenEq : Ren.wkN (n := n) i = Ren.liftN (Fin.castAdd i) 0 := by
            funext w; exact Fin.ext (by simp [Ren.wkN, Ren.liftN])
          rw [hrenEq]
          exact reads_wk_closed (k := 0) (d := i) hv_cl
            (fun x w hw => by simpa [Ren.liftN] using hφ₀ x w hw)
            (by simpa [Ren.liftN] using hren₀) hrv
        · rename_i hge hne
          have h1 : (⟨n + 1 + d - 1 - i, by omega⟩ : Var (n + 1 + d)) =
              Fin.castAdd d (Fin.castSucc (⟨n + d - i, by omega⟩ : Fin n)) := Fin.ext (by simp)
          change Reads _ _ _ _ _ _ _ _ (((Subst.id.extend v').liftN d) ⟨n + 1 + d - 1 - i, by omega⟩)
          rw [h1, Subst.liftN_castAdd, Subst.extend_castSucc]
          simp only [Subst.id, Expr.wkN_eq_rename, Expr.rename.var, Ren.wkN]
          have h2 : Fin.castAdd d (⟨n + d - i, by omega⟩ : Fin n) = ⟨n + d - 1 - (i - 1), by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [h2]
          exact .bound (by omega)
  | free x =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ τ₀ φ₁ φ₂ b' _ hφ₁ _ _ hrd
    cases hrd with
    | free hf =>
      obtain ⟨w₂, hw₂, hsub⟩ := hφ₁ x _ hf
      change Reads _ _ _ _ _ _ _ _ (((Subst.id.extend v').liftN d) _)
      rw [hsub]
      exact .free hw₂
  | sort l =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd
    cases hrd with | sort hu => exact .sort hu
  | const hd us =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd
    cases hrd with
    | const hls hhd => rw [Expr.wkClosed_subst]; exact .const hls hhd
  | natLit k =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd
    cases hrd with
    | natLit hl => rw [Expr.wkClosed_subst]; exact .natLit hl
  | strLit s =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrd
    cases hrd with
    | strLit hl => rw [Expr.wkClosed_subst]; exact .strLit hl
  | app f a ihf iha =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ τ₀ φ₁ φ₂ b' hφ₀ hφ₁ hren hren₀ hrd
    cases hrd with
    | app hf ha =>
      exact .app (ihf hφ₀ hφ₁ hren hren₀ hf) (iha hφ₀ hφ₁ hren hren₀ ha)
  | lam A body ihA ihb =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ τ₀ φ₁ φ₂ b' hφ₀ hφ₁ hren hren₀ hrd
    cases hrd with
    | @lam _ _ _ _ _ _ A' body' hA hb =>
      have hφ₀' : ∀ x w, φ₀ x = some w → liftFree φ₂ x = some (w.castAdd (d + 1)) := by
        intro x w hw
        simp only [liftFree, hφ₀ x w hw, Option.map_some]
        rfl
      have hφ₁' : ∀ x w, liftFree φ₁ x = some w →
          ∃ w₂ : Var (n + (d + 1)), liftFree φ₂ x = some w₂ ∧
            ((Subst.id.extend v').liftN (d + 1)) w = .var w₂ := by
        intro x w hw
        simp only [liftFree, Option.map_eq_some_iff] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        obtain ⟨w₂, hw₂, hsub⟩ := hφ₁ x w' hw'
        refine ⟨w₂.castSucc, by simp [liftFree, hw₂], ?_⟩
        change ((Subst.id.extend v').liftN d).lift w'.castSucc = _
        rw [Subst.lift_castSucc, hsub]
        simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, w₂.isLt]
      have hwkEq : (fun w : Var n => (Expr.var (w.castAdd d) : Expr ζ ps.length (n + d)).wk) =
          (fun w : Var n => Expr.var (w.castAdd (d + 1))) := by
        funext w; simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, Fin.castAdd, Fin.castSucc, show w.val < n + d by omega]
      have hren₀' : LocalTeleRen E Ξ₀ (Ξ₂.snocVar (A'.subst ((Subst.id.extend v').liftN d)))
          (fun w => .var (w.castAdd (d + 1))) (fun w => (τ₀ w).wk) := by
        have h := hren₀.wkRight (A'.subst ((Subst.id.extend v').liftN d))
        rwa [hwkEq] at h
      exact .lam (ihA hφ₀ hφ₁ hren hren₀ hA)
        (by simpa only [OpenTermH.substOne, Subst.liftN] using ihb (d := d + 1) hφ₀' hφ₁' (hren.snocVar A') hren₀' hb)
  | pi A body ihA ihb =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ τ₀ φ₁ φ₂ b' hφ₀ hφ₁ hren hren₀ hrd
    cases hrd with
    | @pi _ _ _ _ _ _ A' body' hA hb =>
      have hφ₀' : ∀ x w, φ₀ x = some w → liftFree φ₂ x = some (w.castAdd (d + 1)) := by
        intro x w hw
        simp only [liftFree, hφ₀ x w hw, Option.map_some]
        rfl
      have hφ₁' : ∀ x w, liftFree φ₁ x = some w →
          ∃ w₂ : Var (n + (d + 1)), liftFree φ₂ x = some w₂ ∧
            ((Subst.id.extend v').liftN (d + 1)) w = .var w₂ := by
        intro x w hw
        simp only [liftFree, Option.map_eq_some_iff] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        obtain ⟨w₂, hw₂, hsub⟩ := hφ₁ x w' hw'
        refine ⟨w₂.castSucc, by simp [liftFree, hw₂], ?_⟩
        change ((Subst.id.extend v').liftN d).lift w'.castSucc = _
        rw [Subst.lift_castSucc, hsub]
        simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, w₂.isLt]
      have hwkEq : (fun w : Var n => (Expr.var (w.castAdd d) : Expr ζ ps.length (n + d)).wk) =
          (fun w : Var n => Expr.var (w.castAdd (d + 1))) := by
        funext w; simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, Fin.castAdd, Fin.castSucc, show w.val < n + d by omega]
      have hren₀' : LocalTeleRen E Ξ₀ (Ξ₂.snocVar (A'.subst ((Subst.id.extend v').liftN d)))
          (fun w => .var (w.castAdd (d + 1))) (fun w => (τ₀ w).wk) := by
        have h := hren₀.wkRight (A'.subst ((Subst.id.extend v').liftN d))
        rwa [hwkEq] at h
      exact .pi (ihA hφ₀ hφ₁ hren hren₀ hA)
        (by simpa only [OpenTermH.substOne, Subst.liftN] using ihb (d := d + 1) hφ₀' hφ₁' (hren.snocVar A') hren₀' hb)
  | letE A val body ihA ihv ihb =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ τ₀ φ₁ φ₂ b' hφ₀ hφ₁ hren hren₀ hrd
    cases hrd with
    | @letE _ _ _ _ _ _ _ A' val' body' hA hv hb =>
      have hφ₀' : ∀ x w, φ₀ x = some w → liftFree φ₂ x = some (w.castAdd (d + 1)) := by
        intro x w hw
        simp only [liftFree, hφ₀ x w hw, Option.map_some]
        rfl
      have hφ₁' : ∀ x w, liftFree φ₁ x = some w →
          ∃ w₂ : Var (n + (d + 1)), liftFree φ₂ x = some w₂ ∧
            ((Subst.id.extend v').liftN (d + 1)) w = .var w₂ := by
        intro x w hw
        simp only [liftFree, Option.map_eq_some_iff] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        obtain ⟨w₂, hw₂, hsub⟩ := hφ₁ x w' hw'
        refine ⟨w₂.castSucc, by simp [liftFree, hw₂], ?_⟩
        change ((Subst.id.extend v').liftN d).lift w'.castSucc = _
        rw [Subst.lift_castSucc, hsub]
        simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, w₂.isLt]
      have hwkEq : (fun w : Var n => (Expr.var (w.castAdd d) : Expr ζ ps.length (n + d)).wk) =
          (fun w : Var n => Expr.var (w.castAdd (d + 1))) := by
        funext w; simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, Fin.castAdd, Fin.castSucc, show w.val < n + d by omega]
      have hren₀' : LocalTeleRen E Ξ₀
          (Ξ₂.snocLet (A'.subst ((Subst.id.extend v').liftN d)) (val'.subst ((Subst.id.extend v').liftN d)))
          (fun w => .var (w.castAdd (d + 1))) τ₀ := by
        have h := hren₀.snocLetRight (A'.subst ((Subst.id.extend v').liftN d)) (val'.subst ((Subst.id.extend v').liftN d))
        rwa [hwkEq] at h
      exact .letE (ihA hφ₀ hφ₁ hren hren₀ hA) (ihv hφ₀ hφ₁ hren hren₀ hv)
        (by simpa only [OpenTermH.substOne, Subst.liftN] using ihb (d := d + 1) hφ₀' hφ₁' (hren.snocLet A' val') hren₀' hb)
  | proj o i s ihs =>
    intro d m₁ m₂ Ξ₁ Ξ₂ τ τ₀ φ₁ φ₂ b' hφ₀ hφ₁ hren hren₀ hrd
    cases hrd with
    | @proj ι η _ _ _ _ _ _ _ s' sSort c hi ls v_p ps_raw fieldIdx dec hco hdec huniq hlt hfi hs hsty _ hgp =>
      rw [canonicalProjTerm_subst]
      have hsty2 := DefeqR.substRen hren.ren hsty
      have hcomm : ∀ x : Expr ζ ps.length (n + 1 + d),
          (x.subst Ξ₁.letSubst).subst τ = (x.subst ((Subst.id.extend v').liftN d)).subst Ξ₂.letSubst := by
        intro x
        rw [Expr.subst_subst, Expr.subst_subst]
        exact congrArg (Expr.subst · x) (funext hren.comm)
      rw [hcomm s'] at hsty2
      have hpsEq : (Expr.ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim).subst τ =
          .ind η sSort ls (fun p => ((ps_raw p).subst ((Subst.id.extend v').liftN d)).subst Ξ₂.letSubst) hi.elim := by
        simp only [Expr.subst_ind]
        congr 1
        · funext p; exact hcomm (ps_raw p)
        · funext j; exact hi.elim j
      rw [hpsEq] at hsty2
      exact .proj hco hdec huniq hlt hfi (ihs hφ₀ hφ₁ hren hren₀ hs) hsty2 (fun _ => trivial) hgp

/-- `Reads` commutes with `OpenTermH.substOne` (both `snocVar` and `snocLet`, including
`Reads.proj` via `DefeqR.substRen` using `hv_ty`). -/
theorem reads_substOne {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {A' v' : Expr ζ ps.length n} {b' : Expr ζ ps.length (n + 1)}
    {b v : OpenTerm} (hv_cl : v.ClosedAt 0)
    (hv_ty : E[Ξ.toCtx] ⊢ v'.subst Ξ.letSubst : A'.subst Ξ.letSubst)
    (hrv : Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv v) v')
    (hrb : Reads E .all ρ ps hnd (Ξ.snocVar A') (liftFree φ) (OpenTerm.close priv b) b' ∨
           Reads E .all ρ ps hnd (Ξ.snocLet A' v') (liftFree φ) (OpenTerm.close priv b) b') :
    Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv (b.substOne v 0)) (b'.subst (Subst.id.extend v')) := by
  have hφ₀ : ∀ x w, φ x = some w → φ x = some (w.castAdd 0) := fun _ _ h => h
  have hφ₁ : ∀ x w, liftFree φ x = some w →
      ∃ w₂ : Var n, φ x = some w₂ ∧ (Subst.id.extend v') w = .var w₂ := by
    intro x w hw
    simp only [liftFree, Option.map_eq_some_iff] at hw
    obtain ⟨w₂, hw₂, rfl⟩ := hw
    exact ⟨w₂, hw₂, Subst.extend_castSucc _ _ _⟩
  have hren₀ : LocalTeleRen E Ξ Ξ (fun w => .var (w.castAdd 0)) Subst.id :=
    { ren := localRen_id
      comm := fun w => by simp }
  rcases hrb with hvar | hlet
  · have hren : LocalTeleRen E (Ξ.snocVar A') Ξ (Subst.id.extend v')
        (Subst.id.extend (v'.subst Ξ.letSubst)) :=
      { ren := SubstRen.inst hv_ty
        comm := fun w => by
          cases w using Fin.lastCases with
          | last => simp [LocalContext.letSubst, Subst.lift_last, Subst.extend_last]
          | cast u =>
            simp only [LocalContext.letSubst, Subst.lift_castSucc, Subst.extend_castSucc, Subst.id]
            change (Ξ.letSubst u).wk.inst (v'.subst Ξ.letSubst) = _
            simp [Expr.inst_wk] }
    exact reads_substOne_gen hv_cl hrv (d := 0) hφ₀ hφ₁ hren hren₀ hvar
  · have hren : LocalTeleRen E (Ξ.snocLet A' v') Ξ (Subst.id.extend v') Subst.id :=
      { ren := localRen_id
        comm := fun w => by
          cases w using Fin.lastCases with
          | last => simp [LocalContext.letSubst, Subst.extend_last]
          | cast u =>
            simp only [LocalContext.letSubst, Subst.extend_castSucc]
            exact Expr.subst_id _ }
    exact reads_substOne_gen hv_cl hrv (d := 0) hφ₀ hφ₁ hren hren₀ hlet

/-! #### 2.2 `reads_substLevels` -/

private theorem ulevel_denotes_subst {ps_r ps : List Name} (hnd_r : ps_r.Nodup)
    {us : List ULevel} {ls : List (Level ps.length)}
    (hus : List.Forall₂ (ULevel.Denotes ps) us ls) (hlen : us.length = ps_r.length)
    {l : ULevel} {u : Level ps_r.length} (hd : ULevel.Denotes ps_r l u) :
    let lsFun : Param ps_r.length → Level ps.length := fun i => ls[i.val]'(by have := hus.length_eq; omega)
    ULevel.Denotes ps (l.subst ps_r us) (u{lsFun}) := by
  intro lsFun
  induction hd with
  | zero => exact .zero
  | succ _ ih => simp only [ULevel.subst, Level.inst_succ]; exact .succ ih
  | @max _ _ u v _ _ ih1 ih2 =>
    have hmax : (u.max v){lsFun} = u{lsFun}.max v{lsFun} := by rcases u; rcases v; rfl
    simp only [ULevel.subst, hmax]; exact .max ih1 ih2
  | imax _ _ ih1 ih2 => simp only [ULevel.subst, Level.inst_imax]; exact .imax ih1 ih2
  | param i =>
    have hidx : ps_r.idxOf? ps_r[i] = some i.val :=
      List.idxOf?_eq_some_iff.mpr ⟨i.isLt, rfl, fun j hj heq => by
        have h := (List.Nodup.getElem_inj_iff hnd_r).mp heq
        omega⟩
    have hltUs : i.val < us.length := by omega
    have hltLs : i.val < ls.length := by have := hus.length_eq; omega
    simp only [ULevel.subst, Level.inst_param, hidx, List.getElem?_eq_getElem hltUs, Option.getD_some]
    exact (List.forall₂_iff_get.mp hus).2 i.val hltUs hltLs

private theorem reads_substLevels_gen {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps_r ps : List Name} (hnd_r : ps_r.Nodup) (hnd : ps.Nodup)
    {us : List ULevel} {ls : List (Level ps.length)}
    (hus : List.Forall₂ (ULevel.Denotes ps) us ls) (hlen : us.length = ps_r.length) :
    let lsFun : Param ps_r.length → Level ps.length := fun i => ls[i.val]'(by have := hus.length_eq; omega)
    ∀ {n m : Nat} {Ξ : LocalContext ζ ps_r.length n m} {φ : Nat → Option (Var n)}
      {v : Term} {v₀ : Expr ζ ps_r.length n},
      Reads E .all ρ ps_r hnd_r Ξ φ v v₀ →
      Reads E .all ρ ps hnd (localTeleInstL lsFun Ξ) φ
        (OpenTerm.close (fun _ => .anonymous) (v.toOpen.substLevels ps_r us)) (v₀{lsFun}) := by
  intro lsFun n m Ξ φ v v₀ hr
  induction hr with
  | bound hlt => exact .bound hlt
  | free hf => exact .free hf
  | sort hu => exact .sort (ulevel_denotes_subst hnd_r hus hlen hu)
  | @const _ _ _ _ c us_c ls_c t hls hhd =>
    have hls' : List.Forall₂ (ULevel.Denotes ps) (us_c.map (ULevel.subst ps_r us)) (ls_c.map (·{lsFun})) := by
      clear hhd
      induction hls with
      | nil => exact .nil
      | cons hu _ ih => exact .cons (ulevel_denotes_subst hnd_r hus hlen hu) ih
    rw [Expr.instL_wkClosed]
    exact .const hls' (roles_head_instL ρ lsFun hhd)
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .letE ih1 ih2 ih3
  | natLit hl => rw [Expr.instL_wkClosed]; exact .natLit (roles_litN_instL ρ lsFun _ hl)
  | strLit hl => rw [Expr.instL_wkClosed]; exact .strLit (roles_litS_instL ρ lsFun hl)
  | @proj ι η _ _ Ξ φ owner idx s s' sSort c hi ls_p vp ps_raw fieldIdx dec
      hco hdec huniq hlt hfi _ hsty _ hgp ihs =>
    rw [canonicalProjTerm_instL]
    have hsty' := hsty.instLevel lsFun
    rw [← localTeleInstL_toCtx lsFun Ξ] at hsty'
    have hsubEq : (s'.subst Ξ.letSubst){lsFun} = (s'{lsFun}).subst (localTeleInstL lsFun Ξ).letSubst := by
      rw [Expr.instL_subst, localTeleInstL_letSubst]; rfl
    have hpsEq : (Expr.ind η sSort ls_p (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim){lsFun} =
        .ind η sSort (fun q => (ls_p q){lsFun})
          (fun p => ((ps_raw p){lsFun}).subst (localTeleInstL lsFun Ξ).letSubst) hi.elim := by
      change Expr.ind η sSort (fun q => (ls_p q){lsFun}) (fun p => ((ps_raw p).subst Ξ.letSubst){lsFun}) _ = _
      congr 1
      · funext p; rw [Expr.instL_subst, localTeleInstL_letSubst]; rfl
      · funext j; exact hi.elim j
    rw [hsubEq, hpsEq] at hsty'
    exact .proj hco hdec huniq hlt hfi ihs hsty' (fun _ => trivial) (hgp.instL lsFun)

/-- `Reads` commutes with `OpenTermH.substLevels` on closed terms (parallel to `reads_copyLevels`,
`Model/Inductive/ReadsTheory.lean:1301`). -/
theorem reads_substLevels {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps_r ps : List Name} (hnd_r : ps_r.Nodup) (hnd : ps.Nodup)
    {us : List ULevel} {ls : List (Level ps.length)}
    (hus : List.Forall₂ (ULevel.Denotes ps) us ls) (hlen : us.length = ps_r.length)
    {v : Term} {v₀ : Expr ζ ps_r.length 0}
    (hrv : Reads E .all ρ ps_r hnd_r .nil (fun _ => none) v v₀) :
    let lsFun : Param ps_r.length → Level ps.length := fun i => ls[i.val]'(by have := hus.length_eq; omega)
    Reads E .all ρ ps hnd .nil (fun _ => none)
      (OpenTerm.close (fun _ => .anonymous) (v.toOpen.substLevels ps_r us)) (v₀{lsFun}) :=
  reads_substLevels_gen hnd_r hnd hus hlen hrv

/-! #### 2.3 `reads_exposeStepCanon` and `reads_unannotates` -/

private theorem close_toOpen_substLevels (priv₁ priv₂ : Nat → Name) (ps : List Name) (us : List ULevel) :
    ∀ t : Term, OpenTerm.close priv₁ (t.toOpen.substLevels ps us) = OpenTerm.close priv₂ (t.toOpen.substLevels ps us)
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a => congrArg₂ Term.app (close_toOpen_substLevels priv₁ priv₂ ps us f)
      (close_toOpen_substLevels priv₁ priv₂ ps us a)
  | .lam t b => congrArg₂ Term.lam (close_toOpen_substLevels priv₁ priv₂ ps us t)
      (close_toOpen_substLevels priv₁ priv₂ ps us b)
  | .pi t b => congrArg₂ Term.pi (close_toOpen_substLevels priv₁ priv₂ ps us t)
      (close_toOpen_substLevels priv₁ priv₂ ps us b)
  | .letE t v b => by
      simp only [Term.toOpen, OpenTermH.substLevels, OpenTerm.close,
        close_toOpen_substLevels priv₁ priv₂ ps us t,
        close_toOpen_substLevels priv₁ priv₂ ps us v,
        close_toOpen_substLevels priv₁ priv₂ ps us b]
  | .proj _ _ s => congrArg (Term.proj _ _) (close_toOpen_substLevels priv₁ priv₂ ps us s)

private theorem reads_closedAt_exp {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {x : OpenTerm} {e : Expr ζ ps.length n}
    (hr : Reads E R ρ ps hnd Ξ φ (OpenTerm.close priv x) e) : x.ClosedAt n := by
  induction x generalizing n m Ξ φ e with
  | bound i => cases hr with | bound h => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app f a ihf iha => cases hr with | app hf ha => exact ⟨ihf hf, iha ha⟩
  | lam A b ihA ihb => cases hr with | lam hA hb => exact ⟨ihA hA, ihb hb⟩
  | pi A b ihA ihb => cases hr with | pi hA hb => exact ⟨ihA hA, ihb hb⟩
  | letE A v b ihA ihv ihb => cases hr with | letE hA hv hb => exact ⟨ihA hA, ihv hv, ihb hb⟩
  | proj o i s ihs => cases hr with | proj _ _ _ _ _ hs => exact ihs hs

private theorem reads_apps_inv {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)} :
    ∀ {xs : List OpenTerm} {f : OpenTerm} {e : Expr ζ ps.length n},
      Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv (f.apps xs)) e →
      ∃ (f' : Expr ζ ps.length n) (xs' : List (Expr ζ ps.length n)),
        e = xs'.foldl Expr.app f' ∧
        Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv f) f' ∧
        List.Forall₂ (fun x x' => Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv x) x') xs xs'
  | [], f, e, hr => ⟨e, [], rfl, hr, .nil⟩
  | x :: xs, f, e, hr => by
    obtain ⟨fx', xs', rfl, hfx, hxs⟩ := reads_apps_inv (xs := xs) (f := .app f x) hr
    cases hfx with
    | app hf hx => exact ⟨_, _ :: xs', rfl, hf, .cons hx hxs⟩

private theorem reads_apps_build {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {f : OpenTerm} {f' : Expr ζ ps.length n} {xs : List OpenTerm} {xs' : List (Expr ζ ps.length n)}
    (hf : Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv f) f')
    (hxs : List.Forall₂ (fun x x' => Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv x) x') xs xs') :
    Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv (f.apps xs)) (xs'.foldl Expr.app f') := by
  induction hxs generalizing f f' with
  | nil => exact hf
  | cons hx _ ih => exact ih (.app hf hx)

private theorem foldl_app_subst {ζ : Sigs} {ℓ n m : Nat} (σ : Subst ζ ℓ n m)
    (xs : List (Expr ζ ℓ n)) (f : Expr ζ ℓ n) :
    (xs.foldl Expr.app f).subst σ = (xs.map (Expr.subst σ)).foldl Expr.app (f.subst σ) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

private theorem foldl_app_head_typing {ζ : Sigs} {E : Env ζ} {ℓ m : Nat}
    {Γ : Ctx ζ ℓ 0 m} (hΓ : E[Γ] ⊢ ok) :
    ∀ (xs : List (Expr ζ ℓ m)) {f T : Expr ζ ℓ m},
      (E[Γ] ⊢ xs.foldl Expr.app f : T) → ∃ Tf, E[Γ] ⊢ f : Tf
  | [], _, T, h => ⟨T, h⟩
  | x :: xs, f, T, h => by
    obtain ⟨Tfx, hfx⟩ := foldl_app_head_typing hΓ xs h
    obtain ⟨A, B, hf, _, _⟩ := Defeq.app_inv hfx
    exact ⟨.forallE A B, hf⟩

private theorem foldl_app_head_congr {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {ℓ m : Nat}
    {Γ : Ctx ζ ℓ 0 m} (hΓ : E[Γ] ⊢ ok) :
    ∀ (xs : List (Expr ζ ℓ m)) {f₁ f₂ Tf T : Expr ζ ℓ m},
      (E[Γ] ⊢ f₁ ≡ f₂ : Tf) →
      (E[Γ] ⊢ xs.foldl Expr.app f₁ : T) →
      (E[Γ] ⊢ xs.foldl Expr.app f₁ ≡ xs.foldl Expr.app f₂ : T)
  | [], _, _, _, _, hf, hty => Defeq.retype hE hΓ hf hty
  | x :: xs, f₁, f₂, Tf, T, hf, hty => by
    obtain ⟨Tfx, hfx⟩ := foldl_app_head_typing hΓ xs hty
    obtain ⟨A, B, hf₁, hx, hconv⟩ := Defeq.app_inv hfx
    have hf' := Defeq.retype hE hΓ hf hf₁
    have hstep := app_typed_congr hf' hx
    exact foldl_app_head_congr hE hΓ xs (hconv.symm.conv hstep) hty

private theorem defeq_wkClosed_local {ζ : Sigs} {E : Env ζ} {ℓ m : Nat}
    (Γ : Ctx ζ ℓ 0 m) {e₁ e₂ T : Expr ζ ℓ 0} (h : E[.nil] ⊢ e₁ ≡ e₂ : T) :
    E[Γ] ⊢ e₁.wkClosed ≡ e₂.wkClosed : T.wkClosed := by
  have hren : SubstRen E .all .nil Γ (fun v => v.elim0) := fun v => v.elim0
  have h1 := DefeqR.substRen hren h
  have hwk : ∀ (x : Expr ζ ℓ 0), x.subst (fun v => v.elim0) = (x.wkClosed : Expr ζ ℓ m) := fun x => by
    rw [Expr.wkClosed_eq_rename (n := m) x, ← Expr.subst_vars]; congr 1; funext v; exact v.elim0
  rwa [hwk, hwk, hwk] at h1

/-- One-step `ExposeStepCanon` soundness on `Reads` + `Defeq`. -/
theorem reads_exposeStepCanon {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {rows₀ : List Row} (hdefs : DefRowsRead E ρ rows₀)
    {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {x₀ y₀ : OpenTerm} {e : Expr ζ ps.length n} {T : Expr ζ ps.length m}
    (hΓ : E[Ξ.toCtx] ⊢ ok) (hcl : x₀.ClosedAt 0)
    (hstep : ExposeStepCanon rows₀ x₀ y₀)
    (hrx : Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv x₀) e)
    (hty : E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T) :
    y₀.ClosedAt 0 ∧
    ∃ e' : Expr ζ ps.length n,
      Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv y₀) e' ∧
      (E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst ≡ e'.subst Ξ.letSubst : T) := by
  have ⟨hclHd, hclArgs⟩ := openTermH_closedAt_spine hcl
  rcases hstep with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
      ⟨nm, us, rest, r, v, h, hsp, hr, hnm, hk, hu, hp, hlen, rfl⟩
  · -- β-step
    rw [hsp] at hclHd hclArgs
    have hv_cl : v.ClosedAt 0 := hclArgs v (List.mem_cons_self ..)
    have hrest_cl : ∀ x ∈ rest, x.ClosedAt 0 := fun x hx => hclArgs x (List.mem_cons_of_mem _ hx)
    have hy_cl : ((b.substOne v 0).apps rest).ClosedAt 0 :=
      openTermH_closedAt_apps (openTermH_closedAt_substOne hv_cl hclHd.2) hrest_cl
    have hxEq : x₀ = ((OpenTermH.lam A b).app v).apps rest := by
      have := openTermH_spine_apps_eq x₀; rw [hsp] at this; exact this.symm
    rw [hxEq] at hrx
    obtain ⟨fv', rest', rfl, hfv, hrest⟩ := reads_apps_inv hrx
    cases hfv with
    | @app _ _ _ _ _ _ _ v' hlam hv =>
      cases hlam with
      | @lam _ _ _ _ _ _ A' b' hA hb =>
        rw [foldl_app_subst] at hty
        obtain ⟨Tfx, hfx⟩ := foldl_app_head_typing hΓ _ hty
        obtain ⟨D, B, hlamTy, hvTy, _⟩ := Defeq.app_inv hfx
        obtain ⟨B₁, hbTy, hpiConv⟩ := Defeq.lam_inv hlamTy hΓ
        obtain ⟨_, hpiTy⟩ := hpiConv.right
        obtain ⟨⟨u₁, hA_ty⟩, ⟨u₂, hB₁_ty⟩⟩ := Defeq.forallE_inv hpiTy
        have ⟨hctx', _⟩ := pi_typeEq_inj hE (ctxEquiv_refl hΓ) hΓ (Δ₁ := Ctx.nil.snoc D)
          (Δ₂ := Ctx.nil.snoc (A'.subst Ξ.letSubst)) hpiConv
        cases hctx' with
        | snoc _ hDA =>
        have hvA : E[Ξ.toCtx] ⊢ v'.subst Ξ.letSubst : A'.subst Ξ.letSubst := hDA.conv hvTy
        have hbeta : E[Ξ.toCtx] ⊢
            ((Expr.lam A' b').app v').subst Ξ.letSubst ≡ (b'.subst (Subst.id.extend v')).subst Ξ.letSubst :
            B₁.inst (v'.subst Ξ.letSubst) := by
          have hbSub : (b'.subst (Subst.id.extend v')).subst Ξ.letSubst =
              (b'.subst Ξ.letSubst.lift).inst (v'.subst Ξ.letSubst) := by
            rw [Expr.subst_subst, Expr.inst_subst_lift]
            congr 1; funext w
            cases w using Fin.lastCases <;> simp [Subst.comp, Subst.extend_last, Subst.extend_castSucc, Subst.id]
          rw [hbSub]
          have hB₁_inst : E[Ξ.toCtx] ⊢ B₁.inst (v'.subst Ξ.letSubst) : .sort u₂ :=
            DefeqR.substRen (SubstRen.inst hvA) hB₁_ty
          have hb_inst : E[Ξ.toCtx] ⊢ (b'.subst Ξ.letSubst.lift).inst (v'.subst Ξ.letSubst) :
              B₁.inst (v'.subst Ξ.letSubst) :=
            DefeqR.substRen (SubstRen.inst hvA) hbTy
          exact Defeq.beta hA_ty hB₁_ty hbTy hvA hB₁_inst hb_inst
        have hrb' := reads_substOne hnd hv_cl hvA hv (.inl hb)
        have hcongr := foldl_app_head_congr hE hΓ (rest'.map (Expr.subst Ξ.letSubst)) hbeta hty
        refine ⟨hy_cl, rest'.foldl Expr.app (b'.subst (Subst.id.extend v')),
          reads_apps_build hrb' hrest, ?_⟩
        rw [foldl_app_subst, foldl_app_subst]
        exact hcongr
  · -- ζ-step
    rw [hsp] at hclHd hclArgs
    have hy_cl : ((b.substOne v 0).apps rest).ClosedAt 0 :=
      openTermH_closedAt_apps (openTermH_closedAt_substOne hclHd.2.1 hclHd.2.2) hclArgs
    have hxEq : x₀ = (OpenTermH.letE A v b).apps rest := by
      have := openTermH_spine_apps_eq x₀; rw [hsp] at this; exact this.symm
    rw [hxEq] at hrx
    obtain ⟨l', rest', rfl, hl, hrest⟩ := reads_apps_inv hrx
    cases hl with
    | letE hA hv hb =>
      rename_i A' v' b'
      rw [foldl_app_subst] at hty
      obtain ⟨Tl, hlTy⟩ := foldl_app_head_typing hΓ _ hty
      obtain ⟨rT, ⟨u₁, hA_ty⟩, hv_ty, hinst_ty, hconv⟩ := Defeq.letE_inv hlTy hΓ
      have hzeta : E[Ξ.toCtx] ⊢
          (Expr.letE A' v' b').subst Ξ.letSubst ≡ (b'.subst (Subst.id.extend v')).subst Ξ.letSubst : rT := by
        have hbSub : (b'.subst (Subst.id.extend v')).subst Ξ.letSubst =
            (b'.subst Ξ.letSubst.lift).inst (v'.subst Ξ.letSubst) := by
          rw [Expr.subst_subst, Expr.inst_subst_lift]
          congr 1; funext w
          cases w using Fin.lastCases <;> simp [Subst.comp, Subst.extend_last, Subst.extend_castSucc, Subst.id]
        rw [hbSub]
        have ⟨u₂, hrT⟩ := hinst_ty.regular
        exact Defeq.zeta hA_ty hv_ty hrT hinst_ty
      have hrb' := reads_substOne hnd hclHd.2.1 hv_ty hv (.inr hb)
      have hcongr := foldl_app_head_congr hE hΓ (rest'.map (Expr.subst Ξ.letSubst)) hzeta hty
      refine ⟨hy_cl, rest'.foldl Expr.app (b'.subst (Subst.id.extend v')),
        reads_apps_build hrb' hrest, ?_⟩
      rw [foldl_app_subst, foldl_app_subst]
      exact hcongr
  · -- δ-step
    rw [hsp] at hclHd hclArgs
    have hxEq : x₀ = (OpenTermH.const (.name nm) us).apps rest := by
      have := openTermH_spine_apps_eq x₀; rw [hsp] at this; exact this.symm
    rw [hxEq] at hrx
    obtain ⟨c', rest', rfl, hc, hrest⟩ := reads_apps_inv hrx
    cases hc with
    | @const _ _ _ _ _ _ ls t_hd hls hhd =>
      obtain ⟨rc, hnd_r, ty₀, v₀, hrc, hrv₀, hv₀_ty, _, hdelta⟩ := hdefs r hr v h hk hu hp
      have hv_cl : v.toOpen.ClosedAt 0 := by
        have h := reads_closedAt_exp (x := v.toOpen) (priv := fun _ => .anonymous)
          (by rwa [OpenTerm.close_toOpen])
        exact h
      have hy_cl : ((v.toOpen.substLevels r.params us).apps rest).ClosedAt 0 :=
        openTermH_closedAt_apps (openTermH_closedAt_substLevels hv_cl) hclArgs
      have hlsLen : ls.length = r.params.length := hls.length_eq.symm.trans hlen
      have hden : ρ.denote rc ls = some t_hd := by
        simp only [Roles.head, SessionHead.close, Bind.bind, ← hnm, hrc, Option.bind_some] at hhd
        exact hhd
      have hdeq0 := hdelta ls hlsLen t_hd hden
      have hrv_sub := reads_substLevels hnd_r hnd hls hlen hrv₀
      rw [close_toOpen_substLevels (fun _ => .anonymous) priv] at hrv_sub
      let lsFun : Param r.params.length → Level ps.length := fun i => ls[i.val]'(by omega)
      have hrv_wk : Reads E .all ρ ps hnd Ξ φ
          (OpenTerm.close priv (v.toOpen.substLevels r.params us))
          ((v₀{lsFun}).wkClosed) := by
        suffices ∀ (n' : Nat) (hn : 0 + n = n') (Ξ' : LocalContext ζ ps.length n' m)
            (φ' : Nat → Option (Var n')),
            Reads E .all ρ ps hnd Ξ' φ'
              (OpenTerm.close priv (v.toOpen.substLevels r.params us))
              ((v₀{lsFun}).wkClosed) from this n (Nat.zero_add n) Ξ φ
        intro n' hn; subst hn; intro Ξ' φ'
        have hren0 : LocalTeleRen E .nil Ξ' (fun w => .var (Ren.liftN (Fin.castAdd n) 0 w)) (fun w => w.elim0) :=
          { ren := fun w => w.elim0
            comm := fun w => w.elim0 }
        have hwk := reads_wk_closed (n := 0) (d := n) (k := 0) (φ₂ := φ')
          (openTermH_closedAt_substLevels hv_cl) (fun _ _ h => by cases h) hren0 hrv_sub
        simpa only [Expr.wkClosed_eq_rename, Ren.liftN,
          show (Fin.elim0 : Ren 0 (0 + n)) = Fin.castAdd n from funext fun w => w.elim0] using hwk
      have hdeq : E[Ξ.toCtx] ⊢ t_hd.wkClosed.subst Ξ.letSubst ≡
          ((v₀{lsFun}).wkClosed).subst Ξ.letSubst :
          ((ty₀{lsFun}).wkClosed) := by
        rw [Expr.wkClosed_subst, Expr.wkClosed_subst]
        exact defeq_wkClosed_local Ξ.toCtx hdeq0
      rw [foldl_app_subst] at hty
      have hcongr := foldl_app_head_congr hE hΓ (rest'.map (Expr.subst Ξ.letSubst)) hdeq hty
      refine ⟨hy_cl, rest'.foldl Expr.app ((v₀{lsFun}).wkClosed),
        reads_apps_build hrv_wk hrest, ?_⟩
      rw [foldl_app_subst, foldl_app_subst]
      exact hcongr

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

/-- Any `RoleCoord` accepts universe argument lists of a single fixed arity: if `Roles.denote`
succeeds at both `ls₁` and `ls₂`, then `ls₁.length = ls₂.length`. -/
private theorem denote_length_unique {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {rc : RoleCoord (ζ := ζ)} {ℓ₁ ℓ₂ : Nat}
    {ls₁ : List (Level ℓ₁)} {ls₂ : List (Level ℓ₂)}
    {t₁ : Expr ζ ℓ₁ 0} {t₂ : Expr ζ ℓ₂ 0}
    (h₁ : ρ.denote rc ls₁ = some t₁)
    (h₂ : ρ.denote rc ls₂ = some t₂) :
    ls₁.length = ls₂.length := by
  cases rc with
  | const _ _ _ | ind _ _ =>
    simp only [Roles.denote, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨f₁, hf₁, _⟩ := h₁
    obtain ⟨f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | ctor η s c =>
    simp only [Roles.denote, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h₁ h₂
    obtain ⟨_, _, f₁, hf₁, _⟩ := h₁
    obtain ⟨_, _, f₂, hf₂, _⟩ := h₂
    exact (listToFinFun_some_length hf₁).trans (listToFinFun_some_length hf₂).symm
  | recr η s =>
    simp only [Roles.denote, Option.bind_eq_bind, Option.bind_eq_some_iff] at h₁ h₂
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
  | quotTy _ | quotMk _ | quotLift _ | quotInd _ =>
    simp only [Roles.denote, Option.map_eq_some_iff] at h₁ h₂
    obtain ⟨_, hx, _⟩ := h₁
    obtain ⟨_, hy, _⟩ := h₂
    exact (quotHeadSpec_some_length hx).trans (quotHeadSpec_some_length hy).symm

private theorem gadget_singleton {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {rows₀ : List Row} (hdefs : DefRowsRead E ρ rows₀)
    {ps : List Name} {hnd : ps.Nodup} {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {x : OpenTerm} {e : Expr ζ ps.length n} {nm p : Name} {us : List ULevel}
    {args : List OpenTerm} {r : Row} {v : Term} {h : Hints}
    (hrx : Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv x) e)
    (hsp : x.spine = (.const (.name nm) us, args))
    (hr : r ∈ rows₀) (hnm : r.name = nm) (hk : r.kind = .definition v h)
    (hu : r.unsafeFlag = false) (hp : r.partialFlag = false) (hps : r.params = [p]) :
    ∃ u, us = [u] := by
  have heq := openTermH_spine_apps_eq x
  rw [hsp] at heq
  rw [← heq] at hrx
  obtain ⟨_, _, _, hc, _⟩ := reads_apps_inv hrx
  cases hc with
  | @const _ _ _ _ _ _ ls t hls hhd =>
    obtain ⟨rc, _, _, _, hrc, _, _, ⟨ls₀, _, hlen, hden⟩, _⟩ := hdefs r hr v h hk hu hp
    simp only [Roles.head, SessionHead.close, Bind.bind, ← hnm, hrc, Option.bind_some] at hhd
    have hl := hls.length_eq.trans ((denote_length_unique hhd hden).trans hlen)
    rw [hps] at hl
    exact List.length_eq_one_iff.mp hl

/-- Corollary: `UnannotatesT` soundness on `Reads` + `Defeq` (each strip is 1 δ + 1/2 β). -/
theorem reads_unannotates {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {rows₀ : List Row} (hdefs : DefRowsRead E ρ rows₀)
    {unary binary : List Name} (hg : GadgetsOK rows₀ unary binary)
    {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {x₀ y₀ : OpenTerm} {e : Expr ζ ps.length n} {T : Expr ζ ps.length m}
    (hΓ : E[Ξ.toCtx] ⊢ ok) (hcl : x₀.ClosedAt 0)
    (hu : UnannotatesT unary binary x₀ y₀)
    (hrx : Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv x₀) e)
    (hty : E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T) :
    y₀.ClosedAt 0 ∧
    ∃ e' : Expr ζ ps.length n,
      Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv y₀) e' ∧
      (E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst ≡ e'.subst Ξ.letSubst : T) := by
  induction hu generalizing e with
  | done _ => exact ⟨hcl, e, hrx, hty⟩
  | @strip x a y harg _ ih =>
    unfold OpenTerm.gadgetArg at harg
    cases hsp : x.spine with
    | mk hd args =>
      rw [hsp] at harg
      cases hd with
      | const ch ls =>
        cases ch with
        | name nm =>
          cases args with
          | nil => cases harg
          | cons a1 rest =>
            cases rest with
            | nil =>
              dsimp only at harg
              split at harg
              · rename_i hmem
                injection harg with hEq; subst hEq
                obtain ⟨r, hr, hrNm, hrU, hrP, p, h, hrPs, hrK⟩ := hg.1 nm (List.contains_iff_mem.mp hmem)
                obtain ⟨u, rfl⟩ := gadget_singleton hdefs hrx hsp hr hrNm hrK hrU hrP hrPs
                have hstep1 : ExposeStepCanon rows₀ x ((OpenTermH.lam (.sort u) (.bound 0)).app a1) :=
                  Or.inr (Or.inr ⟨nm, ([u]), ([a1]), r, _, h, hsp, hr, hrNm, hrK, hrU, hrP, by simp [hrPs], by
                    simp [hrPs, Term.toOpen, OpenTermH.substLevels, ULevel.subst, OpenTermH.apps]⟩)
                obtain ⟨hcl1, e₁, hr₁, hdeq₁⟩ := reads_exposeStepCanon hE hdefs hnd hΓ hcl hstep1 hrx hty
                have hstep2 : ExposeStepCanon rows₀ ((OpenTermH.lam (.sort u) (.bound 0)).app a1) a1 :=
                  Or.inl ⟨.sort u, .bound 0, a1, [], by simp [OpenTermH.spine], by
                    simp [OpenTermH.substOne, OpenTermH.mapVars, OpenTermH.apps,
                      openTermH_shift_eq_self hcl1.2]⟩
                obtain ⟨hcl2, e₂, hr₂, hdeq₂⟩ := reads_exposeStepCanon hE hdefs hnd hΓ hcl1 hstep2 hr₁ hdeq₁.right
                obtain ⟨hcly, e₃, hr₃, hdeq₃⟩ := ih hcl2 hr₂ hdeq₂.right
                exact ⟨hcly, e₃, hr₃, hdeq₁.trans (hdeq₂.trans hdeq₃)⟩
              · cases harg
            | cons a2 rest2 =>
              cases rest2 with
              | nil =>
                dsimp only at harg
                split at harg
                · rename_i hmem
                  injection harg with hEq; subst hEq
                  obtain ⟨r, hr, hrNm, hrU, hrP, p, A, h, hrPs, hrK⟩ := hg.2 nm (List.contains_iff_mem.mp hmem)
                  obtain ⟨u, rfl⟩ := gadget_singleton hdefs hrx hsp hr hrNm hrK hrU hrP hrPs
                  let A' := A.toOpen.substLevels ([p]) ([u])
                  have hstep1 : ExposeStepCanon rows₀ x
                      (((OpenTermH.lam (.sort u) (.lam A' (.bound 1))).app a1).app a2) :=
                    Or.inr (Or.inr ⟨nm, ([u]), ([a1, a2]), r, _, h, hsp, hr, hrNm, hrK, hrU, hrP, by simp [hrPs], by
                      simp [hrPs, Term.toOpen, OpenTermH.substLevels, ULevel.subst, OpenTermH.apps, A']⟩)
                  obtain ⟨hcl1, e₁, hr₁, hdeq₁⟩ := reads_exposeStepCanon hE hdefs hnd hΓ hcl hstep1 hrx hty
                  have ha1_cl : a1.ClosedAt 0 := hcl1.1.2
                  have hstep2 : ExposeStepCanon rows₀
                      (((OpenTermH.lam (.sort u) (.lam A' (.bound 1))).app a1).app a2)
                      ((OpenTermH.lam (A'.substOne a1 0) a1).app a2) :=
                    Or.inl ⟨.sort u, .lam A' (.bound 1), a1, ([a2]), by simp [OpenTermH.spine], by
                      simp [OpenTermH.substOne, OpenTermH.mapVars, OpenTermH.apps,
                        openTermH_shift_eq_self ha1_cl]⟩
                  obtain ⟨hcl2, e₂, hr₂, hdeq₂⟩ := reads_exposeStepCanon hE hdefs hnd hΓ hcl1 hstep2 hr₁ hdeq₁.right
                  have hstep3 : ExposeStepCanon rows₀ ((OpenTermH.lam (A'.substOne a1 0) a1).app a2) a1 :=
                    Or.inl ⟨A'.substOne a1 0, a1, a2, [], by simp [OpenTermH.spine], by
                      simp [OpenTermH.apps, openTermH_substOne_of_closedAt ha1_cl]⟩
                  obtain ⟨hcl3, e₃, hr₃, hdeq₃⟩ := reads_exposeStepCanon hE hdefs hnd hΓ hcl2 hstep3 hr₂ hdeq₂.right
                  obtain ⟨hcly, e₄, hr₄, hdeq₄⟩ := ih hcl3 hr₃ hdeq₃.right
                  exact ⟨hcly, e₄, hr₄, hdeq₁.trans (hdeq₂.trans (hdeq₃.trans hdeq₄))⟩
                · cases harg
              | cons _ _ => cases harg
        | priv _ => cases harg
      | bound _ | free _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _
      | proj _ _ _ | natLit _ | strLit _ => cases harg

/-! #### 2.4 `reads_lvlMapEq_exists`, `reads_lvlMapEq_defeq`, and `reads_ctxEquiv` -/

private theorem ulevel_denotes_of_paramsIn_exp {ps : List Name} :
    ∀ (l : ULevel), l.ParamsIn ps → ∃ u : Level ps.length, ULevel.Denotes ps l u
  | .zero, _ => ⟨.zero, .zero⟩
  | .succ l, h =>
      let ⟨u, hu⟩ := ulevel_denotes_of_paramsIn_exp l h
      ⟨.succ u, .succ hu⟩
  | .max a b, ⟨ha, hb⟩ =>
      let ⟨u, hu⟩ := ulevel_denotes_of_paramsIn_exp a ha
      let ⟨v, hv⟩ := ulevel_denotes_of_paramsIn_exp b hb
      ⟨.max u v, .max hu hv⟩
  | .imax a b, ⟨ha, hb⟩ =>
      let ⟨u, hu⟩ := ulevel_denotes_of_paramsIn_exp a ha
      let ⟨v, hv⟩ := ulevel_denotes_of_paramsIn_exp b hb
      ⟨.imax u v, .imax hu hv⟩
  | .param n, h => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
      exact ⟨.param ⟨i, hi⟩, .param ⟨i, hi⟩⟩

private theorem ulevel_denotes_paramsIn_exp {ps : List Name} {l : ULevel} {u : Level ps.length}
    (h : ULevel.Denotes ps l u) : l.ParamsIn ps := by
  induction h with
  | zero => trivial
  | succ _ ih => exact ih
  | max _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | imax _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | param i => exact List.getElem_mem i.isLt

private theorem ulevel_denotes_eval_exp {ps : List Name} (hnd : ps.Nodup) (ν : Param ps.length → Nat)
    {l : ULevel} {u : Level ps.length} (h : ULevel.Denotes ps l u) :
    let φ : Name → Nat := fun n => match ps.idxOf? n with
      | some i => if hi : i < ps.length then ν ⟨i, hi⟩ else 0
      | none => 0
    u.eval ν = l.eval φ := by
  intro φ
  induction h with
  | zero => rfl
  | succ _ ih => simp only [Level.eval_succ, ULevel.eval, ih]
  | max _ _ ih1 ih2 => simp only [Level.eval_max, ULevel.eval, ih1, ih2]
  | imax _ _ ih1 ih2 =>
    simp only [Level.eval_imax, ULevel.eval, ih1, ih2]
    rfl
  | param i =>
    simp only [Level.eval_param, ULevel.eval, φ]
    have hidx : ps.idxOf? ps[i] = some i.val :=
      List.idxOf?_eq_some_iff.mpr ⟨i.isLt, rfl, fun j hj heq => by
        have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega⟩
    rw [hidx]; simp only [i.isLt, ↓reduceDIte]

private theorem ulevel_denotes_of_eval_eq_exp {ps : List Name} (hnd : ps.Nodup)
    {l₁ l₂ : ULevel} {u₁ : Level ps.length}
    (h₁ : ULevel.Denotes ps l₁ u₁) (heq : ∀ φ, l₁.eval φ = l₂.eval φ)
    (hin : l₂.ParamsIn ps) : ULevel.Denotes ps l₂ u₁ := by
  obtain ⟨u₂, h₂⟩ := ulevel_denotes_of_paramsIn_exp l₂ hin
  have hu : u₁ = u₂ := Level.ext fun ν => by
    rw [ulevel_denotes_eval_exp hnd ν h₁, ulevel_denotes_eval_exp hnd ν h₂]
    exact heq _
  exact hu ▸ h₂

private theorem reads_levelsIn {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n} (hr : Reads E R ρ ps hnd Ξ φ t e) :
    Term.LevelsIn ps t := by
  induction hr with
  | bound _ | free _ | natLit _ | strLit _ => trivial
  | sort hu => exact ulevel_denotes_paramsIn_exp hu
  | const hls hhd =>
    clear hhd
    intro l hl
    induction hls with
    | nil => cases hl
    | cons hu _ ih =>
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact ulevel_denotes_paramsIn_exp hu
      · exact ih hl'
  | app _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | pi _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩
  | proj _ _ _ _ _ _ _ _ _ ihs => exact ihs

/-- Transporting `Reads` across `OpenTermH.LvlMapEq` when the target tree's universe parameters all
belong to `ps` (same `Expr` `e` by `Level.ext` on `ULevel.Denotes`). -/
theorem reads_lvlMapEq_exists {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {x₁ x₂ : OpenTerm} {e : Expr ζ ps.length n}
    (hlvl : OpenTermH.LvlMapEq x₁ x₂)
    (hlevels : Term.LevelsIn ps (OpenTerm.close priv x₂))
    (hr₁ : Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv x₁) e) :
    Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv x₂) e := by
  induction hlvl generalizing n m Ξ φ e with
  | bound => exact hr₁
  | free => exact hr₁
  | natLit => exact hr₁
  | strLit => exact hr₁
  | sort hl =>
    cases hr₁ with
    | sort hu => exact .sort (ulevel_denotes_of_eval_eq_exp hnd hu hl hlevels)
  | @const _ ls₁ ls₂ hls =>
    cases hr₁ with
    | @const _ _ _ _ _ _ ls _ hden hhd =>
      have hden₂ : List.Forall₂ (ULevel.Denotes ps) ls₂ ls := by
        clear hhd
        induction hls generalizing ls with
        | nil => cases hden; exact .nil
        | cons ha _ ih =>
          cases hden with
          | cons hu hrest =>
            exact .cons
              (ulevel_denotes_of_eval_eq_exp hnd hu ha (hlevels _ (List.mem_cons_self ..)))
              (ih (fun l hl => hlevels l (List.mem_cons_of_mem _ hl)) hrest)
      exact .const hden₂ hhd
  | app _ _ ih1 ih2 =>
    cases hr₁ with
    | app hf ha => exact .app (ih1 hlevels.1 hf) (ih2 hlevels.2 ha)
  | lam _ _ ih1 ih2 =>
    cases hr₁ with
    | lam hA hb => exact .lam (ih1 hlevels.1 hA) (ih2 hlevels.2 hb)
  | pi _ _ ih1 ih2 =>
    cases hr₁ with
    | pi hA hb => exact .pi (ih1 hlevels.1 hA) (ih2 hlevels.2 hb)
  | letE _ _ _ ih1 ih2 ih3 =>
    cases hr₁ with
    | letE hA hv hb => exact .letE (ih1 hlevels.1 hA) (ih2 hlevels.2.1 hv) (ih3 hlevels.2.2 hb)
  | proj _ ih =>
    cases hr₁ with
    | proj hco hdec huniq hlt hfi hs hsty hok hgp =>
      exact .proj hco hdec huniq hlt hfi (ih hlevels hs) hsty hok hgp

/-- Two `OpenTermH.LvlMapEq` trees that both read in `ps` have `Defeq`-equal readings
(by `Level.ext` on `ULevel.Denotes`, plus `reads_unique_defeq_gen` at `ReadsTheory.lean:262`). -/
theorem reads_lvlMapEq_defeq {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup) {priv : Nat → Name}
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {x₀ x : OpenTerm} {e₀ e : Expr ζ ps.length n} {T : Expr ζ ps.length m}
    (hΓ : E[Ξ.toCtx] ⊢ ok) (hlvl : OpenTermH.LvlMapEq x₀ x)
    (hr₀ : Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv x₀) e₀)
    (hr : Reads E .all ρ ps hnd Ξ φ (OpenTerm.close priv x) e)
    (hty₀ : E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst : T) :
    E[Ξ.toCtx] ⊢ e₀.subst Ξ.letSubst ≡ e.subst Ξ.letSubst : T := by
  have hr₀' := reads_lvlMapEq_exists hnd hlvl (reads_levelsIn hr) hr₀
  exact reads_unique_defeq_gen hE hΓ (ctxEquiv_refl hΓ) (ctxEquiv_refl hΓ)
    (fun _ => .inl rfl) (fun _ => .inl rfl) (fun _ => .inl rfl)
    (fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact .inl rfl)
    hr₀' hr hty₀

/-- Context-equivalence transport for typed `Reads`: transports binder domains along `CtxEquiv`
(`Leap.SessionTheory.CtxEquiv`, using `hty` to invert binder typing in `lam`/`pi`/`letE`) and
transports `Reads.proj`'s typing premise via `Defeq.subst_congr_of_typed`
(`Metalean/Checker/Value/SubstCongr.lean:405`). -/
theorem reads_ctxEquiv {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup) {n m : Nat}
    {Ξ₁ Ξ₂ : LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Term} {e : Expr ζ ps.length n} {T : Expr ζ ps.length m}
    (hΓ₁ : E[Ξ₁.toCtx] ⊢ ok) (hΓ₂ : E[Ξ₂.toCtx] ⊢ ok)
    (hctx : CtxEquiv E Ξ₁.toCtx Ξ₂.toCtx)
    (hsub : ∀ v : Var n, ∃ Tv, E[Ξ₁.toCtx] ⊢ Ξ₁.letSubst v ≡ Ξ₂.letSubst v : Tv)
    (hr : Reads E .all ρ ps hnd Ξ₁ φ t e)
    (hty : E[Ξ₁.toCtx] ⊢ e.subst Ξ₁.letSubst : T) :
    Reads E .all ρ ps hnd Ξ₂ φ t e := by
  induction hr with
  | bound hlt => exact .bound hlt
  | free hf => exact .free hf
  | sort hu => exact .sort hu
  | const hls hhd => exact .const hls hhd
  | natLit hl => exact .natLit hl
  | strLit hl => exact .strLit hl
  | app hf ha ihf iha =>
    obtain ⟨A, B, hfTy, haTy, _⟩ := Defeq.app_inv hty
    exact .app (ihf hΓ₁ hΓ₂ hctx hsub hfTy) (iha hΓ₁ hΓ₂ hctx hsub haTy)
  | @lam n m Ξ₁ φ d b d' b' hd hb ihd ihb =>
    obtain ⟨B, hbTy, hTconv⟩ := Defeq.lam_inv hty hΓ₁
    obtain ⟨_, hpiTy⟩ := hTconv.right
    obtain ⟨⟨u₁, hdTy⟩, _⟩ := Defeq.forallE_inv hpiTy
    have hdEq : E[Ξ₁.toCtx] ⊢ d'.subst Ξ₁.letSubst ≡ d'.subst Ξ₂.letSubst : .sort u₁ :=
      Defeq.subst_congr_of_typed hE hΓ₁ hsub hdTy
    have hΓ₁' : E[Ξ₁.toCtx.snoc (d'.subst Ξ₁.letSubst)] ⊢ ok := hΓ₁.snoc ⟨u₁, hdTy⟩
    have hΓ₂' : E[Ξ₂.toCtx.snoc (d'.subst Ξ₂.letSubst)] ⊢ ok :=
      hΓ₂.snoc ⟨u₁, ctxEquiv_toRight hctx hdEq.right⟩
    have hctx' : CtxEquiv E (Ξ₁.toCtx.snoc (d'.subst Ξ₁.letSubst))
        (Ξ₂.toCtx.snoc (d'.subst Ξ₂.letSubst)) :=
      .snoc hctx (.single ⟨u₁, hdEq⟩)
    have hsub' : ∀ v : Var (n + 1),
        ∃ Tv, E[(Ξ₁.snocVar d').toCtx] ⊢ (Ξ₁.snocVar d').letSubst v ≡ (Ξ₂.snocVar d').letSubst v : Tv := by
      intro v
      cases v using Fin.lastCases with
      | last =>
        refine ⟨(d'.subst Ξ₁.letSubst).wk, ?_⟩
        simp only [LocalContext.letSubst, Subst.lift_last]
        have hget : E[(Ξ₁.snocVar d').toCtx] ⊢ (Ξ₁.snocVar d').toCtx.get (Fin.last m) : .sort u₁ := by
          rw [LocalContext.toCtx, Ctx.get_last]; exact hdTy.wk _
        simpa [LocalContext.toCtx, Ctx.get_last] using Defeq.var hget
      | cast w =>
        obtain ⟨Tw, hdw⟩ := hsub w
        refine ⟨Tw.wk, ?_⟩
        simp only [LocalContext.letSubst, Subst.lift_castSucc]
        exact hdw.wk _
    exact .lam (ihd hΓ₁ hΓ₂ hctx hsub hdTy) (ihb hΓ₁' hΓ₂' hctx' hsub' hbTy)
  | @pi n m Ξ₁ φ d b d' b' hd hb ihd ihb =>
    obtain ⟨⟨u₁, hdTy⟩, ⟨u₂, hbTy⟩⟩ := Defeq.forallE_inv hty
    have hdEq : E[Ξ₁.toCtx] ⊢ d'.subst Ξ₁.letSubst ≡ d'.subst Ξ₂.letSubst : .sort u₁ :=
      Defeq.subst_congr_of_typed hE hΓ₁ hsub hdTy
    have hΓ₁' : E[Ξ₁.toCtx.snoc (d'.subst Ξ₁.letSubst)] ⊢ ok := hΓ₁.snoc ⟨u₁, hdTy⟩
    have hΓ₂' : E[Ξ₂.toCtx.snoc (d'.subst Ξ₂.letSubst)] ⊢ ok :=
      hΓ₂.snoc ⟨u₁, ctxEquiv_toRight hctx hdEq.right⟩
    have hctx' : CtxEquiv E (Ξ₁.toCtx.snoc (d'.subst Ξ₁.letSubst))
        (Ξ₂.toCtx.snoc (d'.subst Ξ₂.letSubst)) :=
      .snoc hctx (.single ⟨u₁, hdEq⟩)
    have hsub' : ∀ v : Var (n + 1),
        ∃ Tv, E[(Ξ₁.snocVar d').toCtx] ⊢ (Ξ₁.snocVar d').letSubst v ≡ (Ξ₂.snocVar d').letSubst v : Tv := by
      intro v
      cases v using Fin.lastCases with
      | last =>
        refine ⟨(d'.subst Ξ₁.letSubst).wk, ?_⟩
        simp only [LocalContext.letSubst, Subst.lift_last]
        have hget : E[(Ξ₁.snocVar d').toCtx] ⊢ (Ξ₁.snocVar d').toCtx.get (Fin.last m) : .sort u₁ := by
          rw [LocalContext.toCtx, Ctx.get_last]; exact hdTy.wk _
        simpa [LocalContext.toCtx, Ctx.get_last] using Defeq.var hget
      | cast w =>
        obtain ⟨Tw, hdw⟩ := hsub w
        refine ⟨Tw.wk, ?_⟩
        simp only [LocalContext.letSubst, Subst.lift_castSucc]
        exact hdw.wk _
    exact .pi (ihd hΓ₁ hΓ₂ hctx hsub hdTy) (ihb hΓ₁' hΓ₂' hctx' hsub' hbTy)
  | @letE n m Ξ₁ φ ty v b ty' v' b' htyR hv hb iht ihv ihb =>
    obtain ⟨rT, ⟨u₁, htyTy⟩, hvTy, hinstTy, _⟩ := Defeq.letE_inv hty hΓ₁
    have hvEq : E[Ξ₁.toCtx] ⊢ v'.subst Ξ₁.letSubst ≡ v'.subst Ξ₂.letSubst : ty'.subst Ξ₁.letSubst :=
      Defeq.subst_congr_of_typed hE hΓ₁ hsub hvTy
    have hsub' : ∀ w : Var (n + 1),
        ∃ Tw, E[(Ξ₁.snocLet ty' v').toCtx] ⊢ (Ξ₁.snocLet ty' v').letSubst w ≡
          (Ξ₂.snocLet ty' v').letSubst w : Tw := by
      intro w
      cases w using Fin.lastCases with
      | last => exact ⟨ty'.subst Ξ₁.letSubst, by simpa [LocalContext.toCtx, LocalContext.letSubst] using hvEq⟩
      | cast u => simpa [LocalContext.toCtx, LocalContext.letSubst] using hsub u
    have hbTy : E[(Ξ₁.snocLet ty' v').toCtx] ⊢ b'.subst (Ξ₁.snocLet ty' v').letSubst : rT := by
      simpa only [LocalContext.toCtx, LocalContext.letSubst, ← Expr.inst_subst_lift] using hinstTy
    exact .letE (iht hΓ₁ hΓ₂ hctx hsub htyTy) (ihv hΓ₁ hΓ₂ hctx hsub hvTy)
      (ihb hΓ₁ hΓ₂ hctx hsub' hbTy)
  | @proj ι η n m Ξ₁ φ owner idx s s' sSort c hi ls vp ps_raw fieldIdx dec
      hco hdec huniq hlt hfi hs hsty hok hgp ihs =>
    rw [canonicalProjTerm_subst] at hty
    have ⟨hpsTy, _⟩ := canonicalProjTerm_typing_inv hE hty
    have hsEq := Defeq.subst_congr_of_typed hE hΓ₁ hsub hsty
    have hpsEq : ∀ p : Fin ι.nparams,
        E[Ξ₁.toCtx] ⊢ (ps_raw p).subst Ξ₁.letSubst ≡ (ps_raw p).subst Ξ₂.letSubst :
          (E.get η).block.paramType ls (fun q => (ps_raw q).subst Ξ₁.letSubst) p :=
      fun p => Defeq.subst_congr_of_typed hE hΓ₁ hsub (hpsTy p)
    have hindEq : E[Ξ₁.toCtx] ⊢
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ₁.letSubst) hi.elim ≡
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ₂.letSubst) hi.elim :
        .sort (E.get η).block.level{ls} :=
      Defeq.indDF hpsEq (fun i => hi.elim i)
    have hsty₂ : E[Ξ₂.toCtx] ⊢ s'.subst Ξ₂.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ₂.letSubst) hi.elim :=
      ctxEquiv_toRight hctx (Defeq.defeqDF hindEq hsEq.right)
    exact .proj hco hdec huniq hlt hfi (ihs hΓ₁ hΓ₂ hctx hsub hsty) hsty₂ hok hgp

/-! ### 3. Transparent auxiliary definition environment `defAuxEnv` and unfolding -/

/-- Signature obtained by appending `k` transparent `.def` entries of level arity `ℓ` to `ζ`. -/
def defAuxSigsAux (ζ : Sigs) (ℓ : Nat) : Nat → Sigs
  | 0 => ζ
  | k + 1 => (defAuxSigsAux ζ ℓ k).snoc (.const .def ℓ)

abbrev defAuxSigs (P : Pred) (b : BlockDecl) (syn : BlockSyn b) : Sigs :=
  defAuxSigsAux (famAxSigs P.ζ syn.universes.length b.types.length)
    syn.universes.length syn.registry.length

/-- Signature inclusion from `ζ` into `defAuxSigsAux ζ ℓ k`. -/
def defAuxSigPre (ζ : Sigs) (ℓ : Nat) : (k : Nat) → (ζ ⟶ defAuxSigsAux ζ ℓ k)
  | 0 => .refl
  | k + 1 => .step (defAuxSigPre ζ ℓ k)

/-- The `a`-th transparent definition head in `defAuxSigsAux ζ ℓ k` (for `a < k`). -/
def defAuxHeadAux (ζ : Sigs) (ℓ : Nat) : (k : Nat) → (a : Fin k) →
    Head (defAuxSigsAux ζ ℓ k) (.const .def ℓ)
  | k + 1, a =>
      if h : a.val = k then Head.here
      else Head.there (defAuxHeadAux ζ ℓ k ⟨a.val, by omega⟩)

def defAuxHead (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (a : Fin syn.registry.length) :
    Head (defAuxSigs P b syn) (.const .def syn.universes.length) :=
  defAuxHeadAux (famAxSigs P.ζ syn.universes.length b.types.length)
    syn.universes.length syn.registry.length a

/-- Classify a head of `defAuxSigsAux ζ ℓ k` as either a base head of `ζ` or one of the `k`
transparent auxiliary definitions. -/
def classifyDefAuxHead {ζ : Sigs} {ℓ : Nat} :
    (k : Nat) → {sig : Sig} → Head (defAuxSigsAux ζ ℓ k) sig →
    Sum (Head ζ sig) (Σ' (_ : Fin k), sig = .const .def ℓ)
  | 0, _, η => .inl η
  | k + 1, _, .here => .inr ⟨Fin.last k, rfl⟩
  | k + 1, _, .there η =>
      match classifyDefAuxHead k η with
      | .inl η₀ => .inl η₀
      | .inr ⟨a, h⟩ => .inr ⟨a.castSucc, h⟩

private theorem classifyDefAuxHead_base {ζ : Sigs} {ℓ : Nat} :
    ∀ (k : Nat) {sig : Sig} (η₀ : Head ζ sig),
      classifyDefAuxHead (ζ := ζ) (ℓ := ℓ) k (η₀.map (defAuxSigPre ζ ℓ k)) = .inl η₀
  | 0, _, _ => rfl
  | k + 1, _, η₀ => by
    unfold classifyDefAuxHead
    rw [show η₀.map (defAuxSigPre ζ ℓ (k + 1)) = (η₀.map (defAuxSigPre ζ ℓ k)).there from rfl]
    simp only [classifyDefAuxHead_base k η₀]

theorem classifyDefAuxHead_aux {ζ : Sigs} {ℓ : Nat} :
    ∀ (k : Nat) (a : Fin k),
      classifyDefAuxHead (ζ := ζ) (ℓ := ℓ) k (defAuxHeadAux ζ ℓ k a) = .inr ⟨a, rfl⟩
  | k + 1, a => by
    unfold defAuxHeadAux
    by_cases heq : a.val = k
    · simp only [heq, ↓reduceDIte]
      have ha : a = Fin.last k := Fin.ext heq
      subst ha; rfl
    · simp only [heq, ↓reduceDIte]
      have ih := classifyDefAuxHead_aux (ζ := ζ) (ℓ := ℓ) k ⟨a.val, by omega⟩
      simp only [classifyDefAuxHead, ih]
      rfl

private theorem classifyDefAuxHead_inl_eq {ζ : Sigs} {ℓ : Nat} :
    ∀ (k : Nat) {sig : Sig} {η : Head (defAuxSigsAux ζ ℓ k) sig} {η₀ : Head ζ sig},
      classifyDefAuxHead k η = .inl η₀ → η = η₀.map (defAuxSigPre ζ ℓ k)
  | 0, _, _, _, h => by cases h; rfl
  | k + 1, _, .here, _, h => by cases h
  | k + 1, _, .there η, η₀, h => by
    change (match classifyDefAuxHead k η with
      | Sum.inl η₁ => Sum.inl η₁
      | Sum.inr ⟨a, h'⟩ => Sum.inr (PSigma.mk a.castSucc h')) = Sum.inl η₀ at h
    cases hc : classifyDefAuxHead k η with
    | inl η₁ =>
      rw [hc] at h; injection h with hEq; subst hEq
      exact congrArg Head.there (classifyDefAuxHead_inl_eq k hc)
    | inr p => rw [hc] at h; cases h

private theorem classifyDefAuxHead_inr_eq {ζ : Sigs} {ℓ : Nat} :
    ∀ (k : Nat) {sig : Sig} {η : Head (defAuxSigsAux ζ ℓ k) sig}
      {a : Fin k} {hsig : sig = .const .def ℓ},
      classifyDefAuxHead k η = .inr ⟨a, hsig⟩ →
      hsig ▸ η = defAuxHeadAux ζ ℓ k a
  | 0, _, _, a, _, _ => a.elim0
  | k + 1, _, .here, a, hsig, h => by
    cases h
    simp [defAuxHeadAux]
    rfl
  | k + 1, sig, .there η, a, hsig, h => by
    have h' : (match classifyDefAuxHead (ζ := ζ) (ℓ := ℓ) k η with
      | .inl η₁ => .inl η₁
      | .inr ⟨a', h''⟩ => .inr (PSigma.mk (β := fun _ => sig = Sig.const .def ℓ) a'.castSucc h'')) =
        (.inr (PSigma.mk (β := fun _ => sig = Sig.const .def ℓ) a hsig) :
          Sum (Head ζ sig) (Σ' (_ : Fin (k + 1)), sig = Sig.const .def ℓ)) := h
    cases hc : classifyDefAuxHead (ζ := ζ) (ℓ := ℓ) k η with
    | inl _ => rw [hc] at h'; cases h'
    | inr p =>
      rcases p with ⟨a', h''⟩
      rw [hc] at h'
      injection h' with hp
      have ha : a = a'.castSucc := by cases hp; rfl
      subst ha
      have hne : a'.val ≠ k := Nat.ne_of_lt a'.isLt
      have ih := classifyDefAuxHead_inr_eq k hc
      subst h''
      simp only [defAuxHeadAux, Fin.val_castSucc, hne, ↓reduceDIte]
      exact congrArg Head.there ih

private theorem defAuxHeadAux_inj {ζ : Sigs} {ℓ : Nat} {k : Nat} {a₁ a₂ : Fin k}
    (h : defAuxHeadAux ζ ℓ k a₁ = defAuxHeadAux ζ ℓ k a₂) : a₁ = a₂ := by
  have h1 := classifyDefAuxHead_aux (ζ := ζ) (ℓ := ℓ) k a₁
  have h2 := classifyDefAuxHead_aux (ζ := ζ) (ℓ := ℓ) k a₂
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hp
  cases hp; rfl

private theorem defAuxHeadAux_ne_base {ζ : Sigs} {ℓ : Nat} {k : Nat}
    (a : Fin k) (η₀ : Head ζ (.const .def ℓ)) :
    defAuxHeadAux ζ ℓ k a ≠ η₀.map (defAuxSigPre ζ ℓ k) := by
  intro heq
  have h1 := classifyDefAuxHead_aux (ζ := ζ) (ℓ := ℓ) k a
  rw [heq, classifyDefAuxHead_base] at h1
  cases h1

/-- Environment obtained by appending the first `k` transparent auxiliary definitions to `pubEnv`. -/
def defAuxEnvAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    (k : Nat) → (hk : k ≤ syn.registry.length) →
    Env (defAuxSigsAux (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length k)
  | 0, _ => bev.fe.pubEnv
  | k + 1, hk =>
      let prev := defAuxEnvAux P b syn bev k (Nat.le_of_succ_le hk)
      let pre := defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length k
      let a : Fin syn.registry.length := ⟨k, hk⟩
      let ty := ((bev.fe.teleTypes (Fin.natAdd b.types.length a)).map
        (famAxPrefix P.ζ syn.universes.length b.types.length)).map pre
      let val := (restoreTerm P b syn bev (Fin.natAdd b.types.length a) Level.param).map pre
      prev.snoc (.def ty val)

abbrev defAuxEnv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Env (defAuxSigs P b syn) :=
  defAuxEnvAux P b syn bev syn.registry.length le_rfl

/-- Environment prefix `bev.fe.pubEnv.as ⟶ (defAuxEnv P b syn bev).as`. -/
def pubToDefAuxAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    (k : Nat) → (hk : k ≤ syn.registry.length) →
    bev.fe.pubEnv.as ⟶ (defAuxEnvAux P b syn bev k hk).as
  | 0, _ => .refl
  | k + 1, hk => Env.Prefix.step (pubToDefAuxAux P b syn bev k (Nat.le_of_succ_le hk))

def pubToDefAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    bev.fe.pubEnv.as ⟶ (defAuxEnv P b syn bev).as :=
  pubToDefAuxAux P b syn bev syn.registry.length le_rfl

private theorem pubToDefAuxAux_sigs (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ (k : Nat) (hk : k ≤ syn.registry.length),
      (pubToDefAuxAux P b syn bev k hk).sigs =
        defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length k
  | 0, _ => rfl
  | k + 1, hk => congrArg Sigs.Prefix.step (pubToDefAuxAux_sigs P b syn bev k (Nat.le_of_succ_le hk))

private theorem pubToDefAux_sigs (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    (pubToDefAux P b syn bev).sigs =
      defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length :=
  pubToDefAuxAux_sigs P b syn bev syn.registry.length le_rfl

private theorem defAuxEnvAux_get_base (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (k : Nat) (hk : k ≤ syn.registry.length) {sig : Sig}
    (η₀ : Head (famAxSigs P.ζ syn.universes.length b.types.length) sig) :
    (defAuxEnvAux P b syn bev k hk).get (η₀.map (defAuxSigPre _ syn.universes.length k)) =
      (bev.fe.pubEnv.get η₀).map (defAuxSigPre _ syn.universes.length k) := by
  have h := Env.get_map (pubToDefAuxAux P b syn bev k hk) η₀
  rwa [pubToDefAuxAux_sigs] at h

private theorem defAuxEnv_get_base (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {sig : Sig} (η₀ : Head (famAxSigs P.ζ syn.universes.length b.types.length) sig) :
    (defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) =
      (bev.fe.pubEnv.get η₀).map (defAuxSigPre _ syn.universes.length syn.registry.length) :=
  defAuxEnvAux_get_base P b syn bev syn.registry.length le_rfl η₀

private theorem expr_map_step_defAuxSigPre {ζ : Sigs} {ℓ k ℓ' n : Nat} (e : Expr ζ ℓ' n) :
    (e.map (defAuxSigPre ζ ℓ k)).map (.step (sig := .const .def ℓ) .refl) =
      e.map (defAuxSigPre ζ ℓ (k + 1)) := by
  have h := (Expr.functor ℓ' n).map_comp_apply (defAuxSigPre ζ ℓ k) (.step (sig := .const .def ℓ) .refl) e
  exact h.symm

private theorem defAuxEnvAux_get_aux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    ∀ (k : Nat) (hk : k ≤ syn.registry.length) (a : Fin k),
      let a' : Fin syn.registry.length := ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩
      (defAuxEnvAux P b syn bev k hk).get (defAuxHeadAux _ syn.universes.length k a) =
        .def (((bev.fe.teleTypes (Fin.natAdd b.types.length a')).map
            (famAxPrefix P.ζ syn.universes.length b.types.length)).map
            (defAuxSigPre _ syn.universes.length k))
          ((restoreTerm P b syn bev (Fin.natAdd b.types.length a') Level.param).map
            (defAuxSigPre _ syn.universes.length k))
  | 0, _, a => a.elim0
  | k + 1, hk, a => by
    unfold defAuxHeadAux
    by_cases heq : a.val = k
    · simp only [heq, ↓reduceDIte]
      rcases a with ⟨av, hlt⟩
      simp only at heq; subst heq
      change Entry.map (.step .refl) (.def _ _) = _
      simp only [Entry.map, expr_map_step_defAuxSigPre]
      rfl
    · simp only [heq, ↓reduceDIte]
      have ih := defAuxEnvAux_get_aux P b syn bev k (Nat.le_of_succ_le hk) ⟨a.val, by omega⟩
      change Entry.map (.step .refl) ((defAuxEnvAux P b syn bev k (Nat.le_of_succ_le hk)).get _) = _
      rw [ih]
      simp only [Entry.map, expr_map_step_defAuxSigPre]
      rfl

def defAuxCoord (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (n : Name) : Option (RoleCoord (ζ := defAuxSigs P b syn)) :=
  match (List.finRange syn.registry.length).find? (fun a : Fin syn.registry.length => bev.priv a.val == n) with
  | some a => some (.const .def syn.universes.length (defAuxHead P b syn a))
  | none =>
      ((pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord n).map
        (RoleCoord.map (pubToDefAux P b syn bev).sigs)

private theorem defAuxCoord_nonPriv (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {n : Name} (hnp : ∀ a : Fin syn.registry.length, bev.priv a.val ≠ n) :
    defAuxCoord P b syn bev n =
      ((pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord n).map
        (RoleCoord.map (pubToDefAux P b syn bev).sigs) := by
  unfold defAuxCoord
  have hnone : (List.finRange syn.registry.length).find? (fun a : Fin syn.registry.length => bev.priv a.val == n) = none :=
    List.find?_eq_none.mpr fun a _ h => hnp a (beq_iff_eq.mp h)
  rw [hnone]

private theorem pubAxRoles_coord_priv_none_exp (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    (a : Fin syn.registry.length) :
    (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord (bev.priv a.val) = none := by
  have hfr := bev.priv_fresh a.val
  have hnotRow : P.ρ.coord (bev.priv a.val) = none := coord_none_of_not_mem_rows P hfr.1
  have hnotPrim : ∀ s : Fin b.types.length, bev.priv a.val ≠ primNamesFn b s := by
    intro s heq
    apply hfr.2
    rw [heq]
    exact primNamesFn_mem_blockRowNames b syn s
  cases hc : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord (bev.priv a.val) with
  | none => rfl
  | some rc =>
    exfalso
    obtain ⟨rc₀, hrc₀, _⟩ := axRoles_coord_reflect b.types.length (Nat.le_refl _)
      (fun j _ => hnotPrim j) hc
    rw [hnotRow] at hrc₀; cases hrc₀

private theorem defAuxHeadAux_position {ζ : Sigs} {ℓ : Nat} :
    ∀ (k : Nat) (a : Fin k), (defAuxHeadAux ζ ℓ k a).position = ζ.length + a.val
  | k + 1, a => by
    unfold defAuxHeadAux
    by_cases heq : a.val = k
    · simp only [heq, ↓reduceDIte]
      have hlen : ∀ (m : Nat), (defAuxSigsAux ζ ℓ m).length = ζ.length + m := by
        intro m; induction m with | zero => rfl | succ m ih => exact congrArg Nat.succ ih
      simp only [Head.position, hlen]
    · simp only [heq, ↓reduceDIte]
      exact defAuxHeadAux_position k ⟨a.val, by omega⟩

private theorem head_position_map_defAuxSigPre {ζ : Sigs} {ℓ : Nat} :
    ∀ (k : Nat) {sig : Sig} (η : Head ζ sig),
      (η.map (defAuxSigPre ζ ℓ k)).position = η.position
  | 0, _, _ => rfl
  | k + 1, _, η => head_position_map_defAuxSigPre k η

private theorem head_map_inj_exp {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {sig : Sig}
    {η₁ η₂ : Head ζ₁ sig} (h : η₁.map pre = η₂.map pre) : η₁ = η₂ := by
  induction pre with
  | refl => exact h
  | step _ ih => exact ih (Head.there.inj h)

theorem defAuxCoord_inj (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {n₁ n₂ : Name} {rc : RoleCoord (ζ := defAuxSigs P b syn)}
    (h1 : defAuxCoord P b syn bev n₁ = some rc) (h2 : defAuxCoord P b syn bev n₂ = some rc) :
    n₁ = n₂ := by
  unfold defAuxCoord at h1 h2
  cases hf1 : (List.finRange syn.registry.length).find? (fun a : Fin syn.registry.length => bev.priv a.val == n₁) <;>
  cases hf2 : (List.finRange syn.registry.length).find? (fun a : Fin syn.registry.length => bev.priv a.val == n₂)
  · simp only [hf1, hf2, Option.map_eq_some_iff] at h1 h2
    obtain ⟨rc₁, hrc₁, rfl⟩ := h1
    obtain ⟨rc₂, hrc₂, heq⟩ := h2
    have hrcEq : rc₁ = rc₂ := by
      cases rc₁ <;> cases rc₂ <;> simp only [RoleCoord.map] at heq <;> try cases heq
      · rename_i ck1 nl1 η1 ck2 nl2 η2
        rcases RoleCoord.const.inj heq with ⟨rfl, rfl, hhd⟩
        rw [head_map_inj_exp _ (eq_of_heq hhd)]
      · rename_i ι1 η1 s1 ι2 η2 s2
        rcases RoleCoord.ind.inj heq with ⟨rfl, hhd, hs⟩
        rw [head_map_inj_exp _ (eq_of_heq hhd), eq_of_heq hs]
      · rename_i ι1 η1 s1 c1 ι2 η2 s2 c2
        rcases RoleCoord.ctor.inj heq with ⟨rfl, hhd, hs, hc⟩
        have hs' := eq_of_heq hs; subst hs'
        rw [head_map_inj_exp _ (eq_of_heq hhd), eq_of_heq hc]
      · rename_i ι1 η1 s1 ι2 η2 s2
        rcases RoleCoord.recr.inj heq with ⟨rfl, hhd, hs⟩
        rw [head_map_inj_exp _ (eq_of_heq hhd), eq_of_heq hs]
      · rename_i η1 η2; rw [head_map_inj_exp _ (RoleCoord.quotTy.inj heq)]
      · rename_i η1 η2; rw [head_map_inj_exp _ (RoleCoord.quotMk.inj heq)]
      · rename_i η1 η2; rw [head_map_inj_exp _ (RoleCoord.quotLift.inj heq)]
      · rename_i η1 η2; rw [head_map_inj_exp _ (RoleCoord.quotInd.inj heq)]
    subst hrcEq
    exact (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coordInj _ _ _ hrc₁ hrc₂
  · rename_i a₂
    simp only [hf1, hf2, Option.map_eq_some_iff, Option.some.injEq] at h1 h2
    obtain ⟨rc₁, _, rfl⟩ := h1
    cases rc₁ with
    | const ck nl η₀ =>
      simp only [RoleCoord.map, RoleCoord.const.injEq] at h2
      rcases h2 with ⟨rfl, rfl, hhd⟩
      have hhd' : η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length) =
          defAuxHeadAux _ syn.universes.length syn.registry.length a₂ := by
        have h' := eq_of_heq hhd
        simpa [defAuxHead, pubToDefAux_sigs] using h'.symm
      exact absurd hhd'.symm (defAuxHeadAux_ne_base a₂ η₀)
    | _ => simp [RoleCoord.map] at h2
  · rename_i a₁
    simp only [hf1, hf2, Option.map_eq_some_iff, Option.some.injEq] at h1 h2
    obtain ⟨rc₂, _, h2eq⟩ := h2
    rw [← h1] at h2eq
    cases rc₂ with
    | const ck nl η₀ =>
      simp only [RoleCoord.map, RoleCoord.const.injEq] at h2eq
      rcases h2eq with ⟨rfl, rfl, hhd⟩
      have hhd' : η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length) =
          defAuxHeadAux _ syn.universes.length syn.registry.length a₁ := by
        have h' := eq_of_heq hhd
        simpa [defAuxHead, pubToDefAux_sigs] using h'
      exact absurd hhd'.symm (defAuxHeadAux_ne_base a₁ η₀)
    | _ => simp [RoleCoord.map] at h2eq
  · rename_i a₁ a₂
    simp only [hf1, hf2, Option.some.injEq] at h1 h2
    rw [← h1] at h2
    rcases RoleCoord.const.inj h2 with ⟨_, _, hhd⟩
    have haEq := defAuxHeadAux_inj (by simpa [defAuxHead] using (eq_of_heq hhd).symm)
    subst haEq
    have h1eq : bev.priv a₁.val = n₁ :=
      beq_iff_eq.mp (List.find?_some (p := fun a : Fin syn.registry.length => bev.priv a.val == n₁) hf1)
    have h2eq : bev.priv a₁.val = n₂ :=
      beq_iff_eq.mp (List.find?_some (p := fun a : Fin syn.registry.length => bev.priv a.val == n₂) hf2)
    exact h1eq.symm.trans h2eq

def defAuxRoles (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Roles (defAuxEnv P b syn bev)
      ((axPre P.pre (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
          b.types.length (Nat.le_refl _)) ≫ pubToDefAux P b syn bev) where
  coord := defAuxCoord P b syn bev
  indDecor {ι} η :=
    match h : classifyDefAuxHead syn.registry.length η with
    | .inl η₀ =>
        have hη : η₀.map (pubToDefAux P b syn bev).sigs = η := by
          rw [pubToDefAux_sigs]; exact (classifyDefAuxHead_inl_eq syn.registry.length h).symm
        ((pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).indDecor η₀).map fun d =>
          hη ▸ d.map (pubToDefAux P b syn bev)
    | .inr ⟨_, h'⟩ => nomatch h'
  coordInj := fun _ _ _ h1 h2 => defAuxCoord_inj P b syn bev h1 h2
  seedPriv := by
    intro n rc hco
    let pre0 : punitEnv.as ⟶ bev.fe.pubEnv.as :=
      axPre P.pre (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
        b.types.length (Nat.le_refl _)
    let preAll : punitEnv.as ⟶ (defAuxEnv P b syn bev).as := pre0 ≫ pubToDefAux P b syn bev
    have hcomp : ((Head.here : Head punitSigs (.inductive PUnit.sig)).map preAll.sigs) =
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre0.sigs).map
          (pubToDefAux P b syn bev).sigs := by
      rw [sigsPrefix_eq preAll.sigs (pre0.sigs.trans (pubToDefAux P b syn bev).sigs)]
      exact (Head.functor _).map_comp_apply _ _ Head.here
    change rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map preAll.sigs).position
    rw [hcomp, pubToDefAux_sigs, head_position_map_defAuxSigPre]
    unfold defAuxCoord at hco
    cases hf : (List.finRange syn.registry.length).find? (fun a : Fin syn.registry.length => bev.priv a.val == n) with
    | some a =>
      simp only [hf, Option.some.injEq] at hco
      subst hco
      simp only [RoleCoord.entryIndex, defAuxHead, defAuxHeadAux_position]
      have hlt := Layered.Check.head_position_lt
        ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre0.sigs)
      omega
    | none =>
      simp only [hf, Option.map_eq_some_iff] at hco
      obtain ⟨rc₀, hrc₀, rfl⟩ := hco
      rw [Layered.Check.roleCoord_entryIndex_map]
      exact (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).seedPriv n rc₀ hrc₀

/-- Environment prefix `P.E.as ⟶ (defAuxEnv P b syn bev).as` (`pre := baseToDefAux.sigs`). -/
def baseToDefAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    P.E.as ⟶ (defAuxEnv P b syn bev).as :=
  axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
    b.types.length (Nat.le_refl _) ≫ pubToDefAux P b syn bev

theorem pubToDefAux_extends (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Roles.Extends (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      (defAuxRoles P b syn bev) (pubToDefAux P b syn bev) where
  pre_sigs := sigsPrefix_eq _ _
  coord_mono n rc hrc := by
    have hnp : ∀ a : Fin syn.registry.length, bev.priv a.val ≠ n := by
      intro a heq
      subst heq
      rw [pubAxRoles_coord_priv_none_exp P b syn bev a] at hrc
      cases hrc
    change defAuxCoord P b syn bev n = _
    rw [defAuxCoord_nonPriv P b syn bev hnp, hrc]
    rfl
  indDecor_mono {ι} η d hd := by
    have hc : classifyDefAuxHead syn.registry.length (η.map (pubToDefAux P b syn bev).sigs) = .inl η := by
      rw [pubToDefAux_sigs, classifyDefAuxHead_base]
    dsimp only [defAuxRoles]
    split
    · rename_i η₀ h
      rw [hc] at h; injection h with hEq; subst hEq
      rw [hd]; rfl
    · rename_i p h; rw [hc] at h; cases h

/-- `defAuxRoles` extends `P.ρ` along `baseToDefAux` (`Roles.Extends.trans` of `axRoles_extends`
and `pubToDefAux_extends`, `Model/Inductive/Evidence.lean:118, 231`). -/
theorem baseToDefAux_extends (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) :
    Roles.Extends P.ρ (defAuxRoles P b syn bev) (baseToDefAux P b syn bev) :=
  Roles.Extends.trans
    (axRoles_extends P.ρ (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
      (primNamesFn b) (primNamesFn_inj bev.primNames_nodup)
      (fun s => coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s)))
      b.types.length (Nat.le_refl _))
    (pubToDefAux_extends P b syn bev)

/-- Unfold every `defAuxHead a` at levels `ls` to `restoreTerm P b syn bev (Fin.natAdd p a) ls`,
leaving all `pubEnv` heads unchanged. -/
def unfoldDefAux (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) {ℓ' : Nat} :
    {n : Nat} → Expr (defAuxSigs P b syn) ℓ' n →
    Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' n
  | _, .var v => .var v
  | _, .sort l => .sort l
  | _, .const η ls =>
      match classifyDefAuxHead syn.registry.length η with
      | .inl η₀ => .const η₀ ls
      | .inr ⟨a, h⟩ =>
          let ls' : Fin syn.universes.length → Level _ :=
            fun j => ls (Fin.cast (by injection h; symm; assumption) j)
          (restoreTerm P b syn bev (Fin.natAdd b.types.length a) ls').wkClosed
  | _, .ind η s ls ps is =>
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .ind η₀ s ls (fun p => unfoldDefAux P b syn bev (ps p))
        (fun i => unfoldDefAux P b syn bev (is i))
  | _, .ctor η s c ls ps fds rfs =>
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .ctor η₀ s c ls (fun p => unfoldDefAux P b syn bev (ps p))
        (fun f => unfoldDefAux P b syn bev (fds f))
        (fun r => unfoldDefAux P b syn bev (rfs r))
  | _, .recr η s ls l ps ms mins is maj =>
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .recr η₀ s ls l (fun p => unfoldDefAux P b syn bev (ps p))
        (fun t => unfoldDefAux P b syn bev (ms t))
        (fun t c => unfoldDefAux P b syn bev (mins t c))
        (fun i => unfoldDefAux P b syn bev (is i))
        (unfoldDefAux P b syn bev maj)
  | _, .quot η l α r =>
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .quot η₀ l (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
  | _, .quotMk η l α r a =>
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .quotMk η₀ l (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
        (unfoldDefAux P b syn bev a)
  | _, .quotLift η l₁ l₂ α r β f h a =>
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .quotLift η₀ l₁ l₂ (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
        (unfoldDefAux P b syn bev β) (unfoldDefAux P b syn bev f)
        (unfoldDefAux P b syn bev h) (unfoldDefAux P b syn bev a)
  | _, .quotInd η l α r β f a =>
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .quotInd η₀ l (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
        (unfoldDefAux P b syn bev β) (unfoldDefAux P b syn bev f)
        (unfoldDefAux P b syn bev a)
  | _, .app f a => .app (unfoldDefAux P b syn bev f) (unfoldDefAux P b syn bev a)
  | _, .lam t body => .lam (unfoldDefAux P b syn bev t) (unfoldDefAux P b syn bev body)
  | _, .forallE t body => .forallE (unfoldDefAux P b syn bev t) (unfoldDefAux P b syn bev body)
  | _, .letE t v body =>
      .letE (unfoldDefAux P b syn bev t) (unfoldDefAux P b syn bev v) (unfoldDefAux P b syn bev body)

-- Constructor equations let each transport proof simplify just its own case.
section
variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn) {ℓ n : Nat}

private theorem unfoldDefAux.var (v : Var n) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.var v) =
      .var v := rfl

private theorem unfoldDefAux.sort (l : Level ℓ) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.sort l) =
      .sort l := rfl

private theorem unfoldDefAux.const {kind : ConstKind} {nlevels : Nat}
      (η : Head (defAuxSigs P b syn) (.const kind nlevels))
      (ls : Fin nlevels → Level ℓ) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.const η ls) =
      match classifyDefAuxHead syn.registry.length η with
      | .inl η₀ => .const η₀ ls
      | .inr ⟨a, h⟩ =>
          let ls' : Fin syn.universes.length → Level _ :=
            fun j => ls (Fin.cast (by injection h; symm; assumption) j)
          (restoreTerm P b syn bev (Fin.natAdd b.types.length a) ls').wkClosed := rfl

private theorem unfoldDefAux.ind {ι : IndSig}
      (η : Head (defAuxSigs P b syn) (.inductive ι))
      (s : Fin ι.nsorts)
      (ls : Fin ι.nlevels → Level ℓ)
      (ps : Fin ι.nparams → Expr (defAuxSigs P b syn) ℓ n)
      (is : Fin (ι.nindices s) → Expr (defAuxSigs P b syn) ℓ n) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.ind η s ls ps is) =
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .ind η₀ s ls (fun p => unfoldDefAux P b syn bev (ps p))
        (fun i => unfoldDefAux P b syn bev (is i)) := rfl

private theorem unfoldDefAux.ctor {ι : IndSig}
      (η : Head (defAuxSigs P b syn) (.inductive ι))
      (s : Fin ι.nsorts)
      (c : Fin (ι.nctors s))
      (ls : Fin ι.nlevels → Level ℓ)
      (ps : Fin ι.nparams → Expr (defAuxSigs P b syn) ℓ n)
      (fds : Fin (ι.ctors s c).nfields → Expr (defAuxSigs P b syn) ℓ n)
      (rfs : Fin (ι.ctors s c).nrecFields → Expr (defAuxSigs P b syn) ℓ n) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.ctor η s c ls ps fds rfs) =
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .ctor η₀ s c ls (fun p => unfoldDefAux P b syn bev (ps p))
        (fun f => unfoldDefAux P b syn bev (fds f))
        (fun r => unfoldDefAux P b syn bev (rfs r)) := rfl

private theorem unfoldDefAux.recr {ι : IndSig}
      (η : Head (defAuxSigs P b syn) (.inductive ι))
      (s : ι.SortIdx)
      (ls : Fin ι.nlevels → Level ℓ)
      (l : Level ℓ)
      (ps : Fin ι.nparams → Expr (defAuxSigs P b syn) ℓ n)
      (ms : ι.SortIdx → Expr (defAuxSigs P b syn) ℓ n)
      (mins : (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) →
        Expr (defAuxSigs P b syn) ℓ n)
      (is : Fin (ι.allNindices s) → Expr (defAuxSigs P b syn) ℓ n)
      (maj : Expr (defAuxSigs P b syn) ℓ n) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.recr η s ls l ps ms mins is maj) =
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .recr η₀ s ls l (fun p => unfoldDefAux P b syn bev (ps p))
        (fun t => unfoldDefAux P b syn bev (ms t))
        (fun t c => unfoldDefAux P b syn bev (mins t c))
        (fun i => unfoldDefAux P b syn bev (is i))
        (unfoldDefAux P b syn bev maj) := rfl

private theorem unfoldDefAux.quot (η : Head (defAuxSigs P b syn) .quot) (l : Level ℓ)
      (α r : Expr (defAuxSigs P b syn) ℓ n) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.quot η l α r) =
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .quot η₀ l (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r) := rfl

private theorem unfoldDefAux.quotMk (η : Head (defAuxSigs P b syn) .quot) (l : Level ℓ)
      (α r a : Expr (defAuxSigs P b syn) ℓ n) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.quotMk η l α r a) =
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .quotMk η₀ l (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
        (unfoldDefAux P b syn bev a) := rfl

private theorem unfoldDefAux.quotLift (η : Head (defAuxSigs P b syn) .quot) (l₁ l₂ : Level ℓ)
      (α r β f h a : Expr (defAuxSigs P b syn) ℓ n) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.quotLift η l₁ l₂ α r β f h a) =
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .quotLift η₀ l₁ l₂ (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
        (unfoldDefAux P b syn bev β) (unfoldDefAux P b syn bev f)
        (unfoldDefAux P b syn bev h) (unfoldDefAux P b syn bev a) := rfl

private theorem unfoldDefAux.quotInd (η : Head (defAuxSigs P b syn) .quot) (l : Level ℓ)
      (α r β f a : Expr (defAuxSigs P b syn) ℓ n) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.quotInd η l α r β f a) =
      let η₀ := match classifyDefAuxHead syn.registry.length η with
        | .inl η₀ => η₀ | .inr ⟨_, h⟩ => nomatch h
      .quotInd η₀ l (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
        (unfoldDefAux P b syn bev β) (unfoldDefAux P b syn bev f)
        (unfoldDefAux P b syn bev a) := rfl

private theorem unfoldDefAux.app (f a : Expr (defAuxSigs P b syn) ℓ n) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.app f a) =
      .app (unfoldDefAux P b syn bev f) (unfoldDefAux P b syn bev a) := rfl

private theorem unfoldDefAux.lam (t : Expr (defAuxSigs P b syn) ℓ n) (body : Expr (defAuxSigs P b syn) ℓ (n + 1)) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.lam t body) =
      .lam (unfoldDefAux P b syn bev t) (unfoldDefAux P b syn bev body) := rfl

private theorem unfoldDefAux.forallE (t : Expr (defAuxSigs P b syn) ℓ n) (body : Expr (defAuxSigs P b syn) ℓ (n + 1)) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.forallE t body) =
      .forallE (unfoldDefAux P b syn bev t) (unfoldDefAux P b syn bev body) := rfl

private theorem unfoldDefAux.letE (t v : Expr (defAuxSigs P b syn) ℓ n) (body : Expr (defAuxSigs P b syn) ℓ (n + 1)) :
    unfoldDefAux P b syn bev (ℓ' := ℓ) (n := n) (.letE t v body) =
      .letE (unfoldDefAux P b syn bev t) (unfoldDefAux P b syn bev v) (unfoldDefAux P b syn bev body) := rfl

end

def unfoldDefAuxCtx (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)
    {ℓ' a' b' : Nat} : Ctx (defAuxSigs P b syn) ℓ' a' b' →
    Ctx (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' a' b'
  | .nil => .nil
  | .snoc Γ A => .snoc (unfoldDefAuxCtx P b syn bev Γ) (unfoldDefAux P b syn bev A)

theorem unfoldDefAux_pub_pre {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {ℓ' n : Nat}
    (e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' n) :
    unfoldDefAux P b syn bev
      (e.map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length)
        syn.universes.length syn.registry.length)) = e := by
  induction e with
  | var _ | sort _ => rfl
  | const η ls =>
    simp only [Expr.map.const, unfoldDefAux.const, classifyDefAuxHead_base]
  | ind η s ls ps is ihp ihi =>
    simp only [Expr.map.ind, unfoldDefAux.ind, classifyDefAuxHead_base]
    congr 1; exact funext ihp; exact funext ihi
  | ctor η s c ls ps fds rfs ihp ihf ihr =>
    simp only [Expr.map.ctor, unfoldDefAux.ctor, classifyDefAuxHead_base]
    congr 1; exact funext ihp; exact funext ihf; exact funext ihr
  | recr η s ls l ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
    simp only [Expr.map.recr, unfoldDefAux.recr, classifyDefAuxHead_base]
    congr 1
    · exact funext ihp
    · exact funext ihm
    · funext t c; exact ihmin t c
    · exact funext ihi
  | quot η l α r ihα ihr =>
    simp only [Expr.map.quot, unfoldDefAux.quot, classifyDefAuxHead_base, ihα, ihr]
  | quotMk η l α r a ihα ihr iha =>
    simp only [Expr.map.quotMk, unfoldDefAux.quotMk, classifyDefAuxHead_base, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r β f h a ihα ihr ihβ ihf ihh iha =>
    simp only [Expr.map.quotLift, unfoldDefAux.quotLift, classifyDefAuxHead_base,
      ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r β f a ihα ihr ihβ ihf iha =>
    simp only [Expr.map.quotInd, unfoldDefAux.quotInd, classifyDefAuxHead_base,
      ihα, ihr, ihβ, ihf, iha]
  | app _ _ ihf iha => simp only [Expr.map.app, unfoldDefAux.app, ihf, iha]
  | lam _ _ iht ihb => simp only [Expr.map.lam, unfoldDefAux.lam, iht, ihb]
  | forallE _ _ iht ihb => simp only [Expr.map.forallE, unfoldDefAux.forallE, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp only [Expr.map.letE, unfoldDefAux.letE, iht, ihv, ihb]

theorem unfoldDefAux_pub {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {ℓ' n : Nat}
    (e : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' n) :
    unfoldDefAux P b syn bev (e.map (pubToDefAux P b syn bev).sigs) = e := by
  rw [pubToDefAux_sigs]; exact unfoldDefAux_pub_pre e

private theorem unfoldDefAux_rename {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {ℓ' n m : Nat} (r : Ren n m) (e : Expr (defAuxSigs P b syn) ℓ' n) :
    unfoldDefAux P b syn bev (e.rename r) = (unfoldDefAux P b syn bev e).rename r := by
  induction e generalizing m with
  | var _ | sort _ => rfl
  | const η ls =>
    simp only [Expr.rename.const, unfoldDefAux.const]
    cases classifyDefAuxHead syn.registry.length η with
    | inl η₀ => rfl
    | inr p =>
      rcases p with ⟨a, h⟩
      simp only [Expr.wkClosed_rename]
  | ind η s ls ps is ihp ihi =>
    simp only [Expr.rename.ind, unfoldDefAux.ind]
    congr 1; exact funext fun p => ihp p r; exact funext fun i => ihi i r
  | ctor η s c ls ps fds rfs ihp ihf ihr =>
    simp only [Expr.rename.ctor, unfoldDefAux.ctor]
    congr 1
    · exact funext fun p => ihp p r
    · exact funext fun f => ihf f r
    · exact funext fun rf => ihr rf r
  | recr η s ls l ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
    simp only [Expr.rename.recr, unfoldDefAux.recr]
    congr 1
    · exact funext fun p => ihp p r
    · exact funext fun t => ihm t r
    · funext t c; exact ihmin t c r
    · exact funext fun i => ihi i r
    · exact ihmaj r
  | quot η l α r' ihα ihr =>
    simp only [Expr.rename.quot, unfoldDefAux.quot, ihα, ihr]
  | quotMk η l α r' a ihα ihr iha =>
    simp only [Expr.rename.quotMk, unfoldDefAux.quotMk, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r' β f h a ihα ihr ihβ ihf ihh iha =>
    simp only [Expr.rename.quotLift, unfoldDefAux.quotLift, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r' β f a ihα ihr ihβ ihf iha =>
    simp only [Expr.rename.quotInd, unfoldDefAux.quotInd, ihα, ihr, ihβ, ihf, iha]
  | app _ _ ihf iha => simp only [Expr.rename.app, unfoldDefAux.app, ihf, iha]
  | lam _ _ iht ihb => simp only [Expr.rename.lam, unfoldDefAux.lam, iht, ihb]
  | forallE _ _ iht ihb => simp only [Expr.rename.forallE, unfoldDefAux.forallE, iht, ihb]
  | letE _ _ _ iht ihv ihb => simp only [Expr.rename.letE, unfoldDefAux.letE, iht, ihv, ihb]

private theorem unfoldDefAux_wkFrom {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {ℓ' n : Nat} (k : Nat) (e : Expr (defAuxSigs P b syn) ℓ' n) :
    unfoldDefAux P b syn bev (e.wkFrom k) = (unfoldDefAux P b syn bev e).wkFrom k :=
  unfoldDefAux_rename (Ren.wkFrom k) e

private theorem unfoldDefAux_wk {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {ℓ' n : Nat} (e : Expr (defAuxSigs P b syn) ℓ' n) :
    unfoldDefAux P b syn bev e.wk = (unfoldDefAux P b syn bev e).wk :=
  unfoldDefAux_wkFrom n e

theorem unfoldDefAux_subst {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {ℓ' m n : Nat} (σ : Subst (defAuxSigs P b syn) ℓ' m n) (e : Expr (defAuxSigs P b syn) ℓ' m) :
    unfoldDefAux P b syn bev (e.subst σ) =
      (unfoldDefAux P b syn bev e).subst (fun v => unfoldDefAux P b syn bev (σ v)) := by
  induction e generalizing n with
  | var _ | sort _ => rfl
  | const η ls =>
    simp only [Expr.subst_const, unfoldDefAux.const]
    cases classifyDefAuxHead syn.registry.length η with
    | inl η₀ => rfl
    | inr p =>
      rcases p with ⟨a, h⟩
      simp only [Expr.wkClosed_subst]
  | ind η s ls ps is ihp ihi =>
    simp only [Expr.subst_ind, unfoldDefAux.ind]
    congr 1; exact funext fun p => ihp p σ; exact funext fun i => ihi i σ
  | ctor η s c ls ps fds rfs ihp ihf ihr =>
    simp only [Expr.subst_ctor, unfoldDefAux.ctor]
    congr 1
    · exact funext fun p => ihp p σ
    · exact funext fun f => ihf f σ
    · exact funext fun rf => ihr rf σ
  | recr η s ls l ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
    simp only [Expr.subst_recr, unfoldDefAux.recr]
    congr 1
    · exact funext fun p => ihp p σ
    · exact funext fun t => ihm t σ
    · funext t c; exact ihmin t c σ
    · exact funext fun i => ihi i σ
    · exact ihmaj σ
  | quot η l α r' ihα ihr =>
    simp only [Expr.subst_quot, unfoldDefAux.quot, ihα, ihr]
  | quotMk η l α r' a ihα ihr iha =>
    simp only [Expr.subst_quotMk, unfoldDefAux.quotMk, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r' β f h a ihα ihr ihβ ihf ihh iha =>
    simp only [Expr.subst_quotLift, unfoldDefAux.quotLift, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r' β f a ihα ihr ihβ ihf iha =>
    simp only [Expr.subst_quotInd, unfoldDefAux.quotInd, ihα, ihr, ihβ, ihf, iha]
  | app _ _ ihf iha => simp only [Expr.subst_app, unfoldDefAux.app, ihf, iha]
  | lam _ _ iht ihb =>
    simp only [Expr.subst_lam, unfoldDefAux.lam, iht, ihb]
    congr 1; congr 1; funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last, unfoldDefAux.var]
    | cast w => simp [Subst.lift_castSucc, unfoldDefAux_wk]
  | forallE _ _ iht ihb =>
    simp only [Expr.subst_forallE, unfoldDefAux.forallE, iht, ihb]
    congr 1; congr 1; funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last, unfoldDefAux.var]
    | cast w => simp [Subst.lift_castSucc, unfoldDefAux_wk]
  | letE _ _ _ iht ihv ihb =>
    simp only [Expr.subst_letE, unfoldDefAux.letE, iht, ihv, ihb]
    congr 1; congr 1; funext v
    cases v using Fin.lastCases with
    | last => simp [Subst.lift_last, unfoldDefAux.var]
    | cast w => simp [Subst.lift_castSucc, unfoldDefAux_wk]

private theorem unfoldDefAux_inst {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {ℓ' n : Nat} (body : Expr (defAuxSigs P b syn) ℓ' (n + 1)) (arg : Expr (defAuxSigs P b syn) ℓ' n) :
    unfoldDefAux P b syn bev (body.inst arg) =
      (unfoldDefAux P b syn bev body).inst (unfoldDefAux P b syn bev arg) := by
  simp only [Expr.inst, unfoldDefAux_subst]
  congr 1; funext v
  cases v using Fin.lastCases with
  | last => simp [Subst.extend_last]
  | cast w => simp [Subst.extend_castSucc, Subst.id, unfoldDefAux.var]

private theorem unfoldDefAux_apps {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {ℓ' n k : Nat} (f : Expr (defAuxSigs P b syn) ℓ' n) (xs : Fin k → Expr (defAuxSigs P b syn) ℓ' n) :
    unfoldDefAux P b syn bev (f.apps xs) =
      (unfoldDefAux P b syn bev f).apps (fun i => unfoldDefAux P b syn bev (xs i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Expr.apps, Fin.foldl_succ_last, unfoldDefAux.app]
    exact congrArg (fun g => Expr.app g _) (ih (fun i => xs i.castSucc))

private theorem unfoldDefAux_instL {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ₁ ℓ₂ n : Nat} (ls' : Param ℓ₁ → Level ℓ₂) (e : Expr (defAuxSigs P b syn) ℓ₁ n) :
    unfoldDefAux P b syn bev (e{ls'}) = (unfoldDefAux P b syn bev e){ls'} := by
  induction e with
  | var _ | sort _ => rfl
  | const η ls =>
    simp only [Expr.inst_const, unfoldDefAux.const]
    cases classifyDefAuxHead syn.registry.length η with
    | inl η₀ => simp [Expr.inst_const]
    | inr p =>
      rcases p with ⟨a, h⟩
      dsimp only
      rw [Expr.instL_wkClosed]
      have hinst := (restoreAxInst P b syn bev hlay).term_instL (Fin.natAdd b.types.length a)
        (fun j => ls (Fin.cast (by injection h; symm; assumption) j)) ls'
      dsimp only [restoreAxInst] at hinst
      exact congrArg (Expr.wkClosed (n := _)) hinst.symm
  | ind η s ls ps is ihp ihi =>
    simp only [Expr.inst_ind, unfoldDefAux.ind]
    congr 1
    · exact funext ihp
    · exact funext ihi
  | ctor η s c ls ps fds rfs ihp ihf ihr =>
    simp only [Expr.inst_ctor, unfoldDefAux.ctor]
    congr 1
    · exact funext ihp
    · exact funext ihf
    · exact funext ihr
  | recr η s ls l ps ms mins is maj ihp ihm ihmin ihi ihmaj =>
    simp only [Expr.inst_recr, unfoldDefAux.recr]
    congr 1
    · exact funext ihp
    · exact funext ihm
    · funext t c; exact ihmin t c
    · exact funext ihi
  | quot η l α r' ihα ihr => simp only [Expr.inst_quot, unfoldDefAux.quot, ihα, ihr]
  | quotMk η l α r' a ihα ihr iha => simp only [Expr.inst_quotMk, unfoldDefAux.quotMk, ihα, ihr, iha]
  | quotLift η l₁ l₂ α r' β f h a ihα ihr ihβ ihf ihh iha =>
    simp only [Expr.inst_quotLift, unfoldDefAux.quotLift, ihα, ihr, ihβ, ihf, ihh, iha]
  | quotInd η l α r' β f a ihα ihr ihβ ihf iha =>
    simp only [Expr.inst_quotInd, unfoldDefAux.quotInd, ihα, ihr, ihβ, ihf, iha]
  | app f a ihf iha =>
    change unfoldDefAux P b syn bev (.app (f{ls'}) (a{ls'})) =
      .app ((unfoldDefAux P b syn bev f){ls'}) ((unfoldDefAux P b syn bev a){ls'})
    simp only [unfoldDefAux.app, ihf, iha]
  | lam t body iht ihb =>
    change unfoldDefAux P b syn bev (.lam (t{ls'}) (body{ls'})) =
      .lam ((unfoldDefAux P b syn bev t){ls'}) ((unfoldDefAux P b syn bev body){ls'})
    simp only [unfoldDefAux.lam, iht, ihb]
  | forallE t body iht ihb =>
    change unfoldDefAux P b syn bev (.forallE (t{ls'}) (body{ls'})) =
      .forallE ((unfoldDefAux P b syn bev t){ls'}) ((unfoldDefAux P b syn bev body){ls'})
    simp only [unfoldDefAux.forallE, iht, ihb]
  | letE t v body iht ihv ihb =>
    change unfoldDefAux P b syn bev (.letE (t{ls'}) (v{ls'}) (body{ls'})) =
      .letE ((unfoldDefAux P b syn bev t){ls'}) ((unfoldDefAux P b syn bev v){ls'})
        ((unfoldDefAux P b syn bev body){ls'})
    simp only [unfoldDefAux.letE, iht, ihv, ihb]

private theorem unfoldDefAuxCtx_get {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {ℓ' n : Nat} (Γ : Ctx (defAuxSigs P b syn) ℓ' 0 n) (v : Var n) :
    (unfoldDefAuxCtx P b syn bev Γ).get v = unfoldDefAux P b syn bev (Γ.get v) := by
  induction Γ with
  | nil => exact v.elim0
  | snoc Γ A ih =>
    cases v using Fin.lastCases with
    | last => simp [unfoldDefAuxCtx, Ctx.get_last, unfoldDefAux_wk]
    | cast w => simp [unfoldDefAuxCtx, Ctx.get_castSucc, unfoldDefAux_wk, ih w]

theorem defAuxEnv_envWF {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    EnvWF (defAuxEnv P b syn bev) := by
  have hgo : ∀ (k : Nat) (hk : k ≤ syn.registry.length), EnvWF (defAuxEnvAux P b syn bev k hk) := by
    intro k
    induction k with
    | zero => intro _; exact bev.fe.pubEnv_envWF P.wf
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      let a : Fin syn.registry.length := ⟨k, hk⟩
      let preEnv := pubToDefAuxAux P b syn bev k (Nat.le_of_succ_le hk)
      have hpreSigs : preEnv.sigs =
          defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length k :=
        pubToDefAuxAux_sigs P b syn bev k (Nat.le_of_succ_le hk)
      have hvalPub := (restoreAxInst P b syn bev hlay).term_typed (Fin.natAdd b.types.length a) Level.param
      have hprePub := axEnvPrefix_sigs P.E
        (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
        b.types.length (Nat.le_refl _)
      rw [hprePub, Expr.instL_param] at hvalPub
      have hvalMap := Defeq.map preEnv hvalPub
      rw [hpreSigs] at hvalMap
      have htyPub : bev.fe.pubEnv[.nil] ⊢
          (bev.fe.teleTypes (Fin.natAdd b.types.length a)).map
            (famAxPrefix P.ζ syn.universes.length b.types.length) :
          .sort (bev.fe.uA (Fin.natAdd b.types.length a)) := by
        have hty0 := (bev.fe.A_conv (Fin.natAdd b.types.length a)).right
        let prePubEnv := axEnvPrefix P.E
          (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
          b.types.length (Nat.le_refl _)
        have hm := hty0.map prePubEnv
        rw [hprePub] at hm
        exact hm
      have htyMap := Defeq.map preEnv htyPub
      rw [hpreSigs] at htyMap
      exact EnvWF.snoc hprev (.def ⟨_, htyMap⟩ hvalMap)
  exact hgo syn.registry.length le_rfl

theorem defAuxEnv_defRowsRead {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn} :
    DefRowsRead (defAuxEnv P b syn bev) (defAuxRoles P b syn bev) P.rows := by
  intro r hr val hints hk hu hp
  obtain ⟨rc₀, hnd, ty₀, _, hco₀, _, _, _, hdenAll, hdefR⟩ := P.denotes.reads r hr
  obtain ⟨v₀, hvalR, _, hvalTy0, hdelta0⟩ := hdefR.1 val hints hk hu hp
  let hpre := baseToDefAux P b syn bev
  have hext := baseToDefAux_extends P b syn bev
  refine ⟨rc₀.map hpre.sigs, hnd, ty₀.map hpre.sigs, v₀.map hpre.sigs,
    hext.coord_mono r.name rc₀ hco₀, Reads.map hext hvalR, hvalTy0.map hpre, ?_, ?_⟩
  · let ls := List.replicate r.params.length (Level.zero : Level 0)
    have hlen : ls.length = r.params.length := List.length_replicate ..
    obtain ⟨t, ht, _⟩ := hdenAll ls hlen
    exact ⟨ls, _, hlen, Roles.denote_map hext ht⟩
  intro ℓ ls hlen t
  dsimp only
  intro hden
  obtain ⟨t₀, hden0, _⟩ := hdenAll ls hlen
  have hden1 := Roles.denote_map hext hden0
  rw [hden] at hden1; injection hden1 with htEq; subst htEq
  simpa only [Ctx.map, Tele.map, Expr.map_instL] using (hdelta0 ls hlen t₀ hden0).map hpre

private theorem unfoldDefAux_paramType {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) {ι' : IndSig}
    (η₀ : Head (famAxSigs P.ζ syn.universes.length b.types.length) (.inductive ι'))
    {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (defAuxSigs P b syn) ℓ n) (p : Fin ι'.nparams) :
    unfoldDefAux P b syn bev (((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.paramType ls ps p) =
      (bev.fe.pubEnv.get η₀).block.paramType ls (fun q => unfoldDefAux P b syn bev (ps q)) p := by
  have hget := defAuxEnv_get_base P b syn bev η₀
  have hblk : ((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block =
      (bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length) := by
    change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).block = _
    rw [hget]; cases bev.fe.pubEnv.get η₀; rfl
  rw [hblk]
  unfold Inductive.paramType
  simp only [Inductive.map, ctx_entry_map, unfoldDefAux_subst, unfoldDefAux_instL hlay, unfoldDefAux_pub_pre]

private theorem unfoldDefAux_allMotiveType {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ι' : IndSig}
    (η₀ : Head (famAxSigs P.ζ syn.universes.length b.types.length) (.inductive ι'))
    {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (defAuxSigs P b syn) ℓ n) (l : Level ℓ) (t : ι'.SortIdx) :
    unfoldDefAux P b syn bev ((defAuxEnv P b syn bev).allMotiveType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps l t) =
      bev.fe.pubEnv.allMotiveType η₀ ls (fun q => unfoldDefAux P b syn bev (ps q)) l t := by
  let hpre := pubToDefAux P b syn bev
  have h1 : (bev.fe.pubEnv.allMotiveType η₀ ls (fun p => .var p) l t).map hpre.sigs =
      (defAuxEnv P b syn bev).allMotiveType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls (fun p => .var p) l t := by
    have hm := Env.allMotiveType_map hpre η₀ ls (fun p => .var p) l t
    simpa only [Expr.map.var, hpre, pubToDefAux_sigs] using hm
  have hsubL : (defAuxEnv P b syn bev).allMotiveType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps l t =
      ((defAuxEnv P b syn bev).allMotiveType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls (fun p => .var p) l t).subst ps := by
    rw [Env.allMotiveType_subst]; rfl
  have hsubR : bev.fe.pubEnv.allMotiveType η₀ ls (fun q => unfoldDefAux P b syn bev (ps q)) l t =
      (bev.fe.pubEnv.allMotiveType η₀ ls (fun p => .var p) l t).subst
        (fun q => unfoldDefAux P b syn bev (ps q)) := by
    rw [Env.allMotiveType_subst]; rfl
  rw [hsubL, ← h1, unfoldDefAux_subst, unfoldDefAux_pub, hsubR]

private theorem unfoldDefAux_allCaseFnType {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ι' : IndSig}
    (η₀ : Head (famAxSigs P.ζ syn.universes.length b.types.length) (.inductive ι'))
    {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (defAuxSigs P b syn) ℓ n)
    (ms : ι'.SortIdx → Expr (defAuxSigs P b syn) ℓ n)
    (t : ι'.SortIdx) (c : Fin (ι'.allNctors t)) :
    unfoldDefAux P b syn bev ((defAuxEnv P b syn bev).allCaseFnType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps ms t c) =
      bev.fe.pubEnv.allCaseFnType η₀ ls
        (fun q => unfoldDefAux P b syn bev (ps q)) (fun u => unfoldDefAux P b syn bev (ms u)) t c := by
  let hpre := pubToDefAux P b syn bev
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ ι'.motivesEnd :=
    fun p => .var ⟨p.val, by dsimp [IndSig.motivesEnd]; omega⟩
  let msV {ζ : Sigs} : ι'.SortIdx → Expr ζ ℓ ι'.motivesEnd := fun u =>
    match u with
    | .inl s' => .var ⟨ι'.nparams + s'.val, by dsimp [IndSig.motivesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.nparams + ι'.nsorts + a'.val, by dsimp [IndSig.motivesEnd]; omega⟩
  let sub1 : Subst (defAuxSigs P b syn) ℓ ι'.motivesEnd n := fun v =>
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
  have h1 : (bev.fe.pubEnv.allCaseFnType η₀ ls psV msV t c).map hpre.sigs =
      (defAuxEnv P b syn bev).allCaseFnType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls psV msV t c := by
    have hm := Env.allCaseFnType_map hpre η₀ ls psV msV t c
    have hps : (fun p => (psV p).map hpre.sigs) = psV := funext fun _ => rfl
    have hms : (fun u => (msV u).map hpre.sigs) = msV := by funext u; cases u <;> rfl
    rw [hps, hms] at hm
    simpa only [hpre, pubToDefAux_sigs] using hm
  have hsubL : (defAuxEnv P b syn bev).allCaseFnType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps ms t c =
      ((defAuxEnv P b syn bev).allCaseFnType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls psV msV t c).subst sub1 := by
    rw [Env.allCaseFnType_subst, hpsSub, hmsSub]
  have hsubR : bev.fe.pubEnv.allCaseFnType η₀ ls
        (fun q => unfoldDefAux P b syn bev (ps q)) (fun u => unfoldDefAux P b syn bev (ms u)) t c =
      (bev.fe.pubEnv.allCaseFnType η₀ ls psV msV t c).subst
        (fun v => unfoldDefAux P b syn bev (sub1 v)) := by
    rw [Env.allCaseFnType_subst]
    congr 1
    · funext p; simp [psV, sub1, p.isLt]
    · funext u; cases u with
      | inl s' => simp [msV, sub1, show ¬ (ι'.nparams + s'.val < ι'.nparams) by omega,
          show ι'.nparams + s'.val < ι'.nparams + ι'.nsorts by omega]
      | inr a' => simp [msV, sub1, show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams) by omega,
          show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams + ι'.nsorts) by omega,
          show ι'.nparams + ι'.nsorts + a'.val - ι'.nparams - ι'.nsorts = a'.val by omega]
  rw [hsubL, ← h1, unfoldDefAux_subst, unfoldDefAux_pub, hsubR]

private theorem unfoldDefAux_allIndexType {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ι' : IndSig}
    (η₀ : Head (famAxSigs P.ζ syn.universes.length b.types.length) (.inductive ι'))
    {ℓ n : Nat} (ls : Fin ι'.nlevels → Level ℓ) (s : ι'.SortIdx)
    (ps : Fin ι'.nparams → Expr (defAuxSigs P b syn) ℓ n)
    (is : Fin (ι'.allNindices s) → Expr (defAuxSigs P b syn) ℓ n)
    (i : Fin (ι'.allNindices s)) :
    unfoldDefAux P b syn bev ((defAuxEnv P b syn bev).allIndexType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls s ps is i) =
      bev.fe.pubEnv.allIndexType η₀ ls s
        (fun q => unfoldDefAux P b syn bev (ps q)) (fun j => unfoldDefAux P b syn bev (is j)) i := by
  let hpre := pubToDefAux P b syn bev
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ (ι'.nparams + ι'.allNindices s) :=
    fun p => .var ⟨p.val, by omega⟩
  let isV {ζ : Sigs} : Fin (ι'.allNindices s) → Expr ζ ℓ (ι'.nparams + ι'.allNindices s) :=
    fun j => .var ⟨ι'.nparams + j.val, by omega⟩
  have h1 : (bev.fe.pubEnv.allIndexType η₀ ls s psV isV i).map hpre.sigs =
      (defAuxEnv P b syn bev).allIndexType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls s psV isV i := by
    have hm := Env.allIndexType_map hpre η₀ ls s psV isV i
    have hps : (fun p => (psV p).map hpre.sigs) = psV := funext fun _ => rfl
    have his : (fun j => (isV j).map hpre.sigs) = isV := funext fun _ => rfl
    rw [hps, his] at hm
    simpa only [hpre, pubToDefAux_sigs] using hm
  have hsubL : (defAuxEnv P b syn bev).allIndexType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls s ps is i =
      ((defAuxEnv P b syn bev).allIndexType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls s psV isV i).subst (Fin.append ps is) := by
    rw [Env.allIndexType_subst]; congr 1
    · funext p; exact (Fin.append_left ps is p).symm
    · funext j; exact (Fin.append_right ps is j).symm
  have hsubR : bev.fe.pubEnv.allIndexType η₀ ls s
        (fun q => unfoldDefAux P b syn bev (ps q)) (fun j => unfoldDefAux P b syn bev (is j)) i =
      (bev.fe.pubEnv.allIndexType η₀ ls s psV isV i).subst
        (fun v => unfoldDefAux P b syn bev (Fin.append ps is v)) := by
    rw [Env.allIndexType_subst]; congr 1
    · funext p; exact (congrArg (unfoldDefAux P b syn bev) (Fin.append_left ps is p)).symm
    · funext j; exact (congrArg (unfoldDefAux P b syn bev) (Fin.append_right ps is j)).symm
  rw [hsubL, ← h1, unfoldDefAux_subst, unfoldDefAux_pub, hsubR]

private theorem unfoldDefAux_recField_instantiatedType {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ι' : IndSig}
    (η₀ : Head (famAxSigs P.ζ syn.universes.length b.types.length) (.inductive ι'))
    {ℓ n : Nat} (s : Fin ι'.nsorts) (c : Fin (ι'.nctors s))
    (ls : Fin ι'.nlevels → Level ℓ)
    (ps : Fin ι'.nparams → Expr (defAuxSigs P b syn) ℓ n)
    (fds : Fin (ι'.ctors s c).nfields → Expr (defAuxSigs P b syn) ℓ n)
    (f : Fin (ι'.ctors s c).nrecFields) :
    unfoldDefAux P b syn bev
      (((((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).recursive f).instantiatedType
        ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps (Fin.append ps fds)) =
      ((((bev.fe.pubEnv.get η₀).block.ctors s c).recursive f).instantiatedType
        (bev.fe.pubEnv.get η₀).block η₀ ls
        (fun q => unfoldDefAux P b syn bev (ps q))
        (Fin.append (fun q => unfoldDefAux P b syn bev (ps q))
          (fun g => unfoldDefAux P b syn bev (fds g)))) := by
  have hget := defAuxEnv_get_base P b syn bev η₀
  have hblk : ((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block =
      (bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length) := by
    change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).block = _
    rw [hget]; cases bev.fe.pubEnv.get η₀; rfl
  have h1 : ((((bev.fe.pubEnv.get η₀).block.ctors s c).recursive f).instantiatedType
      (bev.fe.pubEnv.get η₀).block η₀ ls (fun p => .var ⟨p.val, by omega⟩)
      (fun v => .var v)).map (pubToDefAux P b syn bev).sigs =
    (((((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).recursive f).instantiatedType
      ((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)) := by
    rw [hblk, pubToDefAux_sigs]
    exact RecField.instantiatedType_map (((bev.fe.pubEnv.get η₀).block.ctors s c).recursive f)
      (bev.fe.pubEnv.get η₀).block (defAuxSigPre _ syn.universes.length syn.registry.length)
      η₀ ls (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
  have hsub1 : ((((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).recursive f).instantiatedType
      ((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps (Fin.append ps fds) =
    (((((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).recursive f).instantiatedType
      ((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append ps fds) := by
    rw [RecField.instantiatedType_subst]
    congr 1; funext p; exact (Fin.append_left ps fds p).symm
  have hsub2 : ((((bev.fe.pubEnv.get η₀).block.ctors s c).recursive f).instantiatedType
      (bev.fe.pubEnv.get η₀).block η₀ ls
      (fun q => unfoldDefAux P b syn bev (ps q))
      (Fin.append (fun q => unfoldDefAux P b syn bev (ps q))
        (fun g => unfoldDefAux P b syn bev (fds g)))) =
    ((((bev.fe.pubEnv.get η₀).block.ctors s c).recursive f).instantiatedType
      (bev.fe.pubEnv.get η₀).block η₀ ls
      (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst
      (Fin.append (fun q => unfoldDefAux P b syn bev (ps q))
        (fun g => unfoldDefAux P b syn bev (fds g))) := by
    rw [RecField.instantiatedType_subst]
    congr 1; funext p
    exact (Fin.append_left (fun q => unfoldDefAux P b syn bev (ps q))
      (fun g => unfoldDefAux P b syn bev (fds g)) p).symm
  rw [hsub1, ← h1, unfoldDefAux_subst, unfoldDefAux_pub, hsub2]
  congr 1; funext v; cases v using Fin.addCases <;> simp

private theorem unfoldDefAux_quotRelType {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn} {ℓ n : Nat} (α : Expr (defAuxSigs P b syn) ℓ n) :
    unfoldDefAux P b syn bev (Quot.relType α) = Quot.relType (unfoldDefAux P b syn bev α) := by
  simp [Quot.relType, unfoldDefAux.forallE, unfoldDefAux.sort, unfoldDefAux_wk]

private theorem unfoldDefAux_quotCompatType {P : Pred} {b : BlockDecl} {syn : BlockSyn b}
    {bev : BlockEv P b syn}
    (η₀ : Head (famAxSigs P.ζ syn.universes.length b.types.length) .quot)
    {ℓ n : Nat} (l₂ : Level ℓ)
    (α r β f : Expr (defAuxSigs P b syn) ℓ n) :
    unfoldDefAux P b syn bev (Quot.compatType ((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).eqHead l₂ α r β f) =
      Quot.compatType (bev.fe.pubEnv.get η₀).eqHead l₂
        (unfoldDefAux P b syn bev α) (unfoldDefAux P b syn bev r)
        (unfoldDefAux P b syn bev β) (unfoldDefAux P b syn bev f) := by
  have hget := defAuxEnv_get_base P b syn bev η₀
  have heqH : ((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).eqHead =
      (bev.fe.pubEnv.get η₀).eqHead.map (defAuxSigPre _ syn.universes.length syn.registry.length) := by
    change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).eqHead = _
    rw [hget]; cases bev.fe.pubEnv.get η₀; rfl
  rw [heqH]
  unfold Quot.compatType Quot.eqApp
  simp only [Expr.appList, List.foldl, unfoldDefAux.forallE, unfoldDefAux.ind, unfoldDefAux.app, unfoldDefAux.var, classifyDefAuxHead_base, unfoldDefAux_wk]
  congr 1; congr 1; congr 1; congr 1
  · funext p
    cases p using Fin.cases with
    | zero => simp [unfoldDefAux_wk]
    | succ q =>
      cases q using Fin.cases with
      | zero => simp [unfoldDefAux.app, unfoldDefAux.var, unfoldDefAux_wk]
      | succ u => exact u.elim0
  · funext i
    cases i using Fin.cases with
    | zero => simp [unfoldDefAux.app, unfoldDefAux.var, unfoldDefAux_wk]
    | succ u => exact u.elim0

open scoped Model.ProofParts

start_proof unfoldDefAux_defeq_parts {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ' n : Nat} {Γ : Ctx (defAuxSigs P b syn) ℓ' 0 n}
    {e₁ e₂ T : Expr (defAuxSigs P b syn) ℓ' n}
    (h : (defAuxEnv P b syn bev)[Γ] ⊢ e₁ ≡ e₂ : T) :
    bev.fe.pubEnv[unfoldDefAuxCtx P b syn bev Γ] ⊢
      unfoldDefAux P b syn bev e₁ ≡ unfoldDefAux P b syn bev e₂ :
      unfoldDefAux P b syn bev T := by
  induction h
  -- Each case below leaves its base head first in the goal list. The continuations
  -- handle constructors, recursors, primary iota and auxiliary iota in that order.
  case' auxIota n Γ ι' η a c ls u ps ms mins fds recFds hal _ _ _ _ _ _ _ _ _
      ihps ihms ihmins ihf ihr iht ihl ihra =>
    cases hc : classifyDefAuxHead syn.registry.length η
    case inr p => exact nomatch p.2
    clear * - hc hlay hal ihps ihms ihmins ihf ihr iht ihl ihra
  case' iota n Γ ι' η s c ls u ps ms mins fds recFds hal _ _ _ _ _ _ _ _ _
      ihps ihms ihmins ihf ihr iht ihl ihra =>
    cases hc : classifyDefAuxHead syn.registry.length η
    case inr p => exact nomatch p.2
    clear * - hc hlay hal ihps ihms ihmins ihf ihr iht ihl ihra
  case' recrDF n Γ ι' η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal _ _ _ _ _ _ _
      ihps ihms ihmins ihis ihmaj ihres =>
    cases hc : classifyDefAuxHead syn.registry.length η
    case inr p => exact nomatch p.2
    clear * - hc hlay hal ihps ihms ihmins ihis ihmaj ihres
  case' ctorDF n Γ ι' η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ _ _ _ _ _ _ _ ihps ihf ihr ihft ihrt iht =>
    cases hc : classifyDefAuxHead syn.registry.length η
    case inr p => exact nomatch p.2
    clear * - hc hlay ihps ihf ihr ihft ihrt iht
  case var n Γ v l _ ih =>
    rw [← unfoldDefAuxCtx_get Γ v] at ih ⊢
    exact .var ih
  case symm _ ih => exact .symm ih
  case trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  case sortDF => exact .sortDF
  case constDF n nl kind Γ η ls l _ _ iht =>
    cases hc : classifyDefAuxHead syn.registry.length η with
    | inl η₀ =>
      have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
      subst hη
      have hget := defAuxEnv_get_base P b syn bev η₀
      have hct : ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).constType =
          (bev.fe.pubEnv.get η₀).constType.map (pubToDefAux P b syn bev).sigs := by
        change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).constType = _
        rw [hget, pubToDefAux_sigs]; cases bev.fe.pubEnv.get η₀ <;> rfl
      have htyEq : unfoldDefAux P b syn bev (((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).constType{ls}.wkClosed (n := n)) =
          (bev.fe.pubEnv.get η₀).constType{ls}.wkClosed (n := n) := by
        rw [hct, Expr.wkClosed_eq_rename, unfoldDefAux_rename, unfoldDefAux_instL hlay,
          unfoldDefAux_pub, Expr.wkClosed_eq_rename]
      simp only [unfoldDefAux.const, hc]
      rw [htyEq] at iht ⊢
      exact .constDF iht
    | inr p =>
      rcases p with ⟨a, hsig⟩
      injection hsig with hkind hnl
      subst hkind; subst hnl
      have hη : η = defAuxHead P b syn a := classifyDefAuxHead_inr_eq syn.registry.length hc
      subst hη
      have hget := defAuxEnvAux_get_aux P b syn bev syn.registry.length le_rfl a
      have hct : ((defAuxEnv P b syn bev).get (defAuxHead P b syn a)).constType =
          ((bev.fe.teleTypes (Fin.natAdd b.types.length a)).map
            (famAxPrefix P.ζ syn.universes.length b.types.length)).map (pubToDefAux P b syn bev).sigs := by
        change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get
          (defAuxHeadAux _ syn.universes.length syn.registry.length a)).constType = _
        rw [hget, pubToDefAux_sigs]; rfl
      have htyEq : unfoldDefAux P b syn bev (((defAuxEnv P b syn bev).get
          (defAuxHead P b syn a)).constType{ls}.wkClosed (n := n)) =
          (((bev.fe.teleTypes (Fin.natAdd b.types.length a)).map
            (famAxPrefix P.ζ syn.universes.length b.types.length)){ls}).wkClosed (n := n) := by
        rw [hct, Expr.wkClosed_eq_rename, unfoldDefAux_rename, unfoldDefAux_instL hlay,
          unfoldDefAux_pub, Expr.wkClosed_eq_rename]
      simp only [unfoldDefAux.const, hc]
      rw [htyEq]
      have hval := (restoreAxInst P b syn bev hlay).term_typed (Fin.natAdd b.types.length a) ls
      rw [axEnvPrefix_sigs] at hval
      exact hval.wkClosed (Γ := unfoldDefAuxCtx P b syn bev Γ)
  case indDF n Γ ι' η s ls ps₁ ps₂ is₁ is₂ _ _ _ ihps ihis =>
    cases hc : classifyDefAuxHead syn.registry.length η with
    | inr p => exact nomatch p.2
    | inl η₀ =>
      have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
      subst hη
      have hget := defAuxEnv_get_base P b syn bev η₀
      have hblk : ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block =
          (bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length) := by
        change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).block = _
        rw [hget]; cases bev.fe.pubEnv.get η₀; rfl
      have hpt := unfoldDefAux_paramType (bev := bev) hlay η₀ ls ps₁
      have hit : ∀ i, unfoldDefAux P b syn bev (((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.indexType ls s ps₁ is₁ i) =
          (bev.fe.pubEnv.get η₀).block.indexType ls s
            (fun q => unfoldDefAux P b syn bev (ps₁ q)) (fun j => unfoldDefAux P b syn bev (is₁ j)) i := fun i => by
        rw [hblk]
        unfold Inductive.indexType
        simp only [Inductive.map, Ctx.proj_eq_entry, ctx_entry_map, unfoldDefAux_subst,
          unfoldDefAux_instL hlay, unfoldDefAux_pub_pre]
        congr 1; funext v
        cases v using Fin.addCases with
        | left q => simp [Fin.append_left]
        | right j => simp [Fin.append_right]
      simp only [unfoldDefAux.ind, classifyDefAuxHead_base]
      have hlv : ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.level =
          (bev.fe.pubEnv.get η₀).block.level := by rw [hblk]; rfl
      rw [hlv]
      exact .indDF (fun p => hpt p ▸ ihps p) (fun i => hit i ▸ ihis i)
  case appDF _ _ _ _ _ iht iht' ihf iha ihres =>
    simp only [unfoldDefAux_inst] at ihres ⊢
    exact .appDF iht iht' ihf iha ihres
  case lamDF _ _ _ _ _ iht iht' iht₂' ihe₁ ihe₂ =>
    exact .lamDF iht iht' iht₂' ihe₁ ihe₂
  case forallEDF _ _ _ iht ih₁ ih₂ =>
    exact .forallEDF iht ih₁ ih₂
  case defeqDF _ _ iht ihe =>
    exact .defeqDF iht ihe
  case beta _ _ _ _ _ _ iht iht' ihe' ihe ihte ihee =>
    simp only [unfoldDefAux_inst] at ihte ihee ⊢
    exact .beta iht iht' ihe' ihe ihte ihee
  case zeta _ _ _ _ iht ihv ihr ihe =>
    simp only [unfoldDefAux_inst] at ihe ⊢
    exact .zeta iht ihv ihr ihe
  case eta _ _ _ _ _ iht iht' ihtw ihew ihe =>
    simp only [unfoldDefAux.lam, unfoldDefAux.app, unfoldDefAux.var, unfoldDefAux.forallE, unfoldDefAux_wk, unfoldDefAux_wkFrom] at ihtw ihew ⊢
    exact .eta iht iht' ihtw ihew ihe
  case etaStruct n Γ ι' η s c ls ps is maj hs _ _ _ _ ihps ihmaj ihreb =>
    cases hc : classifyDefAuxHead syn.registry.length η with
    | inr p => exact nomatch p.2
    | inl η₀ =>
      have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
      subst hη
      have hget := defAuxEnv_get_base P b syn bev η₀
      have hblk : ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block =
          (bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length) := by
        change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).block = _
        rw [hget]; cases bev.fe.pubEnv.get η₀; rfl
      have hs0 : (bev.fe.pubEnv.get η₀).block.IsStructure s c := by
        rw [hblk] at hs
        exact ⟨hs.ctor_unique, hs.no_nested, hs.no_indices, hs.no_recursive, hs.projectable⟩
      have hpt := unfoldDefAux_paramType (bev := bev) hlay η₀ ls ps
      have hreb : unfoldDefAux P b syn bev
          (hs.rebuildTerm (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps maj) =
          hs0.rebuildTerm η₀ ls (fun q => unfoldDefAux P b syn bev (ps q))
            (unfoldDefAux P b syn bev maj) := by
        let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ' (ι'.nparams + 1) := fun p => .var ⟨p.val, by omega⟩
        let majV {ζ : Sigs} : Expr ζ ℓ' (ι'.nparams + 1) := .var (Fin.last ι'.nparams)
        have h1 : (hs0.rebuildTerm η₀ ls psV majV).map (pubToDefAux P b syn bev).sigs =
            hs.rebuildTerm (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls psV majV := by
          simp [hblk, pubToDefAux_sigs, psV, majV]
        have hsub1 : hs.rebuildTerm (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps maj =
            (hs.rebuildTerm (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls psV majV).subst
              (Subst.extend ps maj) := by
          rw [Inductive.IsStructure.rebuildTerm_subst]; congr 1
          · funext p; exact (Subst.extend_castSucc ps maj p).symm
          · simp [majV, Subst.extend_last]
        have hsub2 : hs0.rebuildTerm η₀ ls (fun q => unfoldDefAux P b syn bev (ps q))
              (unfoldDefAux P b syn bev maj) =
            (hs0.rebuildTerm η₀ ls psV majV).subst
              (fun v => unfoldDefAux P b syn bev (Subst.extend ps maj v)) := by
          rw [Inductive.IsStructure.rebuildTerm_subst]; congr 1
          · funext p; exact (congrArg (unfoldDefAux P b syn bev) (Subst.extend_castSucc ps maj p)).symm
          · simp [majV, Subst.extend_last]
        rw [hsub1, ← h1, unfoldDefAux_subst, unfoldDefAux_pub, hsub2]
      simp only [unfoldDefAux.ind, classifyDefAuxHead_base] at ihmaj ihreb ⊢
      rw [hreb] at ihreb ⊢
      exact .etaStruct hs0 (fun p => hpt p ▸ ihps p) ihmaj ihreb
  case proofIrrel _ _ _ ihp ih1 ih2 =>
    exact .proofIrrel ihp ih1 ih2
  case delta n nl Γ η ls l _ _ _ iht ihv =>
    cases hc : classifyDefAuxHead syn.registry.length η with
    | inl η₀ =>
      have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
      subst hη
      have hget := defAuxEnv_get_base P b syn bev η₀
      have hct : ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).constType =
          (bev.fe.pubEnv.get η₀).constType.map (pubToDefAux P b syn bev).sigs := by
        change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).constType = _
        rw [hget, pubToDefAux_sigs]; cases bev.fe.pubEnv.get η₀; rfl
      have hval : ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).defValue =
          (bev.fe.pubEnv.get η₀).defValue.map (pubToDefAux P b syn bev).sigs := by
        change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).defValue = _
        rw [hget, pubToDefAux_sigs]; cases bev.fe.pubEnv.get η₀; rfl
      have htyEq : unfoldDefAux P b syn bev (((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).constType{ls}.wkClosed (n := n)) =
          (bev.fe.pubEnv.get η₀).constType{ls}.wkClosed (n := n) := by
        rw [hct, Expr.wkClosed_eq_rename, unfoldDefAux_rename, unfoldDefAux_instL hlay,
          unfoldDefAux_pub, Expr.wkClosed_eq_rename]
      have hvEq : unfoldDefAux P b syn bev (((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).defValue{ls}.wkClosed (n := n)) =
          (bev.fe.pubEnv.get η₀).defValue{ls}.wkClosed (n := n) := by
        rw [hval, Expr.wkClosed_eq_rename, unfoldDefAux_rename, unfoldDefAux_instL hlay,
          unfoldDefAux_pub, Expr.wkClosed_eq_rename]
      simp only [unfoldDefAux.const, hc]
      rw [htyEq] at iht ihv ⊢
      rw [hvEq] at ihv ⊢
      exact .delta iht ihv
    | inr p =>
      rcases p with ⟨a, hsig⟩
      injection hsig with _ hnl
      subst hnl
      have hη : η = defAuxHead P b syn a := classifyDefAuxHead_inr_eq syn.registry.length hc
      subst hη
      have hget := defAuxEnvAux_get_aux P b syn bev syn.registry.length le_rfl a
      have hval : ((defAuxEnv P b syn bev).get (defAuxHead P b syn a)).defValue =
          (restoreTerm P b syn bev (Fin.natAdd b.types.length a) Level.param).map
            (pubToDefAux P b syn bev).sigs := by
        change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get
          (defAuxHeadAux _ syn.universes.length syn.registry.length a)).defValue = _
        rw [hget, pubToDefAux_sigs]; rfl
      have hvEq : unfoldDefAux P b syn bev (((defAuxEnv P b syn bev).get
          (defAuxHead P b syn a)).defValue{ls}.wkClosed (n := n)) =
          (restoreTerm P b syn bev (Fin.natAdd b.types.length a) ls).wkClosed (n := n) := by
        rw [hval, Expr.wkClosed_eq_rename, unfoldDefAux_rename, unfoldDefAux_instL hlay,
          unfoldDefAux_pub, ← Expr.wkClosed_eq_rename]
        have hinst := (restoreAxInst P b syn bev hlay).term_instL (Fin.natAdd b.types.length a) Level.param ls
        dsimp only [restoreAxInst] at hinst
        have hlsEq : (fun i => (Level.param i){ls}) = ls := funext fun _ => rfl
        rw [hlsEq] at hinst
        exact congrArg (Expr.wkClosed (n := n)) hinst
      simp only [unfoldDefAux.const, hc]
      rw [hvEq] at ihv ⊢
      exact ihv
  case quotDF n Γ η l α₁ α₂ r₁ r₂ _ _ _ ihα ihr =>
    cases hc : classifyDefAuxHead syn.registry.length η with
    | inr p => exact nomatch p.2
    | inl η₀ =>
      have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
      subst hη
      simp only [unfoldDefAux.quot, unfoldDefAux.sort, classifyDefAuxHead_base]
      exact .quotDF ihα (unfoldDefAux_quotRelType α₁ ▸ ihr)
  case quotMkDF n Γ η l α₁ α₂ r₁ r₂ a₁ a₂ _ _ _ _ ihα ihr iha =>
    cases hc : classifyDefAuxHead syn.registry.length η with
    | inr p => exact nomatch p.2
    | inl η₀ =>
      have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
      subst hη
      simp only [unfoldDefAux.quotMk, unfoldDefAux.quot, classifyDefAuxHead_base]
      exact .quotMkDF ihα (unfoldDefAux_quotRelType α₁ ▸ ihr) iha
  case quotLiftDF n Γ η l₁ l₂ α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ h₁ h₂ a₁ a₂ _ _ _ _ _ _ _
      ihα ihr ihβ ihf ihh iha =>
    cases hc : classifyDefAuxHead syn.registry.length η with
    | inr p => exact nomatch p.2
    | inl η₀ =>
      have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
      subst hη
      simp only [unfoldDefAux.quotLift, unfoldDefAux.quot, unfoldDefAux.forallE, classifyDefAuxHead_base, unfoldDefAux_wk] at ihf iha ⊢
      exact .quotLiftDF ihα (unfoldDefAux_quotRelType α₁ ▸ ihr) ihβ ihf
        (unfoldDefAux_quotCompatType η₀ l₂ α₁ r₁ β₁ f₁ ▸ ihh) iha
  case quotIndDF n Γ η l α₁ α₂ r₁ r₂ β₁ β₂ f₁ f₂ a₁ a₂ _ _ _ _ _ _ _
      ihα ihr ihβ ihf iha ihres =>
    cases hc : classifyDefAuxHead syn.registry.length η with
    | inr p => exact nomatch p.2
    | inl η₀ =>
      have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
      subst hη
      have hmot : unfoldDefAux P b syn bev
          (Quot.motiveType (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) l α₁ r₁) =
          Quot.motiveType η₀ l (unfoldDefAux P b syn bev α₁) (unfoldDefAux P b syn bev r₁) := by
        simp [Quot.motiveType, unfoldDefAux.forallE, unfoldDefAux.quot, unfoldDefAux.sort, classifyDefAuxHead_base]
      have hmin : unfoldDefAux P b syn bev
          (Quot.minorType (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) l α₁ r₁ β₁) =
          Quot.minorType η₀ l (unfoldDefAux P b syn bev α₁) (unfoldDefAux P b syn bev r₁)
            (unfoldDefAux P b syn bev β₁) := by
        simp [Quot.minorType, unfoldDefAux.forallE, unfoldDefAux.app, unfoldDefAux.quotMk, unfoldDefAux.var, classifyDefAuxHead_base, unfoldDefAux_wk]
      simp only [unfoldDefAux.quotInd, unfoldDefAux.quot, unfoldDefAux.app, classifyDefAuxHead_base] at iha ihres ⊢
      exact .quotIndDF ihα (unfoldDefAux_quotRelType α₁ ▸ ihr) (hmot ▸ ihβ) (hmin ▸ ihf)
        iha ihres
  case quotIota n Γ η l₁ l₂ α r β f h a _ _ _ _ _ _ _ _ _
      ihα ihr ihβ ihf ihh iha ihl ihra =>
    cases hc : classifyDefAuxHead syn.registry.length η with
    | inr p => exact nomatch p.2
    | inl η₀ =>
      have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
      subst hη
      simp only [unfoldDefAux.quotLift, unfoldDefAux.quotMk, unfoldDefAux.app, unfoldDefAux.forallE, classifyDefAuxHead_base, unfoldDefAux_wk] at ihf ihl ihra ⊢
      exact .quotIota ihα (unfoldDefAux_quotRelType α ▸ ihr) ihβ ihf
        (unfoldDefAux_quotCompatType η₀ l₂ α r β f ▸ ihh) iha ihl ihra

resume_proof unfoldDefAux_defeq_parts := by
  rename_i η₀
  have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
  subst hη
  have hget := defAuxEnv_get_base P b syn bev η₀
  have hblk : ((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block =
      (bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length) := by
    change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).block = _
    rw [hget]; cases bev.fe.pubEnv.get η₀; rfl
  have hpt := unfoldDefAux_paramType (bev := bev) hlay η₀ ls ps₁
  have hord : ∀ f, unfoldDefAux P b syn bev
      (((((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps₁ fun previous : Fin f.val => fds₁ (previous.castLE f.isLt.le))) =
      ((((bev.fe.pubEnv.get η₀).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append (fun q => unfoldDefAux P b syn bev (ps₁ q)) fun previous : Fin f.val =>
          unfoldDefAux P b syn bev (fds₁ (previous.castLE f.isLt.le)))) := fun f => by
    rw [hblk]
    simp only [Inductive.map, Ctor.map, Field.map, unfoldDefAux_subst,
      unfoldDefAux_instL hlay, unfoldDefAux_pub_pre]
    congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  have hrecT := unfoldDefAux_recField_instantiatedType (bev := bev) η₀ s c ls ps₁ fds₁
  have hofe : ∀ (ps : Fin ι'.nparams → Expr (defAuxSigs P b syn) ℓ' n)
      (fds : Fin (ι'.ctors s c).nfields → Expr (defAuxSigs P b syn) ℓ' n) f,
      unfoldDefAux P b syn bev
      ((((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).ordinaryFieldExpr ls ps fds f) =
      (((bev.fe.pubEnv.get η₀).block.ctors s c).ordinaryFieldExpr ls
        (fun q => unfoldDefAux P b syn bev (ps q)) (fun g => unfoldDefAux P b syn bev (fds g)) f) := fun ps fds f => by
    rw [hblk]
    simp only [Ctor.ordinaryFieldExpr, Inductive.map, Ctor.map, Field.map,
      unfoldDefAux_subst, unfoldDefAux_instL hlay, unfoldDefAux_pub_pre]
    congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  have hrfe : ∀ (ps : Fin ι'.nparams → Expr (defAuxSigs P b syn) ℓ' n)
      (fds : Fin (ι'.ctors s c).nfields → Expr (defAuxSigs P b syn) ℓ' n) f,
      unfoldDefAux P b syn bev
      ((((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).recursiveFieldExpr
        ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps fds f) =
      (((bev.fe.pubEnv.get η₀).block.ctors s c).recursiveFieldExpr
        (bev.fe.pubEnv.get η₀).block η₀ ls
        (fun q => unfoldDefAux P b syn bev (ps q)) (fun g => unfoldDefAux P b syn bev (fds g)) f) := fun ps fds f =>
    unfoldDefAux_recField_instantiatedType (bev := bev) η₀ s c ls ps fds f
  have hti : ∀ (ps : Fin ι'.nparams → Expr (defAuxSigs P b syn) ℓ' n)
      (fds : Fin (ι'.ctors s c).nfields → Expr (defAuxSigs P b syn) ℓ' n) i,
      unfoldDefAux P b syn bev
      ((((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).targetIndex ls ps fds i) =
      (((bev.fe.pubEnv.get η₀).block.ctors s c).targetIndex ls
        (fun q => unfoldDefAux P b syn bev (ps q)) (fun g => unfoldDefAux P b syn bev (fds g)) i) := fun ps fds i => by
    rw [hblk]
    simp only [Ctor.targetIndex, Inductive.map, Ctor.map,
      unfoldDefAux_subst, unfoldDefAux_instL hlay, unfoldDefAux_pub_pre]
    congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  simp only [unfoldDefAux.ctor, unfoldDefAux.ind, classifyDefAuxHead_base] at iht ⊢
  have hlv : ((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.level =
      (bev.fe.pubEnv.get η₀).block.level := by rw [hblk]; rfl
  have hti1 : (fun i => unfoldDefAux P b syn bev
      ((((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).targetIndex ls ps₁ fds₁ i)) =
      (((bev.fe.pubEnv.get η₀).block.ctors s c).targetIndex ls
        (fun q => unfoldDefAux P b syn bev (ps₁ q)) (fun g => unfoldDefAux P b syn bev (fds₁ g))) :=
    funext (hti ps₁ fds₁)
  have hti2 : (fun i => unfoldDefAux P b syn bev
      ((((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).targetIndex ls ps₂ fds₂ i)) =
      (((bev.fe.pubEnv.get η₀).block.ctors s c).targetIndex ls
        (fun q => unfoldDefAux P b syn bev (ps₂ q)) (fun g => unfoldDefAux P b syn bev (fds₂ g))) :=
    funext (hti ps₂ fds₂)
  rw [hti1]
  exact .ctorDF
    (fun p => hpt p ▸ ihps p)
    (fun f => hord f ▸ ihf f)
    (fun f => hrecT f ▸ ihr f)
    (fun f => by simpa only [unfoldDefAux.sort, hofe] using ihft f)
    (fun f => by simpa only [unfoldDefAux.sort, hrfe] using ihrt f)
    (by rwa [hti1, hti2, hlv] at iht)

resume_proof unfoldDefAux_defeq_parts := by
  rename_i η₀
  have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
  subst hη
  have hget := defAuxEnv_get_base P b syn bev η₀
  have hblk : ((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block =
      (bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length) := by
    change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).block = _
    rw [hget]; cases bev.fe.pubEnv.get η₀; rfl
  have hal' : (bev.fe.pubEnv.get η₀).block.RecAllowed ls l := by
    rw [hblk, Inductive.recAllowed_map] at hal; exact hal
  have hpt := unfoldDefAux_paramType (bev := bev) hlay η₀ ls ps₁
  have hmot := unfoldDefAux_allMotiveType (bev := bev) η₀ ls ps₁ l
  have hcase := unfoldDefAux_allCaseFnType (bev := bev) η₀ ls ps₁ ms₁
  have hidx := unfoldDefAux_allIndexType (bev := bev) η₀ ls s ps₁ is₁
  have hsortT : unfoldDefAux P b syn bev
      (((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.sortType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) s ls ps₁ is₁) =
      (bev.fe.pubEnv.get η₀).block.sortType η₀ s ls
        (fun q => unfoldDefAux P b syn bev (ps₁ q)) (fun j => unfoldDefAux P b syn bev (is₁ j)) := by
    cases s with
    | inl s₀ => simp [Inductive.sortType, unfoldDefAux.ind, classifyDefAuxHead_base]
    | inr a₀ =>
      let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ' (ι'.nparams + ι'.auxNindices a₀) :=
        fun p => .var ⟨p.val, by omega⟩
      let isV {ζ : Sigs} : Fin (ι'.auxNindices a₀) → Expr ζ ℓ' (ι'.nparams + ι'.auxNindices a₀) :=
        fun j => .var ⟨ι'.nparams + j.val, by omega⟩
      have h1 : ((bev.fe.pubEnv.get η₀).block.sortType η₀ (.inr a₀) ls psV isV).map (pubToDefAux P b syn bev).sigs =
          ((defAuxEnv P b syn bev).get
            (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.sortType
            (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) (.inr a₀) ls psV isV := by
        rw [hblk, pubToDefAux_sigs]
        exact Inductive.sortType_map (bev.fe.pubEnv.get η₀).block
          (defAuxSigPre _ syn.universes.length syn.registry.length) ls psV η₀ (.inr a₀) isV
      have hsubL : ((defAuxEnv P b syn bev).get
            (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.sortType
            (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) (.inr a₀) ls ps₁ is₁ =
          (((defAuxEnv P b syn bev).get
            (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.sortType
            (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) (.inr a₀) ls psV isV).subst
            (Fin.append ps₁ is₁) := by
        rw [Inductive.sortType_subst]; congr 1
        · funext p; exact (Fin.append_left ps₁ is₁ p).symm
        · funext j; exact (Fin.append_right ps₁ is₁ j).symm
      have hsubR : (bev.fe.pubEnv.get η₀).block.sortType η₀ (.inr a₀) ls
            (fun q => unfoldDefAux P b syn bev (ps₁ q)) (fun j => unfoldDefAux P b syn bev (is₁ j)) =
          ((bev.fe.pubEnv.get η₀).block.sortType η₀ (.inr a₀) ls psV isV).subst
            (fun v => unfoldDefAux P b syn bev (Fin.append ps₁ is₁ v)) := by
        rw [Inductive.sortType_subst]; congr 1
        · funext p; exact (congrArg (unfoldDefAux P b syn bev) (Fin.append_left ps₁ is₁ p)).symm
        · funext j; exact (congrArg (unfoldDefAux P b syn bev) (Fin.append_right ps₁ is₁ j)).symm
      rw [hsubL, ← h1, unfoldDefAux_subst, unfoldDefAux_pub, hsubR]
  have hmres : ∀ (ms : Expr (defAuxSigs P b syn) ℓ' n)
      (is : Fin (ι'.allNindices s) → Expr (defAuxSigs P b syn) ℓ' n)
      (maj : Expr (defAuxSigs P b syn) ℓ' n),
      unfoldDefAux P b syn bev (Inductive.motiveResult ms is maj) =
      Inductive.motiveResult (unfoldDefAux P b syn bev ms)
        (fun j => unfoldDefAux P b syn bev (is j)) (unfoldDefAux P b syn bev maj) := fun ms is maj => by
    unfold Inductive.motiveResult
    simp only [unfoldDefAux.app, unfoldDefAux_apps]
  simp only [unfoldDefAux.recr, classifyDefAuxHead_base, hmres] at ihres ⊢
  exact .recrDF hal'
    (fun p => hpt p ▸ ihps p)
    (fun t => hmot t ▸ ihms t)
    (fun t c => hcase t c ▸ ihmins t c)
    (fun i => hidx i ▸ ihis i)
    (hsortT ▸ ihmaj)
    ihres

resume_proof unfoldDefAux_defeq_parts := by
  rename_i η₀
  have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
  subst hη
  have hget := defAuxEnv_get_base P b syn bev η₀
  have hblk : ((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block =
      (bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length) := by
    change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).block = _
    rw [hget]; cases bev.fe.pubEnv.get η₀; rfl
  have hal' : (bev.fe.pubEnv.get η₀).block.RecAllowed ls u := by
    rw [hblk, Inductive.recAllowed_map] at hal; exact hal
  have hpt := unfoldDefAux_paramType (bev := bev) hlay η₀ ls ps
  have hmot := unfoldDefAux_allMotiveType (bev := bev) η₀ ls ps u
  have hcase := unfoldDefAux_allCaseFnType (bev := bev) η₀ ls ps ms
  have hord : ∀ f, unfoldDefAux P b syn bev
      (((((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append ps fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) =
      ((((bev.fe.pubEnv.get η₀).block.ctors s c).ordinary f).type{ls}.subst
        (Fin.append (fun q => unfoldDefAux P b syn bev (ps q)) fun previous : Fin f.val =>
          unfoldDefAux P b syn bev (fds (previous.castLE f.isLt.le)))) := fun f => by
    rw [hblk]
    simp only [Inductive.map, Ctor.map, Field.map, unfoldDefAux_subst,
      unfoldDefAux_instL hlay, unfoldDefAux_pub_pre]
    congr 1; funext v; cases v using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  have hrecT := unfoldDefAux_recField_instantiatedType (bev := bev) η₀ s c ls ps fds
  let mTot := ι'.casesEnd + (ι'.ctors s c).nfields + (ι'.ctors s c).nrecFields
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ' mTot :=
    fun p => .var ⟨p.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let msV {ζ : Sigs} : ι'.SortIdx → Expr ζ ℓ' mTot := fun w =>
    match w with
    | .inl s' => .var ⟨ι'.nparams + s'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.nparams + ι'.nsorts + a'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let minsV {ζ : Sigs} : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr ζ ℓ' mTot := fun t c₁ =>
    match t with
    | .inl s' => .var ⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val, by
        have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt
        dsimp [mTot, IndSig.casesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val, by
        have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt
        dsimp [mTot, IndSig.casesEnd]; omega⟩
  let subIota : Subst (defAuxSigs P b syn) ℓ' mTot n := fun v =>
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
  have hpsS : (fun p => (psV p).subst subIota) = ps := by funext p; simp [psV, subIota, p.isLt]
  have hmsS : (fun w => (msV w).subst subIota) = ms := by
    funext w; cases w with
    | inl s' => simp [msV, subIota, show ¬ (ι'.nparams + s'.val < ι'.nparams) by omega,
        show ι'.nparams + s'.val < ι'.nparams + ι'.nsorts by omega]
    | inr a' => simp [msV, subIota, show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams) by omega,
        show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams + ι'.nsorts) by omega,
        show ι'.nparams + ι'.nsorts + a'.val < ι'.motivesEnd by dsimp [IndSig.motivesEnd]; omega,
        show ι'.nparams + ι'.nsorts + a'.val - ι'.nparams - ι'.nsorts = a'.val by omega]
  have hminsS : (fun t c₁ => (minsV t c₁).subst subIota) = mins := by
    funext t c₁; cases t with
    | inl s' =>
      simp only [minsV, Expr.subst_var, subIota]
      have hlt1 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt2 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt3 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.motivesEnd) := by omega
      have hlt4 : ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.casesEnd := by
        have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
      have hlt5 : ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val - ι'.motivesEnd < Fin.sum ι'.nctors := by
        have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt; omega
      simp only [hlt1, hlt2, hlt3, hlt4, hlt5, ↓reduceDIte]
      have hdec : Fin.decodeSigma ι'.nctors
          ⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val - ι'.motivesEnd, hlt5⟩ = ⟨s', c₁⟩ := by
        have : (⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val - ι'.motivesEnd, hlt5⟩ :
            Fin (Fin.sum ι'.nctors)) = Fin.encodeSigma ι'.nctors ⟨s', c₁⟩ := Fin.ext (by dsimp only; omega)
        rw [this, Fin.decodeSigma_encodeSigma]
      rw [hdec]
    | inr a' =>
      simp only [minsV, Expr.subst_var, subIota]
      have hlt1 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt2 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt3 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.motivesEnd) := by omega
      have hlt4 : ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.casesEnd := by
        have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
      have hlt5 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd < Fin.sum ι'.nctors) := by omega
      simp only [hlt1, hlt2, hlt3, hlt4, hlt5, ↓reduceDIte]
      have hdec : Fin.decodeSigma ι'.auxNctors
          ⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd - Fin.sum ι'.nctors,
            by have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt; omega⟩ = ⟨a', c₁⟩ := by
        have : (⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd - Fin.sum ι'.nctors,
            by have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt; omega⟩ :
            Fin (Fin.sum ι'.auxNctors)) = Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩ := Fin.ext (by dsimp only; omega)
        rw [this, Fin.decodeSigma_encodeSigma]
      rw [hdec]
  clear * - hblk hal' hpt hmot hcase ihps ihms ihmins ihf ihr iht ihl ihra hpsS hmsS hminsS hord hrecT

resume_proof unfoldDefAux_defeq_parts := by
  let fdsV {ζ : Sigs} : Fin (ι'.ctors s c).nfields → Expr ζ ℓ' mTot :=
    fun f => .var ⟨ι'.casesEnd + f.val, by dsimp [mTot]; omega⟩
  let recFdsV {ζ : Sigs} : Fin (ι'.ctors s c).nrecFields → Expr ζ ℓ' mTot :=
    fun r => .var ⟨ι'.casesEnd + (ι'.ctors s c).nfields + r.val, by dsimp [mTot]; omega⟩
  have hfdsS : (fun f => (fdsV f).subst subIota) = fds := by
    funext f
    simp [fdsV, subIota, show ¬ (ι'.casesEnd + f.val < ι'.nparams) by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega,
      show ¬ (ι'.casesEnd + f.val < ι'.nparams + ι'.nsorts) by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega,
      show ¬ (ι'.casesEnd + f.val < ι'.motivesEnd) by dsimp [IndSig.casesEnd]; omega,
      show ¬ (ι'.casesEnd + f.val < ι'.casesEnd) by omega,
      show ι'.casesEnd + f.val < ι'.casesEnd + (ι'.ctors s c).nfields by omega]
  have hrecFdsS : (fun r => (recFdsV r).subst subIota) = recFds := by
    funext r
    simp [recFdsV, subIota, show ¬ (ι'.casesEnd + (ι'.ctors s c).nfields + r.val < ι'.nparams) by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega,
      show ¬ (ι'.casesEnd + (ι'.ctors s c).nfields + r.val < ι'.nparams + ι'.nsorts) by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega,
      show ¬ (ι'.casesEnd + (ι'.ctors s c).nfields + r.val < ι'.motivesEnd) by dsimp [IndSig.casesEnd]; omega,
      show ¬ (ι'.casesEnd + (ι'.ctors s c).nfields + r.val < ι'.casesEnd) by omega,
      show ¬ (ι'.casesEnd + (ι'.ctors s c).nfields + r.val < ι'.casesEnd + (ι'.ctors s c).nfields) by omega,
      show ι'.casesEnd + (ι'.ctors s c).nfields + r.val - ι'.casesEnd - (ι'.ctors s c).nfields = r.val by omega]

  let subIota' : Subst (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' mTot n :=
    fun v => unfoldDefAux P b syn bev (subIota v)
  have hpsS' : (fun p => (psV p).subst subIota') = fun p => unfoldDefAux P b syn bev (ps p) := by
    funext p; exact congrArg (unfoldDefAux P b syn bev) (congrFun hpsS p)
  have hmsS' : (fun w => (msV w).subst subIota') = fun w => unfoldDefAux P b syn bev (ms w) := by
    funext w; cases w with
    | inl s' => exact congrArg (unfoldDefAux P b syn bev) (congrFun hmsS (.inl s'))
    | inr a' => exact congrArg (unfoldDefAux P b syn bev) (congrFun hmsS (.inr a'))
  have hminsS' : (fun t c₁ => (minsV t c₁).subst subIota') = fun t c₁ => unfoldDefAux P b syn bev (mins t c₁) := by
    funext t c₁; cases t <;> exact congrArg (unfoldDefAux P b syn bev) (congrFun (congrFun hminsS _) c₁)
  have hfdsS' : (fun f => (fdsV f).subst subIota') = fun f => unfoldDefAux P b syn bev (fds f) := by
    funext f; exact congrArg (unfoldDefAux P b syn bev) (congrFun hfdsS f)
  have hrecFdsS' : (fun r => (recFdsV r).subst subIota') = fun r => unfoldDefAux P b syn bev (recFds r) := by
    funext r; exact congrArg (unfoldDefAux P b syn bev) (congrFun hrecFdsS r)
  have hpsM1 : (fun p => (psV p).map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length)) = psV := funext fun _ => rfl
  have hmsM1 : (fun w => (msV w).map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length)) = msV := by funext w; cases w <;> rfl
  have hminsM1 : (fun t c₁ => (minsV t c₁).map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length)) = minsV := by funext t c₁; cases t <;> rfl
  have hfdsM1 : (fun f => (fdsV f).map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length)) = fdsV := funext fun _ => rfl
  have hrecFdsM1 : (fun r => (recFdsV r).map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length)) = recFdsV := funext fun _ => rfl
  have hiotaT : unfoldDefAux P b syn bev
      (((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.iotaType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps ms s c fds recFds) =
      (bev.fe.pubEnv.get η₀).block.iotaType η₀ ls
        (fun p => unfoldDefAux P b syn bev (ps p)) (fun w => unfoldDefAux P b syn bev (ms w)) s c
        (fun f => unfoldDefAux P b syn bev (fds f)) (fun r => unfoldDefAux P b syn bev (recFds r)) := by
    have h1 : ((bev.fe.pubEnv.get η₀).block.iotaType η₀ ls psV msV s c fdsV recFdsV).map (pubToDefAux P b syn bev).sigs =
        ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.iotaType
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls psV msV s c fdsV recFdsV := by
      rw [hblk, pubToDefAux_sigs]
      have hm := Inductive.iotaType_map (bev.fe.pubEnv.get η₀).block
        (defAuxSigPre _ syn.universes.length syn.registry.length) η₀ ls psV msV s c fdsV recFdsV
      rw [hpsM1, hmsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaType_subst, ← h1,
      unfoldDefAux_subst, unfoldDefAux_pub, Inductive.iotaType_subst, hpsS', hmsS', hfdsS', hrecFdsS']
  have hiotaL : unfoldDefAux P b syn bev
      (((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.iotaLhs
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls u ps ms mins s c fds recFds) =
      (bev.fe.pubEnv.get η₀).block.iotaLhs η₀ ls u
        (fun p => unfoldDefAux P b syn bev (ps p)) (fun w => unfoldDefAux P b syn bev (ms w))
        (fun t c₁ => unfoldDefAux P b syn bev (mins t c₁)) s c
        (fun f => unfoldDefAux P b syn bev (fds f)) (fun r => unfoldDefAux P b syn bev (recFds r)) := by
    have h1 : ((bev.fe.pubEnv.get η₀).block.iotaLhs η₀ ls u psV msV minsV s c fdsV recFdsV).map (pubToDefAux P b syn bev).sigs =
        ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.iotaLhs
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls u psV msV minsV s c fdsV recFdsV := by
      rw [hblk, pubToDefAux_sigs]
      have hm := Inductive.iotaLhs_map (bev.fe.pubEnv.get η₀).block
        (defAuxSigPre _ syn.universes.length syn.registry.length) η₀ ls u psV msV minsV s c fdsV recFdsV
      rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaLhs_subst, ← h1,
      unfoldDefAux_subst, unfoldDefAux_pub, Inductive.iotaLhs_subst, hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  have hiotaR : unfoldDefAux P b syn bev
      (((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.iotaRhs
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls u ps ms mins s c fds recFds) =
      (bev.fe.pubEnv.get η₀).block.iotaRhs η₀ ls u
        (fun p => unfoldDefAux P b syn bev (ps p)) (fun w => unfoldDefAux P b syn bev (ms w))
        (fun t c₁ => unfoldDefAux P b syn bev (mins t c₁)) s c
        (fun f => unfoldDefAux P b syn bev (fds f)) (fun r => unfoldDefAux P b syn bev (recFds r)) := by
    have h1 : ((bev.fe.pubEnv.get η₀).block.iotaRhs η₀ ls u psV msV minsV s c fdsV recFdsV).map (pubToDefAux P b syn bev).sigs =
        ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.iotaRhs
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls u psV msV minsV s c fdsV recFdsV := by
      rw [hblk, pubToDefAux_sigs]
      have hm := Inductive.iotaRhs_map (bev.fe.pubEnv.get η₀).block
        (defAuxSigPre _ syn.universes.length syn.registry.length) η₀ ls u psV msV minsV s c fdsV recFdsV
      rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.iotaRhs_subst, ← h1,
      unfoldDefAux_subst, unfoldDefAux_pub, Inductive.iotaRhs_subst, hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  rw [hiotaT] at iht ihl ihra ⊢
  rw [hiotaL] at ihl ⊢
  rw [hiotaR] at ihra ⊢
  exact .iota hal' (fun p => hpt p ▸ ihps p) (fun t => hmot t ▸ ihms t)
    (fun t c₁ => hcase t c₁ ▸ ihmins t c₁) (fun f => hord f ▸ ihf f)
    (fun f => hrecT f ▸ ihr f) iht ihl ihra

resume_proof unfoldDefAux_defeq_parts := by
  rename_i η₀
  have hη := classifyDefAuxHead_inl_eq syn.registry.length hc
  subst hη
  have hget := defAuxEnv_get_base P b syn bev η₀
  have hblk : ((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block =
      (bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length) := by
    change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).block = _
    rw [hget]; cases bev.fe.pubEnv.get η₀; rfl
  have hal' : (bev.fe.pubEnv.get η₀).block.RecAllowed ls u := by
    rw [hblk, Inductive.recAllowed_map] at hal; exact hal
  have hpt := unfoldDefAux_paramType (bev := bev) hlay η₀ ls ps
  have hmot := unfoldDefAux_allMotiveType (bev := bev) η₀ ls ps u
  have hcase := unfoldDefAux_allCaseFnType (bev := bev) η₀ ls ps ms
  let mTot := ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + (ι'.auxCtors a c).ctorNrecFields
  let psV {ζ : Sigs} : Fin ι'.nparams → Expr ζ ℓ' mTot :=
    fun p => .var ⟨p.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let msV {ζ : Sigs} : ι'.SortIdx → Expr ζ ℓ' mTot := fun w =>
    match w with
    | .inl s' => .var ⟨ι'.nparams + s'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.nparams + ι'.nsorts + a'.val, by dsimp [mTot, IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let minsV {ζ : Sigs} : (t : ι'.SortIdx) → Fin (ι'.allNctors t) → Expr ζ ℓ' mTot := fun t c₁ =>
    match t with
    | .inl s' => .var ⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val, by
        have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt
        dsimp [mTot, IndSig.casesEnd]; omega⟩
    | .inr a' => .var ⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val, by
        have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt
        dsimp [mTot, IndSig.casesEnd]; omega⟩
  let subIota : Subst (defAuxSigs P b syn) ℓ' mTot n := fun v =>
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
  have hpsS : (fun p => (psV p).subst subIota) = ps := by funext p; simp [psV, subIota, p.isLt]
  have hmsS : (fun w => (msV w).subst subIota) = ms := by
    funext w; cases w with
    | inl s' => simp [msV, subIota, show ¬ (ι'.nparams + s'.val < ι'.nparams) by omega,
        show ι'.nparams + s'.val < ι'.nparams + ι'.nsorts by omega]
    | inr a' => simp [msV, subIota, show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams) by omega,
        show ¬ (ι'.nparams + ι'.nsorts + a'.val < ι'.nparams + ι'.nsorts) by omega,
        show ι'.nparams + ι'.nsorts + a'.val < ι'.motivesEnd by dsimp [IndSig.motivesEnd]; omega,
        show ι'.nparams + ι'.nsorts + a'.val - ι'.nparams - ι'.nsorts = a'.val by omega]
  have hminsS : (fun t c₁ => (minsV t c₁).subst subIota) = mins := by
    funext t c₁; cases t with
    | inl s' =>
      simp only [minsV, Expr.subst_var, subIota]
      have hlt1 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt2 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt3 : ¬ (ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.motivesEnd) := by omega
      have hlt4 : ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val < ι'.casesEnd := by
        have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
      have hlt5 : ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val - ι'.motivesEnd < Fin.sum ι'.nctors := by
        have := (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).isLt; omega
      simp only [hlt1, hlt2, hlt3, hlt4, hlt5, ↓reduceDIte]
      have hdec : Fin.decodeSigma ι'.nctors
          ⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val - ι'.motivesEnd, hlt5⟩ = ⟨s', c₁⟩ := by
        have : (⟨ι'.motivesEnd + (Fin.encodeSigma ι'.nctors ⟨s', c₁⟩).val - ι'.motivesEnd, hlt5⟩ :
            Fin (Fin.sum ι'.nctors)) = Fin.encodeSigma ι'.nctors ⟨s', c₁⟩ := Fin.ext (by dsimp only; omega)
        rw [this, Fin.decodeSigma_encodeSigma]
      rw [hdec]
    | inr a' =>
      simp only [minsV, Expr.subst_var, subIota]
      have hlt1 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt2 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.nparams + ι'.nsorts) := by
        dsimp [IndSig.motivesEnd]; omega
      have hlt3 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.motivesEnd) := by omega
      have hlt4 : ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val < ι'.casesEnd := by
        have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt; dsimp [IndSig.casesEnd]; omega
      have hlt5 : ¬ (ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd < Fin.sum ι'.nctors) := by omega
      simp only [hlt1, hlt2, hlt3, hlt4, hlt5, ↓reduceDIte]
      have hdec : Fin.decodeSigma ι'.auxNctors
          ⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd - Fin.sum ι'.nctors,
            by have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt; omega⟩ = ⟨a', c₁⟩ := by
        have : (⟨ι'.motivesEnd + Fin.sum ι'.nctors + (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).val - ι'.motivesEnd - Fin.sum ι'.nctors,
            by have := (Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩).isLt; omega⟩ :
            Fin (Fin.sum ι'.auxNctors)) = Fin.encodeSigma ι'.auxNctors ⟨a', c₁⟩ := Fin.ext (by dsimp only; omega)
        rw [this, Fin.decodeSigma_encodeSigma]
      rw [hdec]
  clear * - hblk hal' hpt hmot hcase ihps ihms ihmins ihf ihr iht ihl ihra hpsS hmsS hminsS hlay

resume_proof unfoldDefAux_defeq_parts := by
  let fdsV {ζ : Sigs} : Fin (ι'.auxCtors a c).ctorNfields → Expr ζ ℓ' mTot :=
    fun f => .var ⟨ι'.casesEnd + f.val, by dsimp [mTot]; omega⟩
  let recFdsV {ζ : Sigs} : Fin (ι'.auxCtors a c).ctorNrecFields → Expr ζ ℓ' mTot :=
    fun r => .var ⟨ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val, by dsimp [mTot]; omega⟩
  have hfdsS : (fun f => (fdsV f).subst subIota) = fds := by
    funext f
    simp [fdsV, subIota, show ¬ (ι'.casesEnd + f.val < ι'.nparams) by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega,
      show ¬ (ι'.casesEnd + f.val < ι'.nparams + ι'.nsorts) by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega,
      show ¬ (ι'.casesEnd + f.val < ι'.motivesEnd) by dsimp [IndSig.casesEnd]; omega,
      show ¬ (ι'.casesEnd + f.val < ι'.casesEnd) by omega,
      show ι'.casesEnd + f.val < ι'.casesEnd + (ι'.auxCtors a c).ctorNfields by omega]
  have hrecFdsS : (fun r => (recFdsV r).subst subIota) = recFds := by
    funext r
    simp [recFdsV, subIota, show ¬ (ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val < ι'.nparams) by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega,
      show ¬ (ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val < ι'.nparams + ι'.nsorts) by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega,
      show ¬ (ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val < ι'.motivesEnd) by dsimp [IndSig.casesEnd]; omega,
      show ¬ (ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val < ι'.casesEnd) by omega,
      show ¬ (ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val < ι'.casesEnd + (ι'.auxCtors a c).ctorNfields) by omega,
      show ι'.casesEnd + (ι'.auxCtors a c).ctorNfields + r.val - ι'.casesEnd - (ι'.auxCtors a c).ctorNfields = r.val by omega]

  let hpre := pubToDefAux P b syn bev
  let subIota' : Subst (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' mTot n :=
    fun v => unfoldDefAux P b syn bev (subIota v)
  have hpsS' : (fun p => (psV p).subst subIota') = fun p => unfoldDefAux P b syn bev (ps p) := by
    funext p; exact congrArg (unfoldDefAux P b syn bev) (congrFun hpsS p)
  have hmsS' : (fun w => (msV w).subst subIota') = fun w => unfoldDefAux P b syn bev (ms w) := by
    funext w; cases w with
    | inl s' => exact congrArg (unfoldDefAux P b syn bev) (congrFun hmsS (.inl s'))
    | inr a' => exact congrArg (unfoldDefAux P b syn bev) (congrFun hmsS (.inr a'))
  have hminsS' : (fun t c₁ => (minsV t c₁).subst subIota') = fun t c₁ => unfoldDefAux P b syn bev (mins t c₁) := by
    funext t c₁; cases t <;> exact congrArg (unfoldDefAux P b syn bev) (congrFun (congrFun hminsS _) c₁)
  have hfdsS' : (fun f => (fdsV f).subst subIota') = fun f => unfoldDefAux P b syn bev (fds f) := by
    funext f; exact congrArg (unfoldDefAux P b syn bev) (congrFun hfdsS f)
  have hrecFdsS' : (fun r => (recFdsV r).subst subIota') = fun r => unfoldDefAux P b syn bev (recFds r) := by
    funext r; exact congrArg (unfoldDefAux P b syn bev) (congrFun hrecFdsS r)
  have hpsM1 : (fun p => (psV p).map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length)) = psV := funext fun _ => rfl
  have hmsM1 : (fun w => (msV w).map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length)) = msV := by funext w; cases w <;> rfl
  have hminsM1 : (fun t c₁ => (minsV t c₁).map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length)) = minsV := by funext t c₁; cases t <;> rfl
  have hfdsM1 : (fun f => (fdsV f).map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length)) = fdsV := funext fun _ => rfl
  have hrecFdsM1 : (fun r => (recFdsV r).map (defAuxSigPre (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length syn.registry.length)) = recFdsV := funext fun _ => rfl
  have hauxP : ∀ q, unfoldDefAux P b syn bev
      (((bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length)).auxParams
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) a ls ps q) =
      (bev.fe.pubEnv.get η₀).block.auxParams η₀ a ls (fun p => unfoldDefAux P b syn bev (ps p)) q := fun q => by
    have h1 : ((bev.fe.pubEnv.get η₀).block.auxParams η₀ a ls (fun p => .var p) q).map hpre.sigs =
        ((bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length)).auxParams
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) a ls (fun p => .var p) q := by
      rw [pubToDefAux_sigs]
      exact Inductive.auxParams_map (I := (bev.fe.pubEnv.get η₀).block)
        (pre := defAuxSigPre _ syn.universes.length syn.registry.length) (ls := ls)
        (ps := fun p => .var p) η₀ a q
    have hs1 : ((bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length)).auxParams
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) a ls ps q =
        (((bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length)).auxParams
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) a ls (fun p => .var p) q).subst ps := by
      unfold Inductive.auxParams; simp only [Expr.subst_subst]; rfl
    have hs2 : ((bev.fe.pubEnv.get η₀).block.auxParams η₀ a ls (fun p => .var p) q).subst
          (fun p => unfoldDefAux P b syn bev (ps p)) =
        (bev.fe.pubEnv.get η₀).block.auxParams η₀ a ls (fun p => unfoldDefAux P b syn bev (ps p)) q := by
      unfold Inductive.auxParams; simp only [Expr.subst_subst]; rfl
    rw [hs1, ← h1, unfoldDefAux_subst, unfoldDefAux_pub, hs2]
  have hauxOrd : ∀ f : Fin (ι'.auxCtors a c).ctorNfields, unfoldDefAux P b syn bev
      (let I' := ((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block
       let aux := I'.auxSorts a
       let I_a := ((defAuxEnv P b syn bev).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I'.auxLevels a ls}.subst
         (Fin.append (I'.auxParams (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) a ls ps)
           fun previous : Fin f.val => fds (previous.castLE f.isLt.le))) =
      (let I' := (bev.fe.pubEnv.get η₀).block
       let aux := I'.auxSorts a
       let I_a := (bev.fe.pubEnv.get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').ordinary (f.cast (aux.ctorArity_eq c).1.symm)).type{I'.auxLevels a ls}.subst
         (Fin.append (I'.auxParams η₀ a ls (fun p => unfoldDefAux P b syn bev (ps p)))
           fun previous : Fin f.val => unfoldDefAux P b syn bev (fds (previous.castLE f.isLt.le)))) := fun f => by
    have hauxHead := defAuxEnv_get_base P b syn bev ((bev.fe.pubEnv.get η₀).block.auxSorts a).head
    have hblkA : ((defAuxEnv P b syn bev).get
        (((bev.fe.pubEnv.get η₀).block.auxSorts a).head.map
          (defAuxSigPre _ syn.universes.length syn.registry.length))).block =
        (bev.fe.pubEnv.get ((bev.fe.pubEnv.get η₀).block.auxSorts a).head).block.map
          (defAuxSigPre _ syn.universes.length syn.registry.length) := by
      change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).block = _
      rw [hauxHead]; cases bev.fe.pubEnv.get ((bev.fe.pubEnv.get η₀).block.auxSorts a).head; rfl
    dsimp only
    generalize hB1 : ((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block = B1
    rw [hblk] at hB1; subst hB1
    have hblkA' : ((defAuxEnv P b syn bev).get
        (((bev.fe.pubEnv.get η₀).block.map
          (defAuxSigPre _ syn.universes.length syn.registry.length)).auxSorts a).head).block =
        (bev.fe.pubEnv.get ((bev.fe.pubEnv.get η₀).block.auxSorts a).head).block.map
          (defAuxSigPre _ syn.universes.length syn.registry.length) := hblkA
    rw [hblkA', Inductive.auxLevels_map, unfoldDefAux_subst]
    congr 1
    · funext v
      cases v using Fin.addCases with
      | left q => rw [Fin.append_left]; exact (hauxP q).trans (Fin.append_left _ _ q).symm
      | right j =>
        rw [Fin.append_right]
        exact Eq.symm (Fin.append_right
          ((bev.fe.pubEnv.get η₀).block.auxParams η₀ a ls fun p => unfoldDefAux P b syn bev (ps p))
          (fun previous => unfoldDefAux P b syn bev (fds (Fin.castLE (by omega) previous))) j)
    · let e0 := (((bev.fe.pubEnv.get ((bev.fe.pubEnv.get η₀).block.auxSorts a).head).block.ctors
          ((bev.fe.pubEnv.get η₀).block.auxSorts a).sort
          (c.cast ((bev.fe.pubEnv.get η₀).block.auxSorts a).nctors_eq.symm)).ordinary
          (f.cast (((bev.fe.pubEnv.get η₀).block.auxSorts a).ctorArity_eq c).1.symm)).type
      change unfoldDefAux P b syn bev ((e0.map (defAuxSigPre _ syn.universes.length syn.registry.length)){(bev.fe.pubEnv.get η₀).block.auxLevels a ls}) =
        e0{(bev.fe.pubEnv.get η₀).block.auxLevels a ls}
      rw [unfoldDefAux_instL hlay, unfoldDefAux_pub_pre]

  clear * - hblk hal' hpt hmot hcase ihps ihms ihmins ihf ihr iht ihl ihra hpsS hmsS hminsS hfdsS hrecFdsS
    hpsS' hmsS' hminsS' hfdsS' hrecFdsS' hpsM1 hmsM1 hminsM1 hfdsM1 hrecFdsM1 hauxP hauxOrd

finish_proof unfoldDefAux_defeq_parts := by
  let hpre := pubToDefAux P b syn bev
  have hauxRec : ∀ f : Fin (ι'.auxCtors a c).ctorNrecFields, unfoldDefAux P b syn bev
      (let I' := ((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block
       let aux := I'.auxSorts a
       let I_a := ((defAuxEnv P b syn bev).get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
         I_a aux.head (I'.auxLevels a ls)
         (I'.auxParams (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) a ls ps)
         (Fin.append (I'.auxParams (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) a ls ps)
           fun g => fds (g.cast (aux.ctorArity_eq c).1))) =
      (let I' := (bev.fe.pubEnv.get η₀).block
       let aux := I'.auxSorts a
       let I_a := (bev.fe.pubEnv.get aux.head).block
       let c' := c.cast aux.nctors_eq.symm
       ((I_a.ctors aux.sort c').recursive (f.cast (aux.ctorArity_eq c).2.symm)).instantiatedType
         I_a aux.head (I'.auxLevels a ls)
         (I'.auxParams η₀ a ls (fun p => unfoldDefAux P b syn bev (ps p)))
         (Fin.append (I'.auxParams η₀ a ls (fun p => unfoldDefAux P b syn bev (ps p)))
           fun g => unfoldDefAux P b syn bev (fds (g.cast (aux.ctorArity_eq c).1)))) := fun f => by
    let aux0 := (bev.fe.pubEnv.get η₀).block.auxSorts a
    let I_a0 := (bev.fe.pubEnv.get aux0.head).block
    let c'0 := c.cast aux0.nctors_eq.symm
    let r0 := (I_a0.ctors aux0.sort c'0).recursive (f.cast (aux0.ctorArity_eq c).2.symm)
    have hauxHead := defAuxEnv_get_base P b syn bev aux0.head
    have hblkA : ((defAuxEnv P b syn bev).get
        (aux0.head.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block =
        I_a0.map (defAuxSigPre _ syn.universes.length syn.registry.length) := by
      change ((defAuxEnvAux P b syn bev syn.registry.length le_rfl).get _).block = _
      rw [hauxHead]; dsimp [I_a0]; cases bev.fe.pubEnv.get aux0.head; rfl
    dsimp only
    generalize hB1 : ((defAuxEnv P b syn bev).get
      (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block = B1
    rw [hblk] at hB1; subst hB1
    have hblkA' : ((defAuxEnv P b syn bev).get
        (((bev.fe.pubEnv.get η₀).block.map
          (defAuxSigPre _ syn.universes.length syn.registry.length)).auxSorts a).head).block =
        I_a0.map (defAuxSigPre _ syn.universes.length syn.registry.length) := hblkA
    rw [hblkA', Inductive.auxLevels_map]
    have h1 : (r0.instantiatedType I_a0 aux0.head ((bev.fe.pubEnv.get η₀).block.auxLevels a ls)
        (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).map hpre.sigs =
        (r0.map (defAuxSigPre _ syn.universes.length syn.registry.length)).instantiatedType
          (I_a0.map (defAuxSigPre _ syn.universes.length syn.registry.length))
          (aux0.head.map (defAuxSigPre _ syn.universes.length syn.registry.length))
          ((bev.fe.pubEnv.get η₀).block.auxLevels a ls)
          (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v) := by
      rw [pubToDefAux_sigs]
      have hm := RecField.instantiatedType_map r0 I_a0
        (defAuxSigPre _ syn.universes.length syn.registry.length) aux0.head
        ((bev.fe.pubEnv.get η₀).block.auxLevels a ls)
        (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)
      have hpsM : (fun (i : Fin aux0.containerSig.nparams) => Expr.map (defAuxSigPre _ syn.universes.length syn.registry.length)
          (Expr.var (ζ := famAxSigs P.ζ syn.universes.length b.types.length) (ℓ := ℓ')
            (n := aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) ⟨i.val, by omega⟩)) =
          (fun (p : Fin aux0.containerSig.nparams) => Expr.var ⟨p.val, by omega⟩) := funext fun _ => rfl
      have hsubM : Subst.map (defAuxSigPre _ syn.universes.length syn.registry.length)
          (fun v : Fin (aux0.containerSig.nparams + (aux0.containerSig.ctors aux0.sort c'0).nfields) =>
            Expr.var (ζ := famAxSigs P.ζ syn.universes.length b.types.length) (ℓ := ℓ') v) =
          (fun v => Expr.var v) := funext fun _ => rfl
      rw [hpsM, hsubM] at hm; exact hm
    let aps1 : Fin aux0.containerSig.nparams → Expr (defAuxSigs P b syn) ℓ' n :=
      ((bev.fe.pubEnv.get η₀).block.map (defAuxSigPre _ syn.universes.length syn.registry.length)).auxParams
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) a ls ps
    let aps2 : Fin aux0.containerSig.nparams → Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' n :=
      (bev.fe.pubEnv.get η₀).block.auxParams η₀ a ls (fun p => unfoldDefAux P b syn bev (ps p))
    let afd1 : Fin (aux0.containerSig.ctors aux0.sort c'0).nfields → Expr (defAuxSigs P b syn) ℓ' n :=
      fun g => fds (g.cast (aux0.ctorArity_eq c).1)
    let afd2 : Fin (aux0.containerSig.ctors aux0.sort c'0).nfields → Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ' n :=
      fun g => unfoldDefAux P b syn bev (fds (g.cast (aux0.ctorArity_eq c).1))
    have hsub1 : (r0.map (defAuxSigPre _ syn.universes.length syn.registry.length)).instantiatedType
          (I_a0.map (defAuxSigPre _ syn.universes.length syn.registry.length))
          (aux0.head.map (defAuxSigPre _ syn.universes.length syn.registry.length))
          ((bev.fe.pubEnv.get η₀).block.auxLevels a ls) aps1 (Fin.append aps1 afd1) =
        ((r0.map (defAuxSigPre _ syn.universes.length syn.registry.length)).instantiatedType
          (I_a0.map (defAuxSigPre _ syn.universes.length syn.registry.length))
          (aux0.head.map (defAuxSigPre _ syn.universes.length syn.registry.length))
          ((bev.fe.pubEnv.get η₀).block.auxLevels a ls)
          (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append aps1 afd1) := by
      rw [RecField.instantiatedType_subst]; congr 1; funext p; exact (Fin.append_left aps1 afd1 p).symm
    have hsub2 : r0.instantiatedType I_a0 aux0.head
          ((bev.fe.pubEnv.get η₀).block.auxLevels a ls) aps2 (Fin.append aps2 afd2) =
        (r0.instantiatedType I_a0 aux0.head
          ((bev.fe.pubEnv.get η₀).block.auxLevels a ls)
          (fun p => .var ⟨p.val, by omega⟩) (fun v => .var v)).subst (Fin.append aps2 afd2) := by
      rw [RecField.instantiatedType_subst]; congr 1; funext p; exact (Fin.append_left aps2 afd2 p).symm
    change unfoldDefAux P b syn bev ((r0.map (defAuxSigPre _ syn.universes.length syn.registry.length)).instantiatedType
        (I_a0.map (defAuxSigPre _ syn.universes.length syn.registry.length))
        (aux0.head.map (defAuxSigPre _ syn.universes.length syn.registry.length))
        ((bev.fe.pubEnv.get η₀).block.auxLevels a ls) aps1 (Fin.append aps1 afd1)) =
      r0.instantiatedType I_a0 aux0.head ((bev.fe.pubEnv.get η₀).block.auxLevels a ls) aps2 (Fin.append aps2 afd2)
    rw [hsub1, ← h1, unfoldDefAux_subst, unfoldDefAux_pub, hsub2]
    congr 1; funext v
    cases v using Fin.addCases with
    | left q => rw [Fin.append_left]; exact (hauxP q).trans (Fin.append_left _ _ q).symm
    | right g => rw [Fin.append_right]; exact (Fin.append_right aps2 afd2 g).symm
  have hauxT : unfoldDefAux P b syn bev
      ((defAuxEnv P b syn bev).auxIotaType
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls ps ms a c fds recFds) =
      bev.fe.pubEnv.auxIotaType η₀ ls
        (fun p => unfoldDefAux P b syn bev (ps p)) (fun w => unfoldDefAux P b syn bev (ms w)) a c
        (fun f => unfoldDefAux P b syn bev (fds f)) (fun r => unfoldDefAux P b syn bev (recFds r)) := by
    have h1 : (bev.fe.pubEnv.auxIotaType η₀ ls psV msV a c fdsV recFdsV).map hpre.sigs =
        (defAuxEnv P b syn bev).auxIotaType
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls psV msV a c fdsV recFdsV := by
      have hm := Env.auxIotaType_map η₀ ls psV msV hpre a c fdsV recFdsV
      rw [pubToDefAux_sigs, hpsM1, hmsM1, hfdsM1, hrecFdsM1] at hm
      rwa [pubToDefAux_sigs]
    conv_lhs => rw [← hpsS, ← hmsS, ← hfdsS, ← hrecFdsS, ← Env.auxIotaType_subst, ← h1,
      unfoldDefAux_subst, unfoldDefAux_pub, Env.auxIotaType_subst, hpsS', hmsS', hfdsS', hrecFdsS']
  have hauxL : unfoldDefAux P b syn bev
      ((defAuxEnv P b syn bev).auxIotaLhs
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls u ps ms mins a c fds recFds) =
      bev.fe.pubEnv.auxIotaLhs η₀ ls u
        (fun p => unfoldDefAux P b syn bev (ps p)) (fun w => unfoldDefAux P b syn bev (ms w))
        (fun t c₁ => unfoldDefAux P b syn bev (mins t c₁)) a c
        (fun f => unfoldDefAux P b syn bev (fds f)) (fun r => unfoldDefAux P b syn bev (recFds r)) := by
    have h1 : (bev.fe.pubEnv.auxIotaLhs η₀ ls u psV msV minsV a c fdsV recFdsV).map hpre.sigs =
        (defAuxEnv P b syn bev).auxIotaLhs
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls u psV msV minsV a c fdsV recFdsV := by
      have hm := Env.auxIotaLhs_map η₀ ls u psV msV minsV hpre a c fdsV recFdsV
      rw [pubToDefAux_sigs, hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm
      rwa [pubToDefAux_sigs]
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Env.auxIotaLhs_subst, ← h1,
      unfoldDefAux_subst, unfoldDefAux_pub, Env.auxIotaLhs_subst, hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  have hauxR : unfoldDefAux P b syn bev
      (((defAuxEnv P b syn bev).get
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.auxIotaRhs
        (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls u ps ms mins a c fds recFds) =
      (bev.fe.pubEnv.get η₀).block.auxIotaRhs η₀ ls u
        (fun p => unfoldDefAux P b syn bev (ps p)) (fun w => unfoldDefAux P b syn bev (ms w))
        (fun t c₁ => unfoldDefAux P b syn bev (mins t c₁)) a c
        (fun f => unfoldDefAux P b syn bev (fds f)) (fun r => unfoldDefAux P b syn bev (recFds r)) := by
    have h1 : ((bev.fe.pubEnv.get η₀).block.auxIotaRhs η₀ ls u psV msV minsV a c fdsV recFdsV).map hpre.sigs =
        ((defAuxEnv P b syn bev).get
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length))).block.auxIotaRhs
          (η₀.map (defAuxSigPre _ syn.universes.length syn.registry.length)) ls u psV msV minsV a c fdsV recFdsV := by
      rw [hblk, pubToDefAux_sigs]
      have hm := Inductive.auxIotaRhs_map (bev.fe.pubEnv.get η₀).block
        (defAuxSigPre _ syn.universes.length syn.registry.length) η₀ ls u psV msV minsV a c fdsV recFdsV
      rw [hpsM1, hmsM1, hminsM1, hfdsM1, hrecFdsM1] at hm; exact hm
    conv_lhs => rw [← hpsS, ← hmsS, ← hminsS, ← hfdsS, ← hrecFdsS, ← Inductive.auxIotaRhs_subst, ← h1,
      unfoldDefAux_subst, unfoldDefAux_pub, Inductive.auxIotaRhs_subst, hpsS', hmsS', hminsS', hfdsS', hrecFdsS']
  rw [hauxT] at iht ihl ihra ⊢
  rw [hauxL] at ihl ⊢
  rw [hauxR] at ihra ⊢
  exact .auxIota hal' (fun p => hpt p ▸ ihps p) (fun t => hmot t ▸ ihms t)
    (fun t c₁ => hcase t c₁ ▸ ihmins t c₁) (fun f => hauxOrd f ▸ ihf f)
    (fun f => hauxRec f ▸ ihr f) iht ihl ihra

/-- `unfoldDefAux` preserves every `Defeq` rule of `defAuxEnv` into `bev.fe.pubEnv`
(δ on `defAuxHead a` maps to `Defeq.refl` because `unfoldDefAux` replaces `.const (defAuxHead a) ls`
with `(restoreTerm … (Fin.natAdd p a) ls).wkClosed`, identical to the unfolded RHS!). -/
theorem unfoldDefAux_defeq {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {ℓ' n : Nat} {Γ : Ctx (defAuxSigs P b syn) ℓ' 0 n}
    {e₁ e₂ T : Expr (defAuxSigs P b syn) ℓ' n}
    (h : (defAuxEnv P b syn bev)[Γ] ⊢ e₁ ≡ e₂ : T) :
    bev.fe.pubEnv[unfoldDefAuxCtx P b syn bev Γ] ⊢
      unfoldDefAux P b syn bev e₁ ≡ unfoldDefAux P b syn bev e₂ :
      unfoldDefAux P b syn bev T :=
  unfoldDefAux_defeq_parts hlay h

/-- Composing `primMap ∘ unfoldDefAux` transports `defAuxEnv` directly to `DefeqNoRec P.E I`. -/
theorem defAux_to_noRec {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n : Nat} {Γ : Ctx (defAuxSigs P b syn) syn.universes.length 0 n}
    {e₁ e₂ T : Expr (defAuxSigs P b syn) syn.universes.length n}
    (h : (defAuxEnv P b syn bev)[Γ] ⊢ e₁ ≡ e₂ : T) :
    DefeqNoRec P.E (blockOf P b syn bev)
      (primMapCtx P b syn bev (unfoldDefAuxCtx P b syn bev Γ))
      (primMap P b syn bev (unfoldDefAux P b syn bev e₁))
      (primMap P b syn bev (unfoldDefAux P b syn bev e₂))
      (primMap P b syn bev (unfoldDefAux P b syn bev T)) :=
  primMap_defeq P b syn bev (unfoldDefAux_defeq hlay h)

/-- Meet a `defAuxEnv` reading `hr` in `Γ` with a predecessor `P.E` reading `hr₀` in `Γ₂`
moved up by weakening along `ι : Ren n₂ n`. -/
theorem defAux_reads_meet {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {n₂ n : Nat} {Γ₂ : Ctx P.ζ syn.universes.length 0 n₂}
    {Γ : Ctx (defAuxSigs P b syn) syn.universes.length 0 n} (ι : Ren n₂ n)
    (hΓ₂ : P.E[Γ₂] ⊢ ok) (hΓ : (defAuxEnv P b syn bev)[Γ] ⊢ ok)
    (hι : (defAuxEnv P b syn bev)[Γ] ⊢ (fun v => .var (ι v)) ⊣
      Γ₂.map (baseToDefAux P b syn bev).sigs)
    {φ₂ : Nat → Option (Var n₂)} {φ : Nat → Option (Var n)}
    (hφ : ∀ y v, φ₂ y = some v → φ y = some (ι v))
    {x : OpenTerm} (hcl : x.ClosedAt 0)
    {e₀ T₀ : Expr P.ζ syn.universes.length n₂}
    {e T : Expr (defAuxSigs P b syn) syn.universes.length n}
    (hr₀ : Reads P.E .all P.ρ syn.universes bev.universes_nodup (.ofCtx Γ₂) φ₂ (x.close bev.priv) e₀)
    (hty₀ : P.E[Γ₂] ⊢ e₀ : T₀)
    (hr : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes
      bev.universes_nodup (.ofCtx Γ) φ (x.close bev.priv) e)
    (hty : (defAuxEnv P b syn bev)[Γ] ⊢ e : T) :
    (defAuxEnv P b syn bev)[Γ] ⊢ e ≡ (e₀.rename ι).map (baseToDefAux P b syn bev).sigs : T := by
  have hE := defAuxEnv_envWF (bev := bev) hlay
  let hpre := baseToDefAux P b syn bev
  have hext := baseToDefAux_extends P b syn bev
  have hmapOfCtx : localTeleMap hpre.sigs (LocalContext.ofCtx Γ₂) =
      LocalContext.ofCtx (Γ₂.map hpre.sigs) := by
    have hgo : ∀ {k : Nat} (Δ : Ctx P.ζ syn.universes.length 0 k),
        localTeleMap hpre.sigs (LocalContext.ofCtx Δ) = LocalContext.ofCtx (Δ.map hpre.sigs) := by
      intro k Δ; induction Δ with
      | nil => rfl
      | snoc Δ' A ih => exact congrArg (fun Ξ => LocalContext.snocVar Ξ _) ih
    exact hgo Γ₂
  have hr₁ : Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev) syn.universes
      bev.universes_nodup (.ofCtx (Γ₂.map hpre.sigs)) φ₂ (x.close bev.priv) (e₀.map hpre.sigs) :=
    hmapOfCtx ▸ Reads.map hext hr₀
  have hty₁ : (defAuxEnv P b syn bev)[Γ₂.map hpre.sigs] ⊢ e₀.map hpre.sigs : T₀.map hpre.sigs :=
    hty₀.map hpre
  have hclClose : (x.close bev.priv).toOpen.ClosedAt 0 :=
    term_toOpen_closedAt (openTerm_close_closedAt bev.priv hcl)
  have hr₂ := reads_rename_ofCtx hE ι hclClose (hΓ₂.map hpre) hι hφ hr₁ hty₁
  rw [← Expr.map_rename] at hr₂
  have huniq := reads_unique_defeq_gen hE hΓ
    (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓ)
    (by rw [localTele_ofCtx_toCtx]; exact ctxEquiv_refl hΓ)
    (fun _ => .inl rfl) (fun _ => .inl rfl) (fun _ => .inl rfl)
    (fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact .inl rfl)
    hr hr₂
    (by rw [localTele_ofCtx_letSubst, Expr.subst_id]; exact hty)
  simpa only [localTele_ofCtx_letSubst, Expr.subst_id] using huniq

/-- Any expression renamed along `ι` avoids every variable `mask` marks `true` outside `ι`'s range. -/
theorem _root_.Metalean.Expr.avoidsVar_rename {ζ : Sigs} {ℓ n₂ n : Nat} {mask : Var n → Bool}
    (ι : Ren n₂ n) (h : ∀ v, mask (ι v) = false) (e₀ : Expr ζ ℓ n₂) :
    (e₀.rename ι).avoidsVar mask = true := by
  induction e₀ generalizing n mask with
  | var v => simp [Expr.rename.var, Expr.avoidsVar, h v]
  | sort _ => rfl
  | const _ _ => rfl
  | ind _ _ _ ps is ihps ihis =>
    simp only [Expr.rename.ind, Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun p _ => ihps p ι h, fun i _ => ihis i ι h⟩
  | ctor _ _ _ _ ps fds rfs ihps ihf ihr =>
    simp only [Expr.rename.ctor, Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun p _ => ihps p ι h, fun f _ => ihf f ι h⟩, fun r _ => ihr r ι h⟩
  | recr _ _ _ _ ps ms mins is maj ihps ihms ihmins ihis ihmaj =>
    simp only [Expr.rename.recr, Expr.avoidsVar, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨⟨⟨⟨⟨fun p _ => ihps p ι h, fun s _ => ihms (.inl s) ι h⟩,
      fun a _ => ihms (.inr a) ι h⟩,
      fun s _ c _ => ihmins (.inl s) c ι h⟩,
      fun a _ c _ => ihmins (.inr a) c ι h⟩,
      fun i _ => ihis i ι h⟩, ihmaj ι h⟩
  | quot _ _ α r ihα ihr =>
    simp only [Expr.rename.quot, Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨ihα ι h, ihr ι h⟩
  | quotMk _ _ α r a ihα ihr iha =>
    simp only [Expr.rename.quotMk, Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨⟨ihα ι h, ihr ι h⟩, iha ι h⟩
  | quotLift _ _ _ α r β f h' a ihα ihr ihβ ihf ihh iha =>
    simp only [Expr.rename.quotLift, Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨ihα ι h, ihr ι h⟩, ihβ ι h⟩, ihf ι h⟩, ihh ι h⟩, iha ι h⟩
  | quotInd _ _ α r β f a ihα ihr ihβ ihf iha =>
    simp only [Expr.rename.quotInd, Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨⟨⟨⟨ihα ι h, ihr ι h⟩, ihβ ι h⟩, ihf ι h⟩, iha ι h⟩
  | app f a ihf iha =>
    simp only [Expr.rename.app, Expr.avoidsVar, Bool.and_eq_true]
    exact ⟨ihf ι h, iha ι h⟩
  | lam t b iht ihb =>
    simp only [Expr.rename.lam, Expr.avoidsVar, Bool.and_eq_true]
    refine ⟨iht ι h, ihb ι.lift fun v => ?_⟩
    cases v using Fin.lastCases with
    | last => simp [Ren.lift, liftVarMask]
    | cast w => simp [Ren.lift, liftVarMask, h w]
  | forallE t b iht ihb =>
    simp only [Expr.rename.forallE, Expr.avoidsVar, Bool.and_eq_true]
    refine ⟨iht ι h, ihb ι.lift fun v => ?_⟩
    cases v using Fin.lastCases with
    | last => simp [Ren.lift, liftVarMask]
    | cast w => simp [Ren.lift, liftVarMask, h w]
  | letE t v b iht ihv ihb =>
    simp only [Expr.rename.letE, Expr.avoidsVar, Bool.and_eq_true]
    refine ⟨⟨iht ι h, ihv ι h⟩, ihb ι.lift fun w => ?_⟩
    cases w using Fin.lastCases with
    | last => simp [Ren.lift, liftVarMask]
    | cast u => simp [Ren.lift, liftVarMask, h u]

/-! ### 4. Container specialization (`specOpen`) and commutation with walks -/

/-- Specialize an `OpenTerm` from a container's opened constructor scope:
1. substitute container universe parameters `kLevels ↦ us` (`ULevel.subst`),
2. replace each container parameter free ID `x` with `θ x = some p` (closed, `ClosedAt 0`),
3. rename every other free ID `x` to `fl x`. -/
def specOpen (kLevels : List Name) (us : List ULevel)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat) : OpenTerm → OpenTerm
  | .bound i => .bound i
  | .free x => match θ x with
      | some p => p
      | none => .free (fl x)
  | .sort l => .sort (l.subst kLevels us)
  | .const hd ls => .const hd (ls.map (ULevel.subst kLevels us))
  | .app f a => .app (specOpen kLevels us θ fl f) (specOpen kLevels us θ fl a)
  | .lam t b => .lam (specOpen kLevels us θ fl t) (specOpen kLevels us θ fl b)
  | .pi t b => .pi (specOpen kLevels us θ fl t) (specOpen kLevels us θ fl b)
  | .letE t v b =>
      .letE (specOpen kLevels us θ fl t) (specOpen kLevels us θ fl v) (specOpen kLevels us θ fl b)
  | .proj o i s => .proj o i (specOpen kLevels us θ fl s)
  | .natLit k => .natLit k
  | .strLit s => .strLit s

theorem specOpen_closedAt {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0) {d : Nat} {t : OpenTerm}
    (hcl : t.ClosedAt d) : (specOpen kLevels us θ fl t).ClosedAt d := by
  induction t generalizing d with
  | bound i => exact hcl
  | free x =>
    dsimp only [specOpen]
    cases h : θ x with
    | none => trivial
    | some p => exact openTerm_closedAt_mono (Nat.zero_le d) (hθ x p h)
  | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ihf iha => exact ⟨ihf hcl.1, iha hcl.2⟩
  | lam _ _ iht ihb | pi _ _ iht ihb => exact ⟨iht hcl.1, ihb hcl.2⟩
  | letE _ _ _ iht ihv ihb => exact ⟨iht hcl.1, ihv hcl.2.1, ihb hcl.2.2⟩
  | proj _ _ _ ihs => exact ihs hcl

private theorem congrArg₃ {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  subst ha; subst hb; subst hc; rfl

private theorem openTermH_mapVars_id_of_closedAt {Hd : Type}
    {onBound : Nat → Nat → OpenTermH Hd}
    (hb : ∀ d i, i < d → onBound d i = .bound i) :
    ∀ {d : Nat} {t : OpenTermH Hd}, t.ClosedAt d →
      t.mapVars onBound (fun _ x => .free x) d = t
  | d, .bound i, h => hb d i h
  | _, .free _, _ => rfl
  | _, .sort _, _ => rfl
  | _, .const _ _, _ => rfl
  | _, .natLit _, _ => rfl
  | _, .strLit _, _ => rfl
  | _, .app _ _, ⟨hf, ha⟩ =>
      congrArg₂ OpenTermH.app (openTermH_mapVars_id_of_closedAt hb hf)
        (openTermH_mapVars_id_of_closedAt hb ha)
  | _, .lam _ _, ⟨ht, hb'⟩ =>
      congrArg₂ OpenTermH.lam (openTermH_mapVars_id_of_closedAt hb ht)
        (openTermH_mapVars_id_of_closedAt hb hb')
  | _, .pi _ _, ⟨ht, hb'⟩ =>
      congrArg₂ OpenTermH.pi (openTermH_mapVars_id_of_closedAt hb ht)
        (openTermH_mapVars_id_of_closedAt hb hb')
  | _, .letE _ _ _, ⟨ht, hv, hb'⟩ =>
      congrArg₃ OpenTermH.letE (openTermH_mapVars_id_of_closedAt hb ht)
        (openTermH_mapVars_id_of_closedAt hb hv)
        (openTermH_mapVars_id_of_closedAt hb hb')
  | _, .proj o i _, hs =>
      congrArg (OpenTermH.proj o i) (openTermH_mapVars_id_of_closedAt hb hs)

private theorem specOpen_mapVars {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (onB : Nat → Nat → OpenTerm)
    (honB : ∀ d i, specOpen kLevels us θ fl (onB d i) = onB d i)
    (honB_id : ∀ d i, i < d → onB d i = .bound i) :
    ∀ (d : Nat) (t : OpenTerm),
      specOpen kLevels us θ fl (t.mapVars onB (fun _ x => .free x) d) =
        (specOpen kLevels us θ fl t).mapVars onB (fun _ x => .free x) d
  | d, .bound i => honB d i
  | d, .free x => by
    dsimp only [OpenTermH.mapVars, specOpen]
    cases h : θ x with
    | none => rfl
    | some p => exact (openTermH_mapVars_id_of_closedAt honB_id (openTerm_closedAt_mono (Nat.zero_le d) (hθ x p h))).symm
  | _, .sort _ => rfl
  | _, .const _ _ => rfl
  | _, .natLit _ => rfl
  | _, .strLit _ => rfl
  | d, .app f a => congrArg₂ OpenTermH.app
      (specOpen_mapVars hθ onB honB honB_id d f)
      (specOpen_mapVars hθ onB honB honB_id d a)
  | d, .lam t b => congrArg₂ OpenTermH.lam
      (specOpen_mapVars hθ onB honB honB_id d t)
      (specOpen_mapVars hθ onB honB honB_id (d + 1) b)
  | d, .pi t b => congrArg₂ OpenTermH.pi
      (specOpen_mapVars hθ onB honB honB_id d t)
      (specOpen_mapVars hθ onB honB honB_id (d + 1) b)
  | d, .letE t v b => congrArg₃ OpenTermH.letE
      (specOpen_mapVars hθ onB honB honB_id d t)
      (specOpen_mapVars hθ onB honB honB_id d v)
      (specOpen_mapVars hθ onB honB honB_id (d + 1) b)
  | d, .proj o i s => congrArg (OpenTermH.proj o i)
      (specOpen_mapVars hθ onB honB honB_id d s)

theorem specOpen_shift {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0) (n : Nat) (t : OpenTerm) :
    specOpen kLevels us θ fl (t.shift n) = (specOpen kLevels us θ fl t).shift n :=
  specOpen_mapVars hθ _ (fun _ _ => rfl) (fun d i hi => by simp [hi]) 0 t

theorem specOpen_substOne {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0) (b v : OpenTerm) (d : Nat) :
    specOpen kLevels us θ fl (b.substOne v d) =
      (specOpen kLevels us θ fl b).substOne (specOpen kLevels us θ fl v) d := by
  unfold OpenTermH.substOne
  induction b generalizing d with
  | bound i =>
    simp only [OpenTermH.mapVars, specOpen]
    split
    · rfl
    · split
      · exact specOpen_shift hθ d v
      · rfl
  | free x =>
    simp only [OpenTermH.mapVars, specOpen]
    cases h : θ x with
    | none => rfl
    | some p =>
      exact (openTermH_mapVars_id_of_closedAt
        (fun d' i hi => by simp [hi])
        (openTerm_closedAt_mono (Nat.zero_le d) (hθ x p h))).symm
  | sort _ | const _ _ | natLit _ | strLit _ => rfl
  | app _ _ ihf iha => exact congrArg₂ OpenTermH.app (ihf d) (iha d)
  | lam _ _ iht ihb => exact congrArg₂ OpenTermH.lam (iht d) (ihb (d + 1))
  | pi _ _ iht ihb => exact congrArg₂ OpenTermH.pi (iht d) (ihb (d + 1))
  | letE _ _ _ iht ihv ihb => exact congrArg₃ OpenTermH.letE (iht d) (ihv d) (ihb (d + 1))
  | proj _ _ _ ihs => exact congrArg (OpenTermH.proj _ _) (ihs d)

theorem specOpen_apps {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat} (f : OpenTerm) (xs : List OpenTerm) :
    specOpen kLevels us θ fl (f.apps xs) =
      (specOpen kLevels us θ fl f).apps (xs.map (specOpen kLevels us θ fl)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a rest ih => exact ih (.app f a)

private theorem ulevel_subst_subst {ps_r kLevels : List Name} {ws us : List ULevel}
    (hlen : ws.length = ps_r.length) :
    ∀ {l : ULevel}, l.ParamsIn ps_r →
      (l.subst ps_r ws).subst kLevels us = l.subst ps_r (ws.map (ULevel.subst kLevels us))
  | .zero, _ => rfl
  | .succ a, h => congrArg ULevel.succ (ulevel_subst_subst hlen h)
  | .max a b, ⟨ha, hb⟩ => congrArg₂ ULevel.max (ulevel_subst_subst hlen ha) (ulevel_subst_subst hlen hb)
  | .imax a b, ⟨ha, hb⟩ => congrArg₂ ULevel.imax (ulevel_subst_subst hlen ha) (ulevel_subst_subst hlen hb)
  | .param n, h => by
    simp only [ULevel.subst]
    cases hidx : ps_r.idxOf? n with
    | none => exact absurd h (List.idxOf?_eq_none_iff.mp hidx)
    | some i =>
      have hi : i < ps_r.length := (List.idxOf?_eq_some_iff.mp hidx).1
      have hiw : i < ws.length := by omega
      simp [List.getElem?_eq_getElem hiw]

theorem specOpen_substLevels {kLevels ps_r : List Name} {us ws : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    (hlen : ws.length = ps_r.length)
    (v : Term) (hv_noFree : ∀ x, v.toOpen.freeIn x = false)
    (hv_lvl : Term.LevelsIn ps_r v) :
    specOpen kLevels us θ fl (v.toOpen.substLevels ps_r ws) =
      v.toOpen.substLevels ps_r (ws.map (ULevel.subst kLevels us)) := by
  induction v with
  | bound _ | natLit _ | strLit _ => rfl
  | free x =>
    have hf := hv_noFree x
    simp [Term.toOpen, OpenTermH.freeIn] at hf
  | sort l =>
    exact congrArg OpenTermH.sort (ulevel_subst_subst hlen hv_lvl)
  | const nm ls =>
    simp only [Term.toOpen, OpenTermH.substLevels, specOpen, List.map_map]
    congr 1
    refine List.map_congr_left fun l hl => ?_
    exact ulevel_subst_subst hlen (hv_lvl l hl)
  | app f a ihf iha =>
    have hf : ∀ x, f.toOpen.freeIn x = false := fun x => (Bool.or_eq_false_iff.mp (hv_noFree x)).1
    have ha : ∀ x, a.toOpen.freeIn x = false := fun x => (Bool.or_eq_false_iff.mp (hv_noFree x)).2
    exact congrArg₂ OpenTermH.app (ihf hf hv_lvl.1) (iha ha hv_lvl.2)
  | lam t b iht ihb =>
    have ht : ∀ x, t.toOpen.freeIn x = false := fun x => (Bool.or_eq_false_iff.mp (hv_noFree x)).1
    have hb : ∀ x, b.toOpen.freeIn x = false := fun x => (Bool.or_eq_false_iff.mp (hv_noFree x)).2
    exact congrArg₂ OpenTermH.lam (iht ht hv_lvl.1) (ihb hb hv_lvl.2)
  | pi t b iht ihb =>
    have ht : ∀ x, t.toOpen.freeIn x = false := fun x => (Bool.or_eq_false_iff.mp (hv_noFree x)).1
    have hb : ∀ x, b.toOpen.freeIn x = false := fun x => (Bool.or_eq_false_iff.mp (hv_noFree x)).2
    exact congrArg₂ OpenTermH.pi (iht ht hv_lvl.1) (ihb hb hv_lvl.2)
  | letE t val b iht ihv ihb =>
    have ht : ∀ x, t.toOpen.freeIn x = false := fun x => (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (hv_noFree x)).1).1
    have hv : ∀ x, val.toOpen.freeIn x = false := fun x => (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (hv_noFree x)).1).2
    have hb : ∀ x, b.toOpen.freeIn x = false := fun x => (Bool.or_eq_false_iff.mp (hv_noFree x)).2
    exact congrArg₃ OpenTermH.letE (iht ht hv_lvl.1) (ihv hv hv_lvl.2.1) (ihb hb hv_lvl.2.2)
  | proj o i s ihs =>
    exact congrArg (OpenTermH.proj (.name o) i) (ihs hv_noFree hv_lvl)

private theorem openTermH_spine_apps_of_notApp {Hd : Type} {f : OpenTermH Hd}
    (h : ∀ g a, f ≠ .app g a) (xs : List (OpenTermH Hd)) :
    (f.apps xs).spine = (f, xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    cases f with
    | app g a => exact absurd rfl (h g a)
    | bound _ | free _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _
    | natLit _ | strLit _ => rfl
  | append_singleton xs x ih =>
    have happ : f.apps (xs ++ [x]) = (f.apps xs).app x := by
      unfold OpenTermH.apps; rw [List.foldl_append]; rfl
    rw [happ]
    simp only [OpenTermH.spine, ih]

private theorem specOpen_spine_nonFree {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {x hd : OpenTerm} {args : List OpenTerm}
    (hsp : x.spine = (hd, args))
    (hnotApp : ∀ f a, hd ≠ .app f a)
    (hnotFree : ∀ y, hd ≠ .free y) :
    (specOpen kLevels us θ fl x).spine =
      (specOpen kLevels us θ fl hd, args.map (specOpen kLevels us θ fl)) := by
  have hxEq : x = hd.apps args := by
    have := openTermH_spine_apps_eq x; rw [hsp] at this; exact this.symm
  rw [hxEq, specOpen_apps]
  apply openTermH_spine_apps_of_notApp
  cases hd with
  | app f a => exact absurd rfl (hnotApp f a)
  | free y => exact absurd rfl (hnotFree y)
  | bound _ | sort _ | const _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
    intro _ _ hc; cases hc

/-- `specOpen` commutes with `ExposeStepCanon`. -/
theorem specOpen_exposeStepCanon {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat} {rows₀ : List Row}
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0)
    (hrows : ∀ r ∈ rows₀, ∀ v h, r.kind = .definition v h →
      r.unsafeFlag = false → r.partialFlag = false →
      r.params.Nodup ∧ Term.LevelsIn r.params v ∧ ∀ x, v.toOpen.freeIn x = false)
    {x y : OpenTerm} (hstep : ExposeStepCanon rows₀ x y) :
    ExposeStepCanon rows₀ (specOpen kLevels us θ fl x) (specOpen kLevels us θ fl y) := by
  rcases hstep with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
      ⟨n, ws, rest, r, v, h, hsp, hr, hnm, hk, hu, hp, hlen, rfl⟩
  · left
    refine ⟨specOpen kLevels us θ fl A, specOpen kLevels us θ fl b, specOpen kLevels us θ fl v,
      rest.map (specOpen kLevels us θ fl), ?_, ?_⟩
    · exact specOpen_spine_nonFree hsp (fun _ _ h => by cases h) (fun _ h => by cases h)
    · rw [specOpen_apps, specOpen_substOne hθ]
  · right; left
    refine ⟨specOpen kLevels us θ fl A, specOpen kLevels us θ fl v, specOpen kLevels us θ fl b,
      rest.map (specOpen kLevels us θ fl), ?_, ?_⟩
    · exact specOpen_spine_nonFree hsp (fun _ _ h => by cases h) (fun _ h => by cases h)
    · rw [specOpen_apps, specOpen_substOne hθ]
  · right; right
    obtain ⟨_, hlvl, hnoF⟩ := hrows r hr v h hk hu hp
    refine ⟨n, ws.map (ULevel.subst kLevels us), rest.map (specOpen kLevels us θ fl),
      r, v, h, ?_, hr, hnm, hk, hu, hp, by simp [hlen], ?_⟩
    · exact specOpen_spine_nonFree hsp (fun _ _ h => by cases h) (fun _ h => by cases h)
    · rw [specOpen_apps, specOpen_substLevels hlen v hnoF hlvl]

private def openTermH_size {Hd : Type} : OpenTermH Hd → Nat
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => 1
  | .app f a | .lam f a | .pi f a => 1 + openTermH_size f + openTermH_size a
  | .letE t v b => 1 + openTermH_size t + openTermH_size v + openTermH_size b
  | .proj _ _ s => 1 + openTermH_size s

private theorem openTermH_size_apps {Hd : Type} (f : OpenTermH Hd) (xs : List (OpenTermH Hd)) :
    ∀ a ∈ xs, openTermH_size a < openTermH_size (f.apps xs) := by
  induction xs generalizing f with
  | nil => intro _ ha; cases ha
  | cons x rest ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · have hle : ∀ (g : OpenTermH Hd) (ys : List (OpenTermH Hd)),
          openTermH_size g ≤ openTermH_size (g.apps ys) := by
        intro g ys
        induction ys generalizing g with
        | nil => exact le_rfl
        | cons y ys' ihy =>
          exact Nat.le_trans (by simp [openTermH_size]; omega) (ihy (.app g y))
      exact Nat.lt_of_lt_of_le (by simp [openTermH_size]) (hle (.app f a) rest)
    · exact ih (.app f x) a hmem

private theorem gadgetArg_size_lt {unary binary : List Name} {x y : OpenTerm}
    (h : x.gadgetArg unary binary = some y) : openTermH_size y < openTermH_size x := by
  have hxEq : x = x.spine.1.apps x.spine.2 := (openTermH_spine_apps_eq x).symm
  unfold OpenTerm.gadgetArg at h
  cases hsp : x.spine with
  | mk hd args =>
    rw [hsp] at h hxEq
    cases hd with
    | const sh us =>
      cases sh with
      | name nm =>
        cases args with
        | nil => cases h
        | cons a rest =>
          cases rest with
          | nil =>
            by_cases hc : unary.contains nm = true
            · simp only [hc, ↓reduceIte, Option.some.injEq] at h
              subst h
              rw [hxEq]; exact openTermH_size_apps _ _ a (List.mem_cons_self ..)
            · simp only [hc] at h; cases h
          | cons b rest' =>
            cases rest' with
            | nil =>
              by_cases hc : binary.contains nm = true
              · simp only [hc, ↓reduceIte, Option.some.injEq] at h
                subst h
                rw [hxEq]; exact openTermH_size_apps _ _ a (List.mem_cons_self ..)
              · simp only [hc] at h; cases h
            | cons _ _ => cases h
      | priv _ => cases h
    | _ => cases h

/-- `UnannotatesT` is total (terminating by structural size of `x`). -/
theorem unannotatesT_total (unary binary : List Name) (x : OpenTerm) :
    ∃ y, UnannotatesT unary binary x y := by
  suffices h : ∀ k (x : OpenTerm), openTermH_size x ≤ k → ∃ y, UnannotatesT unary binary x y from
    h (openTermH_size x) x le_rfl
  intro k
  induction k with
  | zero =>
    intro x hx; cases x <;> simp [openTermH_size] at hx
  | succ k ih =>
    intro x hx
    cases hga : x.gadgetArg unary binary with
    | none => exact ⟨x, .done hga⟩
    | some y =>
      have hlt := gadgetArg_size_lt hga
      obtain ⟨z, hz⟩ := ih y (by omega)
      exact ⟨z, .strip hga hz⟩

/-- `specOpen` preserves every `gadgetArg` step, so composing with any `UnannotatesT` on
`specOpen y` gives `UnannotatesT` on `specOpen x` unconditionally. -/
theorem specOpen_unannotates {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    {unary binary : List Name} {x y y' : OpenTerm}
    (hu : UnannotatesT unary binary x y)
    (hu' : UnannotatesT unary binary (specOpen kLevels us θ fl y) y') :
    UnannotatesT unary binary (specOpen kLevels us θ fl x) y' := by
  induction hu with
  | done _ => exact hu'
  | @strip x₀ y₀ z hga _ ih =>
    have hga' : (specOpen kLevels us θ fl x₀).gadgetArg unary binary =
        some (specOpen kLevels us θ fl y₀) := by
      unfold OpenTerm.gadgetArg at hga ⊢
      cases hsp : x₀.spine with
      | mk hd args =>
        rw [hsp] at hga
        cases hd with
        | const sh ls =>
          cases sh with
          | name nm =>
            have hsp' := specOpen_spine_nonFree (kLevels := kLevels) (us := us) (θ := θ) (fl := fl)
              hsp (fun _ _ h => by cases h) (fun _ h => by cases h)
            rw [hsp']
            cases args with
            | nil => cases hga
            | cons a rest =>
              cases rest with
              | nil =>
                by_cases hc : unary.contains nm = true
                · simp only [hc, ↓reduceIte, Option.some.injEq] at hga
                  subst hga
                  simp only [specOpen, List.map_cons, List.map_nil, hc, ↓reduceIte]
                · simp only [hc] at hga; cases hga
              | cons b rest' =>
                cases rest' with
                | nil =>
                  by_cases hc : binary.contains nm = true
                  · simp only [hc, ↓reduceIte, Option.some.injEq] at hga
                    subst hga
                    simp only [specOpen, List.map_cons, List.map_nil, hc, ↓reduceIte]
                  · simp only [hc] at hga; cases hga
                | cons _ _ => cases hga
          | priv _ => cases hga
        | _ => cases hga
    exact .strip hga' (ih hu')

/-- `specOpen` commutes with `.pi`-peeling (for any fresh binder ID `i` with `θ i = none`). -/
theorem specOpen_peel {kLevels : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat}
    (hθ : ∀ x p, θ x = some p → p.ClosedAt 0) {i : Nat} (hi : θ i = none)
    (B : OpenTerm) :
    specOpen kLevels us θ fl (B.substOne (.free i) 0) =
      (specOpen kLevels us θ fl B).substOne (.free (fl i)) 0 := by
  rw [specOpen_substOne hθ]
  simp [specOpen, hi]

private theorem univOffset_eval (u : RawUniv) (φ : Name → Nat) :
    (ULevel.ofRaw u).eval φ = (ULevel.ofRaw (univOffset u).1).eval φ + (univOffset u).2 := by
  induction u with
  | succ a ih =>
    simp only [univOffset, ULevel.ofRaw, ULevel.eval, ih]; omega
  | _ => simp [univOffset]

private theorem univIsNotZero_eval_pos :
    ∀ (u : RawUniv), univIsNotZero u = true → ∀ φ, (ULevel.ofRaw u).eval φ ≠ 0
  | .succ _, _, _ => by simp [ULevel.ofRaw, ULevel.eval]
  | .max a b, h, φ => by
    simp only [univIsNotZero, Bool.or_eq_true] at h
    simp only [ULevel.ofRaw, ULevel.eval, Nat.max_def]
    rcases h with h1 | h2
    · have := univIsNotZero_eval_pos a h1 φ; split <;> omega
    · have := univIsNotZero_eval_pos b h2 φ; split <;> omega
  | .imax a b, h, φ => by
    have hbnz := univIsNotZero_eval_pos b h φ
    simp only [ULevel.ofRaw, ULevel.eval, hbnz, ↓reduceIte, Nat.max_def]; split <;> omega
  | .zero, h, _ => by cases h
  | .param _, h, _ => by cases h

private theorem univMaxHas_eval_le {u x : RawUniv} (h : univMaxHas u x = true) (φ : Name → Nat) :
    (ULevel.ofRaw x).eval φ ≤ (ULevel.ofRaw u).eval φ := by
  cases u with
  | max a b =>
    simp only [univMaxHas, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [ULevel.ofRaw, ULevel.eval]
    rcases h with rfl | rfl
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  | _ => cases h

private theorem univMkMax_eval (l1 l2 : RawUniv) (φ : Name → Nat) :
    (ULevel.ofRaw (univMkMax l1 l2)).eval φ =
      max ((ULevel.ofRaw l1).eval φ) ((ULevel.ofRaw l2).eval φ) := by
  unfold univMkMax
  have he1 := univOffset_eval l1 φ
  have he2 := univOffset_eval l2 φ
  split
  · rename_i hz
    rw [hz.1] at he1; rw [hz.2] at he2
    simp only [ULevel.ofRaw, ULevel.eval, Nat.zero_add] at he1 he2
    split <;> omega
  split
  · rename_i heq; subst heq; exact (Nat.max_self _).symm
  split
  · rename_i hz; subst hz; simp [ULevel.ofRaw, ULevel.eval]
  split
  · rename_i hz; subst hz; simp [ULevel.ofRaw, ULevel.eval]
  split
  · rename_i hhas; exact (Nat.max_eq_right (univMaxHas_eval_le hhas φ)).symm
  split
  · rename_i hhas; exact (Nat.max_eq_left (univMaxHas_eval_le hhas φ)).symm
  split
  · rename_i hbase
    rw [hbase] at he1
    split <;> omega
  rfl

private theorem univMkImax_eval (l1 l2 : RawUniv) (φ : Name → Nat) :
    (ULevel.ofRaw (univMkImax l1 l2)).eval φ =
      (ULevel.imax (ULevel.ofRaw l1) (ULevel.ofRaw l2)).eval φ := by
  unfold univMkImax
  split
  · rename_i hnz
    have hpos := univIsNotZero_eval_pos l2 hnz φ
    simp only [ULevel.eval, hpos, ↓reduceIte, univMkMax_eval]
  split
  · rename_i hz; subst hz; simp [ULevel.ofRaw, ULevel.eval]
  split
  · rename_i hsmall
    have he1 := univOffset_eval l1 φ
    rw [hsmall.1] at he1
    simp only [ULevel.ofRaw, ULevel.eval, Nat.zero_add] at he1
    simp only [ULevel.eval, Nat.max_def]
    split
    · omega
    · split <;> omega
  split
  · rename_i heq; subst heq
    simp only [ULevel.eval, Nat.max_def]
    split <;> (try split) <;> omega
  rfl

private theorem univCopy_unchanged_exp (ps : List Name) (ls : List RawUniv) :
    ∀ (x x' : RawUniv), univCopy ps ls x = some (x', false) → x' = x
  | .zero, _, h => by cases h; rfl
  | .param p, _, h => by
    simp only [univCopy] at h
    cases hidx : ps.idxOf? p with
    | none => simp [hidx] at h; exact h.symm
    | some i => simp only [hidx] at h; cases hget : ls[i]? <;> simp [hget] at h
  | .succ x, _, h => by
    simp only [univCopy, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, rx⟩, _, hrx⟩ := h; cases rx <;> simp at hrx; exact hrx.symm
  | .max x y, _, h => by
    simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, rx⟩, _, ⟨_, ry⟩, _, hxy⟩ := h
    cases rx <;> cases ry <;> simp at hxy; exact hxy.symm
  | .imax x y, _, h => by
    simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, rx⟩, _, ⟨_, ry⟩, _, hxy⟩ := h
    cases rx <;> cases ry <;> simp at hxy; exact hxy.symm

/-- `univCopy` agrees semantically (`ULevel.eval`) with `ULevel.subst`. -/
theorem univCopy_lvlEq {ps : List Name} {ls : List RawUniv} {u u' : RawUniv} {r : Bool}
    (hlen : ls.length = ps.length)
    (hcopy : univCopy ps ls u = some (u', r)) :
    ∀ φ, (ULevel.ofRaw u').eval φ = ((ULevel.ofRaw u).subst ps (ls.map ULevel.ofRaw)).eval φ := by
  induction u generalizing u' r with
  | zero =>
    cases hcopy; intro _; rfl
  | param p =>
    intro φ
    simp only [univCopy] at hcopy
    simp only [ULevel.ofRaw, ULevel.subst]
    cases hidx : ps.idxOf? p with
    | none =>
      simp only [hidx, Option.some.injEq, Prod.mk.injEq] at hcopy
      obtain ⟨rfl, rfl⟩ := hcopy; rfl
    | some i =>
      have hi : i < ps.length := (List.idxOf?_eq_some_iff.mp hidx).1
      have hil : i < ls.length := by omega
      simp only [hidx, List.getElem?_eq_getElem hil, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcopy
      obtain ⟨rfl, rfl⟩ := hcopy
      simp [List.getElem?_eq_getElem hil]
  | succ a ih =>
    simp only [univCopy, Option.map_eq_some_iff] at hcopy
    obtain ⟨⟨a', ra⟩, hca, hres⟩ := hcopy
    intro φ
    cases ra with
    | true =>
      simp only [↓reduceIte, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      simp only [ULevel.ofRaw, ULevel.subst, ULevel.eval, ih hca φ]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have haEq := univCopy_unchanged_exp ps ls a a' hca
      subst haEq
      simp only [ULevel.ofRaw, ULevel.subst, ULevel.eval, ih hca φ]
  | max a b iha ihb =>
    simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hcopy
    obtain ⟨⟨a', ra⟩, hca, ⟨b', rb⟩, hcb, hres⟩ := hcopy
    intro φ
    cases ra <;> cases rb <;> simp only [Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hres
    · obtain ⟨rfl, rfl⟩ := hres
      have haEq := univCopy_unchanged_exp ps ls a a' hca
      have hbEq := univCopy_unchanged_exp ps ls b b' hcb
      subst haEq; subst hbEq
      simp only [ULevel.ofRaw, ULevel.subst, ULevel.eval, iha hca φ, ihb hcb φ]
    · obtain ⟨rfl, rfl⟩ := hres
      rw [univMkMax_eval, iha hca φ, ihb hcb φ]; rfl
    · obtain ⟨rfl, rfl⟩ := hres
      rw [univMkMax_eval, iha hca φ, ihb hcb φ]; rfl
    · obtain ⟨rfl, rfl⟩ := hres
      rw [univMkMax_eval, iha hca φ, ihb hcb φ]; rfl
  | imax a b iha ihb =>
    simp only [univCopy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hcopy
    obtain ⟨⟨a', ra⟩, hca, ⟨b', rb⟩, hcb, hres⟩ := hcopy
    intro φ
    cases ra <;> cases rb <;> simp only [Bool.or_true, Bool.or_false,
        ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq] at hres
    · obtain ⟨rfl, rfl⟩ := hres
      have haEq := univCopy_unchanged_exp ps ls a a' hca
      have hbEq := univCopy_unchanged_exp ps ls b b' hcb
      subst haEq; subst hbEq
      simp only [ULevel.ofRaw, ULevel.subst, ULevel.eval, iha hca φ, ihb hcb φ]
    · obtain ⟨rfl, rfl⟩ := hres
      rw [univMkImax_eval]; simp only [ULevel.ofRaw, ULevel.subst, ULevel.eval, iha hca φ, ihb hcb φ]
    · obtain ⟨rfl, rfl⟩ := hres
      rw [univMkImax_eval]; simp only [ULevel.ofRaw, ULevel.subst, ULevel.eval, iha hca φ, ihb hcb φ]
    · obtain ⟨rfl, rfl⟩ := hres
      rw [univMkImax_eval]; simp only [ULevel.ofRaw, ULevel.subst, ULevel.eval, iha hca φ, ihb hcb φ]

private theorem openTermH_mapVars_shift {Hd : Type} (f g : Nat → Nat → OpenTermH Hd)
    (h : ∀ d i, f (d + 1) i = g d i) :
    ∀ (d : Nat) (t : OpenTermH Hd),
      t.mapVars f (fun _ x => .free x) (d + 1) = t.mapVars g (fun _ x => .free x) d
  | d, .bound i => h d i
  | _, .free _ | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .strLit _ => rfl
  | d, .app a b => congrArg₂ OpenTermH.app (openTermH_mapVars_shift f g h d a) (openTermH_mapVars_shift f g h d b)
  | d, .lam a b => congrArg₂ OpenTermH.lam (openTermH_mapVars_shift f g h d a) (openTermH_mapVars_shift f g h (d + 1) b)
  | d, .pi a b => congrArg₂ OpenTermH.pi (openTermH_mapVars_shift f g h d a) (openTermH_mapVars_shift f g h (d + 1) b)
  | d, .letE a v b => congrArg₃ OpenTermH.letE
      (openTermH_mapVars_shift f g h d a) (openTermH_mapVars_shift f g h d v) (openTermH_mapVars_shift f g h (d + 1) b)
  | d, .proj o i s => congrArg (OpenTermH.proj o i) (openTermH_mapVars_shift f g h d s)

/-- `openAtDepth` steps through a lambda binder by incrementing the cutoff depth. -/
theorem openAtDepth_lam (cb : Nat) (xs : List Nat) (t b : OpenTerm) :
    openAtDepth cb xs (.lam t b) = .lam (openAtDepth cb xs t) (openAtDepth (cb + 1) xs b) := by
  unfold openAtDepth
  simp only [OpenTermH.mapVars]
  congr 1
  exact openTermH_mapVars_shift _ _ (fun d i => by
    have hadd : cb + (d + 1) = cb + 1 + d := by omega
    simp only [hadd]) 0 b

/-- `openAtDepth` steps through a `Π` binder by incrementing the cutoff depth. -/
theorem openAtDepth_pi (cb : Nat) (xs : List Nat) (t b : OpenTerm) :
    openAtDepth cb xs (.pi t b) = .pi (openAtDepth cb xs t) (openAtDepth (cb + 1) xs b) := by
  unfold openAtDepth
  simp only [OpenTermH.mapVars]
  congr 1
  exact openTermH_mapVars_shift _ _ (fun d i => by
    have hadd : cb + (d + 1) = cb + 1 + d := by omega
    simp only [hadd]) 0 b

/-- `openAtDepth` steps through a `let` binder by incrementing the cutoff depth on the body. -/
theorem openAtDepth_letE (cb : Nat) (xs : List Nat) (t v b : OpenTerm) :
    openAtDepth cb xs (.letE t v b) =
      .letE (openAtDepth cb xs t) (openAtDepth cb xs v) (openAtDepth (cb + 1) xs b) := by
  unfold openAtDepth
  simp only [OpenTermH.mapVars]
  congr 1
  exact openTermH_mapVars_shift _ _ (fun d i => by
    have hadd : cb + (d + 1) = cb + 1 + d := by omega
    simp only [hadd]) 0 b

private theorem openAtDepth_of_closedAt {xs : List Nat} :
    ∀ {t : OpenTerm} (cb : Nat), t.ClosedAt cb → openAtDepth cb xs t = t
  | .bound i, cb, h => by
    dsimp [OpenTermH.ClosedAt] at h
    unfold openAtDepth OpenTermH.mapVars
    have hnot : ¬ (cb ≤ i ∧ i - cb < xs.length) := by omega
    simp [hnot]
  | .free _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app f a, cb, ⟨hf, ha⟩ => congrArg₂ OpenTermH.app (openAtDepth_of_closedAt (t := f) cb hf) (openAtDepth_of_closedAt (t := a) cb ha)
  | .lam t b, cb, ⟨ht, hb⟩ => by
    rw [openAtDepth_lam, openAtDepth_of_closedAt (t := t) cb ht, openAtDepth_of_closedAt (t := b) (cb + 1) hb]
  | .pi t b, cb, ⟨ht, hb⟩ => by
    rw [openAtDepth_pi, openAtDepth_of_closedAt (t := t) cb ht, openAtDepth_of_closedAt (t := b) (cb + 1) hb]
  | .letE t v b, cb, ⟨ht, hv, hb⟩ => by
    rw [openAtDepth_letE, openAtDepth_of_closedAt (t := t) cb ht, openAtDepth_of_closedAt (t := v) cb hv, openAtDepth_of_closedAt (t := b) (cb + 1) hb]
  | .proj o i s, cb, hs => congrArg (OpenTermH.proj o i) (openAtDepth_of_closedAt (t := s) cb hs)

private theorem openAtDepth_closedAt {xs : List Nat} :
    ∀ {t : OpenTerm} (cb : Nat), t.ClosedAt (cb + xs.length) → (openAtDepth cb xs t).ClosedAt cb
  | .bound i, cb, h => by
    dsimp [OpenTermH.ClosedAt] at h
    unfold openAtDepth OpenTermH.mapVars
    by_cases hlt : i < cb
    · have hnot : ¬ (cb ≤ i ∧ i - cb < xs.length) := by omega
      simp [hnot, OpenTermH.ClosedAt, hlt]
    · have hin : cb ≤ i ∧ i - cb < xs.length := by omega
      simp [hin, OpenTermH.ClosedAt]
  | .free _, _, _ | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => trivial
  | .app f a, cb, ⟨hf, ha⟩ => ⟨openAtDepth_closedAt (t := f) cb hf, openAtDepth_closedAt (t := a) cb ha⟩
  | .lam t b, cb, ⟨ht, hb⟩ => by
    rw [openAtDepth_lam]
    exact ⟨openAtDepth_closedAt (t := t) cb ht, openAtDepth_closedAt (t := b) (cb + 1) (by rwa [show cb + 1 + xs.length = cb + xs.length + 1 by omega])⟩
  | .pi t b, cb, ⟨ht, hb⟩ => by
    rw [openAtDepth_pi]
    exact ⟨openAtDepth_closedAt (t := t) cb ht, openAtDepth_closedAt (t := b) (cb + 1) (by rwa [show cb + 1 + xs.length = cb + xs.length + 1 by omega])⟩
  | .letE t v b, cb, ⟨ht, hv, hb⟩ => by
    rw [openAtDepth_letE]
    exact ⟨openAtDepth_closedAt (t := t) cb ht, openAtDepth_closedAt (t := v) cb hv,
      openAtDepth_closedAt (t := b) (cb + 1) (by rwa [show cb + 1 + xs.length = cb + xs.length + 1 by omega])⟩
  | .proj _ _ s, cb, hs => openAtDepth_closedAt (t := s) cb hs

private theorem openAtDepth_lift (amount : Nat) (xs : List Nat) :
    ∀ (d : DExpr SessionHead) (cutoff : Nat),
      (dexprToOpen d).ClosedAt (xs.length + cutoff) →
      openAtDepth (amount + cutoff) xs (dexprToOpen (DExpr.lift amount cutoff d)) =
        openAtDepth cutoff xs (dexprToOpen d)
  | .bound i, cutoff, h => by
    dsimp [dexprToOpen, OpenTerm.ofDExpr, DExpr.lift, openAtDepth, OpenTermH.mapVars, OpenTermH.ClosedAt] at h ⊢
    by_cases hlt : i < cutoff
    · have h1 : ¬ (amount + cutoff ≤ i ∧ i - (amount + cutoff) < xs.length) := by omega
      have h2 : ¬ (cutoff ≤ i ∧ i - cutoff < xs.length) := by omega
      simp [hlt, h1, h2]
    · have h1 : amount + cutoff ≤ i + amount ∧ i + amount - (amount + cutoff) < xs.length := by omega
      have h2 : cutoff ≤ i ∧ i - cutoff < xs.length := by omega
      simp only [hlt, ↓reduceIte, h1, h2]
      refine congrArg OpenTermH.free ?_
      congr 1; omega
  | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app f a, cutoff, ⟨hf, ha⟩ =>
      congrArg₂ OpenTermH.app (openAtDepth_lift amount xs f cutoff hf) (openAtDepth_lift amount xs a cutoff ha)
  | .lam t b, cutoff, ⟨ht, hb⟩ => by
    change openAtDepth (amount + cutoff) xs (.lam _ _) = openAtDepth cutoff xs (.lam _ _)
    rw [openAtDepth_lam, openAtDepth_lam]
    exact congrArg₂ OpenTermH.lam (openAtDepth_lift amount xs t cutoff ht)
      (by simpa [Nat.add_assoc] using openAtDepth_lift amount xs b (cutoff + 1) hb)
  | .pi t b, cutoff, ⟨ht, hb⟩ => by
    change openAtDepth (amount + cutoff) xs (.pi _ _) = openAtDepth cutoff xs (.pi _ _)
    rw [openAtDepth_pi, openAtDepth_pi]
    exact congrArg₂ OpenTermH.pi (openAtDepth_lift amount xs t cutoff ht)
      (by simpa [Nat.add_assoc] using openAtDepth_lift amount xs b (cutoff + 1) hb)
  | .letE t v b, cutoff, ⟨ht, hv, hb⟩ => by
    change openAtDepth (amount + cutoff) xs (.letE _ _ _) = openAtDepth cutoff xs (.letE _ _ _)
    rw [openAtDepth_letE, openAtDepth_letE]
    exact congrArg₃ OpenTermH.letE (openAtDepth_lift amount xs t cutoff ht)
      (openAtDepth_lift amount xs v cutoff hv)
      (by simpa [Nat.add_assoc] using openAtDepth_lift amount xs b (cutoff + 1) hb)
  | .proj o i s, cutoff, hs =>
      congrArg (OpenTermH.proj o i) (openAtDepth_lift amount xs s cutoff hs)

private theorem openAtDepth_append (xs ys : List Nat) :
    ∀ (t : OpenTerm) (cb : Nat),
      openAtDepth cb (xs ++ ys) t =
        openAtDepth cb ys (openAtDepth (cb + ys.length) xs t)
  | .bound i, cb => by
    unfold openAtDepth OpenTermH.mapVars
    simp only [Nat.add_zero]
    by_cases h1 : i < cb
    · have ha : ¬ (cb ≤ i ∧ i - cb < (xs ++ ys).length) := by omega
      have hb : ¬ (cb + ys.length ≤ i ∧ i - (cb + ys.length) < xs.length) := by omega
      have hc : ¬ (cb ≤ i ∧ i - cb < ys.length) := by omega
      simp only [ha, hb, ↓reduceDIte, OpenTermH.mapVars, Nat.add_zero, hc]
    · by_cases h2 : i < cb + ys.length
      · have ha : cb ≤ i ∧ i - cb < (xs ++ ys).length := by simp; omega
        have hb : ¬ (cb + ys.length ≤ i ∧ i - (cb + ys.length) < xs.length) := by omega
        have hc : cb ≤ i ∧ i - cb < ys.length := by omega
        simp only [ha, hb, ↓reduceDIte, OpenTermH.mapVars, Nat.add_zero, hc]
        have hge : xs.length ≤ (xs ++ ys).length - 1 - (i - cb) := by simp; omega
        simp only [List.getElem_append_right hge]
        refine congrArg OpenTermH.free ?_
        congr 1; simp; omega
      · by_cases h3 : i < cb + ys.length + xs.length
        · have ha : cb ≤ i ∧ i - cb < (xs ++ ys).length := by simp; omega
          have hb : cb + ys.length ≤ i ∧ i - (cb + ys.length) < xs.length := by omega
          simp only [ha, hb, Nat.add_zero, and_self, ↓reduceDIte, OpenTermH.mapVars]
          have hlt : (xs ++ ys).length - 1 - (i - cb) < xs.length := by simp; omega
          simp only [List.getElem_append_left hlt]
          refine congrArg OpenTermH.free ?_
          congr 1; simp; omega
        · have ha : ¬ (cb ≤ i ∧ i - cb < (xs ++ ys).length) := by simp; omega
          have hb : ¬ (cb + ys.length ≤ i ∧ i - (cb + ys.length) < xs.length) := by omega
          have hc : ¬ (cb ≤ i ∧ i - cb < ys.length) := by omega
          simp only [ha, hb, ↓reduceDIte, OpenTermH.mapVars, Nat.add_zero, hc]
  | .free _, _ | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, cb => congrArg₂ OpenTermH.app (openAtDepth_append xs ys f cb) (openAtDepth_append xs ys a cb)
  | .lam t b, cb => by
    rw [openAtDepth_lam, openAtDepth_lam, openAtDepth_lam, openAtDepth_append xs ys t cb,
      openAtDepth_append xs ys b (cb + 1), show cb + ys.length + 1 = cb + 1 + ys.length by omega]
  | .pi t b, cb => by
    rw [openAtDepth_pi, openAtDepth_pi, openAtDepth_pi, openAtDepth_append xs ys t cb,
      openAtDepth_append xs ys b (cb + 1), show cb + ys.length + 1 = cb + 1 + ys.length by omega]
  | .letE t v b, cb => by
    rw [openAtDepth_letE, openAtDepth_letE, openAtDepth_letE, openAtDepth_append xs ys t cb,
      openAtDepth_append xs ys v cb, openAtDepth_append xs ys b (cb + 1),
      show cb + ys.length + 1 = cb + 1 + ys.length by omega]
  | .proj o i s, cb => congrArg (OpenTermH.proj o i) (openAtDepth_append xs ys s cb)

/-- `specOpen` on a closed `DExpr` opened at `P_K ++ fieldIds_K` is `OpenTermH.LvlMapEq` to
`DExpr.copyLevels` + `DExpr.instTerms` opened at `P ++ fieldIds_b`. -/
theorem specOpen_lvlMapEq_copyLevels_instTerms
    {kLevels : List Name}
    {ls : List RawUniv} (hlen : ls.length = kLevels.length)
    {np_c k : Nat} {absParams : List (DExpr SessionHead)} (hps : absParams.length = np_c)
    {P : List OpenBinderT} {P_K fieldIds_K fieldIds_b : List Nat}
    (hPK : P_K.length = np_c) (hfk : fieldIds_K.length = k) (hfb : fieldIds_b.length = k)
    (habs_cl : ∀ p ∈ absParams, (dexprToOpen p).ClosedAt P.length)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat)
    (hθ : ∀ q : Fin np_c,
      θ (P_K[q.val]'(by omega)) = some (dexprOpenAt P (absParams[q.val]'(by omega))))
    (hθ_none : ∀ x ∈ fieldIds_K, θ x = none)
    (hfl : ∀ j : Fin k, fl (fieldIds_K[j.val]'(by omega)) = fieldIds_b[j.val]'(by omega))
    {d d_copy : DExpr SessionHead}
    (hd_cl : (dexprToOpen d).ClosedAt (np_c + k))
    (hcopy : DExpr.copyLevels kLevels ls d = some d_copy) :
    OpenTermH.LvlMapEq
      (specOpen kLevels (ls.map ULevel.ofRaw) θ fl
        (openAtDepth 0 (P_K ++ fieldIds_K) (dexprToOpen d)))
      (openAtDepth 0 fieldIds_b (openAtDepth k (P.map Prod.fst)
        (dexprToOpen (DExpr.instTerms absParams k d_copy)))) := by
  have hgo : ∀ (inner : Nat) (d d_copy : DExpr SessionHead),
      (dexprToOpen d).ClosedAt (np_c + k + inner) →
      DExpr.copyLevels kLevels ls d = some d_copy →
      OpenTermH.LvlMapEq
        (specOpen kLevels (ls.map ULevel.ofRaw) θ fl
          (openAtDepth inner (P_K ++ fieldIds_K) (dexprToOpen d)))
        (openAtDepth inner fieldIds_b (openAtDepth (k + inner) (P.map Prod.fst)
          (dexprToOpen (DExpr.instTerms absParams (k + inner) d_copy)))) := by
    intro inner d
    induction d generalizing inner with
    | bound i =>
      intro d_copy hcl hc
      cases hc
      dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at hcl
      by_cases hi1 : i < inner
      · have hL : ¬ (inner + 0 ≤ i ∧ i - (inner + 0) < (P_K ++ fieldIds_K).length) := by omega
        have hR1 : i < k + inner := by omega
        have hR2 : ¬ (k + inner + 0 ≤ i ∧ i - (k + inner + 0) < (P.map Prod.fst).length) := by omega
        have hR3 : ¬ (inner + 0 ≤ i ∧ i - (inner + 0) < fieldIds_b.length) := by omega
        simp only [dexprToOpen, OpenTerm.ofDExpr, DExpr.instTerms, openAtDepth, OpenTermH.mapVars,
          specOpen, hL, hR1, hR2, hR3, ↓reduceDIte]
        exact .bound
      · by_cases hi2 : i < k + inner
        · have hL : inner + 0 ≤ i ∧ i - (inner + 0) < (P_K ++ fieldIds_K).length := by simp; omega
          have hge : P_K.length ≤ (P_K ++ fieldIds_K).length - 1 - (i - (inner + 0)) := by simp; omega
          have hR2 : ¬ (k + inner + 0 ≤ i ∧ i - (k + inner + 0) < (P.map Prod.fst).length) := by omega
          have hR3 : inner + 0 ≤ i ∧ i - (inner + 0) < fieldIds_b.length := by omega
          simp only [dexprToOpen, OpenTerm.ofDExpr, DExpr.instTerms, openAtDepth, OpenTermH.mapVars,
            hL, hi2, hR2, hR3, and_self, ↓reduceDIte, List.getElem_append_right hge, specOpen]
          let j : Fin k := ⟨k - 1 - (i - inner), by omega⟩
          have hjEq : (P_K ++ fieldIds_K).length - 1 - (i - (inner + 0)) - P_K.length = j.val := by
            simp [j, hPK, hfk]; omega
          have hjbEq : fieldIds_b.length - 1 - (i - (inner + 0)) = j.val := by simp [j, hfb]
          simp only [hjEq, hjbEq]
          rw [hθ_none _ (List.getElem_mem (by omega)), hfl j]
          exact .free
        · have hL : inner + 0 ≤ i ∧ i - (inner + 0) < (P_K ++ fieldIds_K).length := by simp; omega
          have hlt : (P_K ++ fieldIds_K).length - 1 - (i - (inner + 0)) < P_K.length := by simp; omega
          have hlt2 : i < k + inner + absParams.length := by omega
          simp only [dexprToOpen, OpenTerm.ofDExpr, DExpr.instTerms, openAtDepth, OpenTermH.mapVars,
            hL, hi2, hlt2, and_self, ↓reduceDIte, List.getElem_append_left hlt, specOpen]
          let q : Fin np_c := ⟨np_c - 1 - (i - (k + inner)), by omega⟩
          have hqL : (P_K ++ fieldIds_K).length - 1 - (i - (inner + 0)) = q.val := by
            simp [q, hPK, hfk]; omega
          have hqR : absParams.length - 1 - (i - (k + inner)) = q.val := by simp [q, hps]
          simp only [hqL, hqR]
          rw [hθ q]
          change OpenTermH.LvlMapEq (dexprOpenAt P (absParams[q.val]'(by omega)))
            (openAtDepth inner fieldIds_b (openAtDepth (k + inner) (P.map Prod.fst)
              (dexprToOpen (DExpr.lift (k + inner) 0 (absParams[q.val]'(by omega))))))
          have hqCl : (dexprToOpen (absParams[q.val]'(by omega))).ClosedAt ((P.map Prod.fst).length + 0) := by
            simpa using habs_cl _ (List.getElem_mem (by omega))
          have hlift := openAtDepth_lift (k + inner) (P.map Prod.fst) (absParams[q.val]'(by omega)) 0 hqCl
          simp only [Nat.add_zero] at hlift
          rw [hlift]
          have hcl0 : (openAtDepth 0 (P.map Prod.fst) (dexprToOpen (absParams[q.val]'(by omega)))).ClosedAt 0 :=
            openAtDepth_closedAt 0 (by simpa using hqCl)
          rw [openAtDepth_of_closedAt inner (openTerm_closedAt_mono (Nat.zero_le inner) hcl0)]
          exact openTermH_lvlMapEq_refl _
    | sort u =>
      intro d_copy _ hc
      simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc
      obtain ⟨⟨u', r⟩, hcu, rfl⟩ := hc
      exact .sort fun φ => (univCopy_lvlEq hlen hcu φ).symm
    | const hd rawUs =>
      intro d_copy hcl hc
      clear hcl
      simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc
      obtain ⟨rawUs', hmap, rfl⟩ := hc
      refine .const ?_
      induction rawUs generalizing rawUs' with
      | nil => cases hmap; exact .nil
      | cons u rest ih =>
        simp only [List.mapM_cons, Bind.bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
          pure, Option.some.injEq] at hmap
        obtain ⟨u', ⟨⟨u₁, r⟩, hcu, rfl⟩, rest', hrest', rfl⟩ := hmap
        exact .cons (fun φ => (univCopy_lvlEq hlen hcu φ).symm) (ih rest' hrest')
    | natLit n => intro d_copy _ hc; cases hc; exact .natLit
    | strLit s => intro d_copy _ hc; cases hc; exact .strLit
    | app f a ihf iha =>
      intro d_copy hcl hc
      simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨f', hcf, a', hca, rfl⟩ := hc
      exact .app (ihf inner f' hcl.1 hcf) (iha inner a' hcl.2 hca)
    | lam t b iht ihb =>
      intro d_copy hcl hc
      simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨t', hct, b', hcb, rfl⟩ := hc
      change OpenTermH.LvlMapEq (specOpen _ _ _ _ (openAtDepth inner _ (.lam _ _)))
        (openAtDepth inner _ (openAtDepth (k + inner) _ (.lam _ _)))
      rw [openAtDepth_lam, openAtDepth_lam, openAtDepth_lam]
      exact .lam (iht inner t' hcl.1 hct)
        (by simpa [Nat.add_assoc] using ihb (inner + 1) b' hcl.2 hcb)
    | pi t b iht ihb =>
      intro d_copy hcl hc
      simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨t', hct, b', hcb, rfl⟩ := hc
      change OpenTermH.LvlMapEq (specOpen _ _ _ _ (openAtDepth inner _ (.pi _ _)))
        (openAtDepth inner _ (openAtDepth (k + inner) _ (.pi _ _)))
      rw [openAtDepth_pi, openAtDepth_pi, openAtDepth_pi]
      exact .pi (iht inner t' hcl.1 hct)
        (by simpa [Nat.add_assoc] using ihb (inner + 1) b' hcl.2 hcb)
    | letE t v b iht ihv ihb =>
      intro d_copy hcl hc
      simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨t', hct, v', hcv, b', hcb, rfl⟩ := hc
      change OpenTermH.LvlMapEq (specOpen _ _ _ _ (openAtDepth inner _ (.letE _ _ _)))
        (openAtDepth inner _ (openAtDepth (k + inner) _ (.letE _ _ _)))
      rw [openAtDepth_letE, openAtDepth_letE, openAtDepth_letE]
      exact .letE (iht inner t' hcl.1 hct) (ihv inner v' hcl.2.1 hcv)
        (by simpa [Nat.add_assoc] using ihb (inner + 1) b' hcl.2.2 hcb)
    | proj o i s ihs =>
      intro d_copy hcl hc
      simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc
      obtain ⟨s', hcs, rfl⟩ := hc
      exact .proj (ihs inner s' hcl hcs)
  exact hgo 0 d d_copy (by simpa using hd_cl) hcopy

private theorem localMapT_castSucc_eq {xs : List Nat} {n k : Nat} (hxs : xs.length = n) :
    (fun y => (localMapT xs (n + k) y).map Fin.castSucc) = localMapT xs (n + k + 1) := by
  funext y
  unfold localMapT
  cases hidx : xs.idxOf? y with
  | none => rfl
  | some i =>
    have hi : i < xs.length := (List.idxOf?_eq_some_iff.mp hidx).1
    have hi1 : i < n + k := by omega
    have hi2 : i < n + k + 1 := by omega
    simp [hi1, hi2]

/-- Closing/opening bridge on `Reads`: reading a closed `DExpr` with `φ = fun _ => none` is
equivalent to reading `openAtDepth 0 xs (dexprToOpen d)` with `localMapT xs n`. -/
theorem reads_openAtDepth_iff {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {ps : List Name} (hnd : ps.Nodup) (priv : Nat → Name)
    {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {xs : List Nat}
    (hxs : xs.length = n) (hndXs : xs.Nodup)
    {d : DExpr SessionHead} (hd_cl : (dexprToOpen d).ClosedAt n)
    {e : Expr ζ ps.length n} :
    Reads E .all ρ ps hnd Ξ (fun _ => none) (dexprToTerm priv d) e ↔
      Reads E .all ρ ps hnd Ξ (localMapT xs n) ((openAtDepth 0 xs (dexprToOpen d)).close priv) e := by
  have hgo : ∀ (cb : Nat) (d : DExpr SessionHead) {m' : Nat} (Ξ' : LocalContext ζ ps.length (n + cb) m')
      (e' : Expr ζ ps.length (n + cb)),
      (dexprToOpen d).ClosedAt (n + cb) →
      (Reads E .all ρ ps hnd Ξ' (fun _ => none) (dexprToTerm priv d) e' ↔
        Reads E .all ρ ps hnd Ξ' (localMapT xs (n + cb))
          ((openAtDepth cb xs (dexprToOpen d)).close priv) e') := by
    intro cb d
    induction d generalizing cb with
    | bound i =>
      intro m' Ξ' e' hcl
      dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt] at hcl
      by_cases hi : i < cb
      · have hnot : ¬ (cb + 0 ≤ i ∧ i - (cb + 0) < xs.length) := by omega
        simp only [dexprToTerm, dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars,
          hnot, ↓reduceDIte, OpenTerm.close]
        constructor <;> intro hr <;> cases hr with | bound hlt => exact .bound hlt
      · have hin : cb + 0 ≤ i ∧ i - (cb + 0) < xs.length := by omega
        simp only [dexprToTerm, dexprToOpen, OpenTerm.ofDExpr, openAtDepth, OpenTermH.mapVars,
          hin, OpenTerm.close]
        have hidx : xs.idxOf? (xs[xs.length - 1 - (i - (cb + 0))]'(by omega)) =
            some (xs.length - 1 - (i - (cb + 0))) :=
          List.idxOf?_eq_some_iff.mpr ⟨by omega, rfl, fun j hj heq => by
            have := (List.Nodup.getElem_inj_iff hndXs).mp heq; omega⟩
        have hlm : localMapT xs (n + cb) (xs[xs.length - 1 - (i - (cb + 0))]'(by omega)) =
            some ⟨n + cb - 1 - i, by omega⟩ := by
          unfold localMapT
          rw [hidx]
          have hlt : xs.length - 1 - (i - (cb + 0)) < n + cb := by omega
          simp only [hlt, ↓reduceDIte, Option.some.injEq]
          exact Fin.ext (by dsimp only; omega)
        constructor
        · intro hr
          cases hr with
          | bound _ => exact .free hlm
        · intro hr
          cases hr with
          | free hf =>
            rw [hlm] at hf; injection hf with hv; subst hv
            exact .bound hcl
    | sort u =>
      intro m' Ξ' e' _
      constructor <;> intro hr <;> cases hr with | sort hu => exact .sort hu
    | const hd us =>
      intro m' Ξ' e' _
      constructor <;> intro hr <;> cases hr with | const hls hhd => exact .const hls hhd
    | natLit k =>
      intro m' Ξ' e' _
      constructor <;> intro hr <;> cases hr with | natLit hl => exact .natLit hl
    | strLit s =>
      intro m' Ξ' e' _
      constructor <;> intro hr <;> cases hr with | strLit hl => exact .strLit hl
    | app f a ihf iha =>
      intro m' Ξ' e' hcl
      constructor
      · intro hr; cases hr with | app hf ha => exact .app ((ihf cb Ξ' _ hcl.1).mp hf) ((iha cb Ξ' _ hcl.2).mp ha)
      · intro hr; cases hr with | app hf ha => exact .app ((ihf cb Ξ' _ hcl.1).mpr hf) ((iha cb Ξ' _ hcl.2).mpr ha)
    | lam t b iht ihb =>
      intro m' Ξ' e' hcl
      have hnone : liftFree (fun _ : Nat => (none : Option (Var (n + cb)))) = fun _ => none := rfl
      have hlm : liftFree (localMapT xs (n + cb)) = localMapT xs (n + cb + 1) :=
        localMapT_castSucc_eq hxs
      change Reads E .all ρ ps hnd Ξ' (fun _ => none) (.lam _ _) e' ↔
        Reads E .all ρ ps hnd Ξ' (localMapT xs (n + cb)) ((openAtDepth cb xs (.lam _ _)).close priv) e'
      rw [openAtDepth_lam]
      constructor
      · intro hr
        cases hr with
        | lam hA hb =>
          rw [hnone] at hb
          refine .lam ((iht cb Ξ' _ hcl.1).mp hA) ?_
          rw [hlm]
          exact (ihb (cb + 1) _ _ hcl.2).mp hb
      · intro hr
        cases hr with
        | lam hA hb =>
          rw [hlm] at hb
          refine .lam ((iht cb Ξ' _ hcl.1).mpr hA) ?_
          rw [hnone]
          exact (ihb (cb + 1) _ _ hcl.2).mpr hb
    | pi t b iht ihb =>
      intro m' Ξ' e' hcl
      have hnone : liftFree (fun _ : Nat => (none : Option (Var (n + cb)))) = fun _ => none := rfl
      have hlm : liftFree (localMapT xs (n + cb)) = localMapT xs (n + cb + 1) :=
        localMapT_castSucc_eq hxs
      change Reads E .all ρ ps hnd Ξ' (fun _ => none) (.pi _ _) e' ↔
        Reads E .all ρ ps hnd Ξ' (localMapT xs (n + cb)) ((openAtDepth cb xs (.pi _ _)).close priv) e'
      rw [openAtDepth_pi]
      constructor
      · intro hr
        cases hr with
        | pi hA hb =>
          rw [hnone] at hb
          refine .pi ((iht cb Ξ' _ hcl.1).mp hA) ?_
          rw [hlm]
          exact (ihb (cb + 1) _ _ hcl.2).mp hb
      · intro hr
        cases hr with
        | pi hA hb =>
          rw [hlm] at hb
          refine .pi ((iht cb Ξ' _ hcl.1).mpr hA) ?_
          rw [hnone]
          exact (ihb (cb + 1) _ _ hcl.2).mpr hb
    | letE t v b iht ihv ihb =>
      intro m' Ξ' e' hcl
      have hnone : liftFree (fun _ : Nat => (none : Option (Var (n + cb)))) = fun _ => none := rfl
      have hlm : liftFree (localMapT xs (n + cb)) = localMapT xs (n + cb + 1) :=
        localMapT_castSucc_eq hxs
      change Reads E .all ρ ps hnd Ξ' (fun _ => none) (.letE _ _ _) e' ↔
        Reads E .all ρ ps hnd Ξ' (localMapT xs (n + cb)) ((openAtDepth cb xs (.letE _ _ _)).close priv) e'
      rw [openAtDepth_letE]
      constructor
      · intro hr
        cases hr with
        | letE hA hv hb =>
          rw [hnone] at hb
          refine .letE ((iht cb Ξ' _ hcl.1).mp hA) ((ihv cb Ξ' _ hcl.2.1).mp hv) ?_
          rw [hlm]
          exact (ihb (cb + 1) _ _ hcl.2.2).mp hb
      · intro hr
        cases hr with
        | letE hA hv hb =>
          rw [hlm] at hb
          refine .letE ((iht cb Ξ' _ hcl.1).mpr hA) ((ihv cb Ξ' _ hcl.2.1).mpr hv) ?_
          rw [hnone]
          exact (ihb (cb + 1) _ _ hcl.2.2).mpr hb
    | proj o i s ihs =>
      intro m' Ξ' e' hcl
      constructor
      · intro hr
        cases hr with
        | proj hco hdec huniq hlt hfi hs hsty hok hgp =>
          exact .proj hco hdec huniq hlt hfi ((ihs cb Ξ' _ hcl).mp hs) hsty hok hgp
      · intro hr
        cases hr with
        | proj hco hdec huniq hlt hfi hs hsty hok hgp =>
          exact .proj hco hdec huniq hlt hfi ((ihs cb Ξ' _ hcl).mpr hs) hsty hok hgp
  exact hgo 0 d Ξ e hd_cl

/-- Closing does not depend on the private names for a term without a private head. -/
theorem OpenTerm.close_congr {priv₁ priv₂ : Nat → Name} {x : OpenTerm}
    (h : ∀ a, OpenTerm.mentions [SessionHead.priv a] x = false) : x.close priv₁ = x.close priv₂ := by
  induction x with
  | bound _ | free _ | sort _ | natLit _ | strLit _ => rfl
  | const hd us =>
    cases hd with
    | name _ => rfl
    | priv a => have ha := h a; simp [OpenTerm.mentions] at ha
  | app f a ihf iha =>
    exact congrArg₂ Term.app
      (ihf fun k => (Bool.or_eq_false_iff.mp (h k)).1)
      (iha fun k => (Bool.or_eq_false_iff.mp (h k)).2)
  | lam t b iht ihb =>
    exact congrArg₂ Term.lam
      (iht fun k => (Bool.or_eq_false_iff.mp (h k)).1)
      (ihb fun k => (Bool.or_eq_false_iff.mp (h k)).2)
  | pi t b iht ihb =>
    exact congrArg₂ Term.pi
      (iht fun k => (Bool.or_eq_false_iff.mp (h k)).1)
      (ihb fun k => (Bool.or_eq_false_iff.mp (h k)).2)
  | letE t v b iht ihv ihb =>
    exact congrArg₃ Term.letE
      (iht fun k => (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (h k)).1).1)
      (ihv fun k => (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp (h k)).1).2)
      (ihb fun k => (Bool.or_eq_false_iff.mp (h k)).2)
  | proj o i s ihs =>
    cases o with
    | name _ =>
      exact congrArg (Term.proj _ i) (ihs fun k => (Bool.or_eq_false_iff.mp (h k)).2)
    | priv a => have ha := h a; simp [OpenTerm.mentions] at ha

private theorem univCopy_total {ps : List Name} {ls : List RawUniv} (hlen : ls.length = ps.length) :
    ∀ u : RawUniv, ∃ u' r, univCopy ps ls u = some (u', r)
  | .zero => ⟨.zero, false, rfl⟩
  | .param p => by
    unfold univCopy
    cases hidx : ps.idxOf? p with
    | none => exact ⟨.param p, false, rfl⟩
    | some i =>
      have hi : i < ps.length := (List.idxOf?_eq_some_iff.mp hidx).1
      have hil : i < ls.length := by omega
      exact ⟨ls[i], true, by simp [List.getElem?_eq_getElem hil]⟩
  | .succ a => by
    obtain ⟨a', r, ha⟩ := univCopy_total hlen a
    exact ⟨if r then .succ a' else .succ a, r, by cases r <;> simp [univCopy, ha]⟩
  | .max a b => by
    obtain ⟨a', ra, ha⟩ := univCopy_total hlen a
    obtain ⟨b', rb, hb⟩ := univCopy_total hlen b
    exact ⟨if ra || rb then univMkMax a' b' else .max a b, ra || rb, by cases ra <;> cases rb <;> simp [univCopy, ha, hb]⟩
  | .imax a b => by
    obtain ⟨a', ra, ha⟩ := univCopy_total hlen a
    obtain ⟨b', rb, hb⟩ := univCopy_total hlen b
    exact ⟨if ra || rb then univMkImax a' b' else .imax a b, ra || rb, by cases ra <;> cases rb <;> simp [univCopy, ha, hb]⟩

private theorem dexpr_copyLevels_total {ps : List Name} {ls : List RawUniv} (hlen : ls.length = ps.length) :
    ∀ d : DExpr SessionHead, ∃ d', DExpr.copyLevels ps ls d = some d'
  | .bound i => ⟨.bound i, rfl⟩
  | .sort u => by
    obtain ⟨u', r, hu⟩ := univCopy_total hlen u
    exact ⟨.sort u', by simp [DExpr.copyLevels, hu]⟩
  | .const hd us => by
    have hmap : ∀ ws : List RawUniv, ∃ ws', ws.mapM (fun u => (univCopy ps ls u).map (·.1)) = some ws' := by
      intro ws; induction ws with
      | nil => exact ⟨[], rfl⟩
      | cons w rest ih =>
        obtain ⟨w', r, hw⟩ := univCopy_total hlen w
        obtain ⟨rest', hr⟩ := ih
        exact ⟨w' :: rest', by simp [List.mapM_cons, hw, hr]⟩
    obtain ⟨us', hus'⟩ := hmap us
    exact ⟨.const hd us', by simp [DExpr.copyLevels, hus']⟩
  | .app f a => by
    obtain ⟨f', hf⟩ := dexpr_copyLevels_total hlen f
    obtain ⟨a', ha⟩ := dexpr_copyLevels_total hlen a
    exact ⟨.app f' a', by simp [DExpr.copyLevels, hf, ha]⟩
  | .lam t b => by
    obtain ⟨t', ht⟩ := dexpr_copyLevels_total hlen t
    obtain ⟨b', hb⟩ := dexpr_copyLevels_total hlen b
    exact ⟨.lam t' b', by simp [DExpr.copyLevels, ht, hb]⟩
  | .pi t b => by
    obtain ⟨t', ht⟩ := dexpr_copyLevels_total hlen t
    obtain ⟨b', hb⟩ := dexpr_copyLevels_total hlen b
    exact ⟨.pi t' b', by simp [DExpr.copyLevels, ht, hb]⟩
  | .letE t v b => by
    obtain ⟨t', ht⟩ := dexpr_copyLevels_total hlen t
    obtain ⟨v', hv⟩ := dexpr_copyLevels_total hlen v
    obtain ⟨b', hb⟩ := dexpr_copyLevels_total hlen b
    exact ⟨.letE t' v' b', by simp [DExpr.copyLevels, ht, hv, hb]⟩
  | .proj o i s => by
    obtain ⟨s', hs⟩ := dexpr_copyLevels_total hlen s
    exact ⟨.proj o i s', by simp [DExpr.copyLevels, hs]⟩
  | .natLit k => ⟨.natLit k, rfl⟩
  | .strLit s => ⟨.strLit s, rfl⟩

/-- Copying levels preserves closure at the same binder depth. -/
theorem dexpr_closedAt_copyLevels {ps : List Name} {ls : List RawUniv} :
    ∀ {d d' : DExpr SessionHead} {n : Nat},
      (dexprToOpen d).ClosedAt n → DExpr.copyLevels ps ls d = some d' → (dexprToOpen d').ClosedAt n := by
  intro d; induction d with
  | bound _ | natLit _ | strLit _ =>
    intro _ _ hcl hc; simp only [DExpr.copyLevels, Option.some.injEq] at hc; subst hc; exact hcl
  | sort _ =>
    intro _ _ _ hc; simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc; obtain ⟨_, _, rfl⟩ := hc; trivial
  | const _ _ =>
    intro _ _ _ hc; simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc; obtain ⟨_, _, rfl⟩ := hc; trivial
  | app _ _ ih1 ih2 =>
    intro _ _ ⟨h1, h2⟩ hc
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, hc1, _, hc2, rfl⟩ := hc; exact ⟨ih1 h1 hc1, ih2 h2 hc2⟩
  | lam _ _ ih1 ih2 | pi _ _ ih1 ih2 =>
    intro _ _ ⟨h1, h2⟩ hc
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, hc1, _, hc2, rfl⟩ := hc; exact ⟨ih1 h1 hc1, ih2 h2 hc2⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    intro _ _ ⟨h1, h2, h3⟩ hc
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, hc1, _, hc2, _, hc3, rfl⟩ := hc; exact ⟨ih1 h1 hc1, ih2 h2 hc2, ih3 h3 hc3⟩
  | proj _ _ _ ih =>
    intro _ _ h1 hc
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at hc
    obtain ⟨w, hc1, rfl⟩ := hc
    exact ih (d' := w) h1 hc1

private theorem dexpr_lift_closedAt {np : Nat} (amount : Nat) :
    ∀ (d : DExpr SessionHead) (cutoff : Nat),
      (dexprToOpen d).ClosedAt (np + cutoff) →
      (dexprToOpen (DExpr.lift amount cutoff d)).ClosedAt (np + amount + cutoff)
  | .bound i, cutoff, h => by
    dsimp [dexprToOpen, OpenTerm.ofDExpr, DExpr.lift, OpenTermH.ClosedAt] at h ⊢
    split <;> omega
  | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => trivial
  | .app f a, cutoff, ⟨hf, ha⟩ => ⟨dexpr_lift_closedAt amount f cutoff hf, dexpr_lift_closedAt amount a cutoff ha⟩
  | .lam t b, cutoff, ⟨ht, hb⟩ => ⟨dexpr_lift_closedAt amount t cutoff ht, dexpr_lift_closedAt amount b (cutoff + 1) hb⟩
  | .pi t b, cutoff, ⟨ht, hb⟩ => ⟨dexpr_lift_closedAt amount t cutoff ht, dexpr_lift_closedAt amount b (cutoff + 1) hb⟩
  | .letE t v b, cutoff, ⟨ht, hv, hb⟩ =>
      ⟨dexpr_lift_closedAt amount t cutoff ht, dexpr_lift_closedAt amount v cutoff hv, dexpr_lift_closedAt amount b (cutoff + 1) hb⟩
  | .proj _ _ s, cutoff, hs => dexpr_lift_closedAt amount s cutoff hs

private theorem dexpr_instTerms_closedAt {np : Nat} {ds : List (DExpr SessionHead)}
    (hds : ∀ p ∈ ds, (dexprToOpen p).ClosedAt np) :
    ∀ (d : DExpr SessionHead) (depth : Nat),
      (dexprToOpen d).ClosedAt (ds.length + depth) →
      (dexprToOpen (DExpr.instTerms ds depth d)).ClosedAt (np + depth)
  | .bound i, depth, h => by
    dsimp [dexprToOpen, OpenTerm.ofDExpr, DExpr.instTerms, OpenTermH.ClosedAt] at h ⊢
    split
    · dsimp [dexprToOpen, OpenTerm.ofDExpr, OpenTermH.ClosedAt]; omega
    · split
      · exact dexpr_lift_closedAt depth _ 0 (by simpa using hds _ (List.getElem_mem _))
      · omega
  | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => trivial
  | .app f a, depth, ⟨hf, ha⟩ => ⟨dexpr_instTerms_closedAt hds f depth hf, dexpr_instTerms_closedAt hds a depth ha⟩
  | .lam t b, depth, ⟨ht, hb⟩ => ⟨dexpr_instTerms_closedAt hds t depth ht, dexpr_instTerms_closedAt hds b (depth + 1) hb⟩
  | .pi t b, depth, ⟨ht, hb⟩ => ⟨dexpr_instTerms_closedAt hds t depth ht, dexpr_instTerms_closedAt hds b (depth + 1) hb⟩
  | .letE t v b, depth, ⟨ht, hv, hb⟩ =>
      ⟨dexpr_instTerms_closedAt hds t depth ht, dexpr_instTerms_closedAt hds v depth hv, dexpr_instTerms_closedAt hds b (depth + 1) hb⟩
  | .proj _ _ s, depth, hs => dexpr_instTerms_closedAt hds s depth hs

private theorem ulevel_subst_paramsIn {kLevels psB : List Name} {us : List ULevel}
    (hus : ∀ u ∈ us, u.ParamsIn psB) (hlen : us.length = kLevels.length) :
    ∀ {l : ULevel}, l.ParamsIn kLevels → (l.subst kLevels us).ParamsIn psB
  | .zero, _ => trivial
  | .succ a, h => ulevel_subst_paramsIn (l := a) hus hlen h
  | .max a b, ⟨ha, hb⟩ => ⟨ulevel_subst_paramsIn (l := a) hus hlen ha, ulevel_subst_paramsIn (l := b) hus hlen hb⟩
  | .imax a b, ⟨ha, hb⟩ => ⟨ulevel_subst_paramsIn (l := a) hus hlen ha, ulevel_subst_paramsIn (l := b) hus hlen hb⟩
  | .param n, h => by
    simp only [ULevel.subst]
    cases hidx : kLevels.idxOf? n with
    | none => exact absurd h (List.idxOf?_eq_none_iff.mp hidx)
    | some i =>
      have hi : i < kLevels.length := (List.idxOf?_eq_some_iff.mp hidx).1
      have hiu : i < us.length := by omega
      simp only [List.getElem?_eq_getElem hiu, Option.getD_some]
      exact hus _ (List.getElem_mem hiu)

private theorem openAtDepth_levelsIn {ps : List Name} {priv : Nat → Name} {xs : List Nat} :
    ∀ {t : OpenTerm} (cb : Nat), Term.LevelsIn ps (t.close priv) → Term.LevelsIn ps ((openAtDepth cb xs t).close priv)
  | .bound i, cb, _ => by unfold openAtDepth OpenTermH.mapVars; split <;> trivial
  | .free _, _, _ | .natLit _, _, _ | .strLit _, _, _ => trivial
  | .sort _, _, h | .const _ _, _, h => h
  | .app f a, cb, ⟨hf, ha⟩ => ⟨openAtDepth_levelsIn (t := f) cb hf, openAtDepth_levelsIn (t := a) cb ha⟩
  | .lam t b, cb, ⟨ht, hb⟩ => by rw [openAtDepth_lam]; exact ⟨openAtDepth_levelsIn (t := t) cb ht, openAtDepth_levelsIn (t := b) (cb + 1) hb⟩
  | .pi t b, cb, ⟨ht, hb⟩ => by rw [openAtDepth_pi]; exact ⟨openAtDepth_levelsIn (t := t) cb ht, openAtDepth_levelsIn (t := b) (cb + 1) hb⟩
  | .letE t v b, cb, ⟨ht, hv, hb⟩ => by
    rw [openAtDepth_letE]; exact ⟨openAtDepth_levelsIn (t := t) cb ht, openAtDepth_levelsIn (t := v) cb hv, openAtDepth_levelsIn (t := b) (cb + 1) hb⟩
  | .proj _ _ s, cb, hs => openAtDepth_levelsIn (t := s) cb hs

private theorem openAtDepth_dexpr_scoped {xs : List Nat} :
    ∀ (d : DExpr SessionHead) (cb : Nat), ScopedT xs (openAtDepth cb xs (dexprToOpen d))
  | .bound i, cb => by
    unfold dexprToOpen OpenTerm.ofDExpr openAtDepth OpenTermH.mapVars
    split
    · exact List.getElem_mem _
    · trivial
  | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => trivial
  | .app f a, cb => ⟨openAtDepth_dexpr_scoped f cb, openAtDepth_dexpr_scoped a cb⟩
  | .lam t b, cb => by
    change ScopedT xs (openAtDepth cb xs (.lam (dexprToOpen t) (dexprToOpen b)))
    rw [openAtDepth_lam]
    exact ⟨openAtDepth_dexpr_scoped t cb, openAtDepth_dexpr_scoped b (cb + 1)⟩
  | .pi t b, cb => by
    change ScopedT xs (openAtDepth cb xs (.pi (dexprToOpen t) (dexprToOpen b)))
    rw [openAtDepth_pi]
    exact ⟨openAtDepth_dexpr_scoped t cb, openAtDepth_dexpr_scoped b (cb + 1)⟩
  | .letE t v b, cb => by
    change ScopedT xs (openAtDepth cb xs (.letE (dexprToOpen t) (dexprToOpen v) (dexprToOpen b)))
    rw [openAtDepth_letE]
    exact ⟨openAtDepth_dexpr_scoped t cb, openAtDepth_dexpr_scoped v cb, openAtDepth_dexpr_scoped b (cb + 1)⟩
  | .proj _ _ s, cb => openAtDepth_dexpr_scoped s cb

private theorem specOpen_levelsIn {kLevels psB : List Name} {us : List ULevel}
    {θ : Nat → Option OpenTerm} {fl : Nat → Nat} {priv : Nat → Name} {xs : List Nat}
    (hus : ∀ u ∈ us, u.ParamsIn psB) (hlen : us.length = kLevels.length)
    (hθ : ∀ x ∈ xs, ∀ p, θ x = some p → Term.LevelsIn psB (p.close priv)) :
    ∀ {t : OpenTerm}, ScopedT xs t → Term.LevelsIn kLevels (t.close priv) →
      Term.LevelsIn psB ((specOpen kLevels us θ fl t).close priv)
  | .bound _, _, _ | .natLit _, _, _ | .strLit _, _, _ => trivial
  | .free x, hsc, _ => by
    dsimp only [specOpen]
    cases h : θ x with
    | none => trivial
    | some p => exact hθ x hsc p h
  | .sort _, _, h => ulevel_subst_paramsIn hus hlen h
  | .const _ ls, _, h => by
    intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    exact ulevel_subst_paramsIn hus hlen (h l₀ hl₀)
  | .app f a, ⟨sf, sa⟩, ⟨hf, ha⟩ =>
      ⟨specOpen_levelsIn (t := f) hus hlen hθ sf hf, specOpen_levelsIn (t := a) hus hlen hθ sa ha⟩
  | .lam t b, ⟨st, sb⟩, ⟨ht, hb⟩ =>
      ⟨specOpen_levelsIn (t := t) hus hlen hθ st ht, specOpen_levelsIn (t := b) hus hlen hθ sb hb⟩
  | .pi t b, ⟨st, sb⟩, ⟨ht, hb⟩ =>
      ⟨specOpen_levelsIn (t := t) hus hlen hθ st ht, specOpen_levelsIn (t := b) hus hlen hθ sb hb⟩
  | .letE t v b, ⟨st, sv, sb⟩, ⟨ht, hv, hb⟩ =>
      ⟨specOpen_levelsIn (t := t) hus hlen hθ st ht, specOpen_levelsIn (t := v) hus hlen hθ sv hv,
       specOpen_levelsIn (t := b) hus hlen hθ sb hb⟩
  | .proj _ _ s, ss, hs => specOpen_levelsIn (t := s) hus hlen hθ ss hs

private theorem ctx_instL_cast_exp {ζ : Sigs} {ℓ₁ ℓ₂ ℓ₃ a b : Nat} (h : ℓ₁ = ℓ₂)
    (Γ : Ctx ζ ℓ₂ a b) (us : Fin ℓ₂ → Level ℓ₃) : (h ▸ Γ){h ▸ us} = Γ{us} := by
  subst h; rfl

private theorem localTeleInstL_ofCtx_exp {ζ : Sigs} {ℓ₁ ℓ₂ n : Nat}
    (us : Param ℓ₁ → Level ℓ₂) (Γ : Ctx ζ ℓ₁ 0 n) :
    localTeleInstL us (LocalContext.ofCtx Γ) = LocalContext.ofCtx (Γ{us}) := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih => exact congrArg (fun Ξ => LocalContext.snocVar Ξ _) ih

private theorem localTeleMap_ofCtx_exp {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) {ℓ n : Nat}
    (Γ : Ctx ζ₁ ℓ 0 n) :
    localTeleMap pre (LocalContext.ofCtx Γ) = LocalContext.ofCtx (Γ.map pre) := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih => exact congrArg (fun Ξ => LocalContext.snocVar Ξ _) ih

start_proof specOpen_reads_parts {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) {kLevels : List Name} (hndK : kLevels.Nodup)
    (hkl : kLevels.length = (bev.entry a).J.nlevels)
    (hus : List.Forall₂ (ULevel.Denotes syn.universes)
      ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw)
      (List.ofFn fun j => (bev.entry a).us (j.cast hkl)))
    {k : Nat} {Δ_K : Ctx P.ζ (bev.entry a).J.nlevels (bev.entry a).J.nparams ((bev.entry a).J.nparams + k)}
    (hΔ_K : TeleWF P.E (fun _ => True) (P.E.get (bev.entry a).η).block.params Δ_K)
    {d : DExpr SessionHead}
    (hd_cl : (dexprToOpen d).ClosedAt ((bev.entry a).J.nparams + k))
    (hd_lvl : Term.LevelsIn kLevels (dexprToTerm bev.priv d))
    {e_K T_K : Expr P.ζ kLevels.length ((bev.entry a).J.nparams + k)}
    {P_K fieldIds_K fieldIds_b : List Nat} (hPK : P_K.length = (bev.entry a).J.nparams)
    (hfk : fieldIds_K.length = k) (hfb : fieldIds_b.length = k)
    (hnd_K : (P_K ++ fieldIds_K).Nodup) (hnd_b : (syn.P.map Prod.fst ++ fieldIds_b).Nodup)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat)
    (hθ : ∀ q : Fin (bev.entry a).J.nparams,
      θ (P_K[q.val]'(by omega)) = some (dexprOpenAt syn.P ((syn.registry[a]).key.abstractedParams[q.val]'(by
        have h := (bev.reads.2.2.2.2.2.1 a).2.2.1; simp only [List.length_map] at h; omega))))
    (hθ_none : ∀ x ∈ fieldIds_K, θ x = none)
    (hfl : ∀ j : Fin k, fl (fieldIds_K[j.val]'(by omega)) = fieldIds_b[j.val]'(by omega))
    (hrK : Reads P.E .all P.ρ kLevels hndK
      (LocalContext.ofCtx (hkl ▸ ((P.E.get (bev.entry a).η).block.params ++ Δ_K)))
      (localMapT (P_K ++ fieldIds_K) ((bev.entry a).J.nparams + k))
      ((openAtDepth 0 (P_K ++ fieldIds_K) (dexprToOpen d)).close bev.priv) e_K)
    (hty : P.E[hkl ▸ ((P.E.get (bev.entry a).η).block.params ++ Δ_K)] ⊢ e_K : T_K) :
    let e := bev.entry a
    let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
    let Ξ_pub := LocalContext.ofCtx
      (bev.fe.paramsUp b.types.length ++ Ctx.substN e.d k ((Δ_K.map prePub){e.us}))
    let Ξ_def := localTeleMap (pubToDefAux P b syn bev).sigs Ξ_pub
    let t_spec := specOpen kLevels ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw) θ fl
      (openAtDepth 0 (P_K ++ fieldIds_K) (dexprToOpen d))
    Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ_def
      (localMapT (syn.P.map Prod.fst ++ fieldIds_b) (bev.fe.np + k))
      (t_spec.close bev.priv)
      ((((e_K.map prePub){hkl ▸ e.us}).subst (Subst.liftN e.d k)).map (pubToDefAux P b syn bev).sigs) := by
  intro e prePub Ξ_pub Ξ_def t_spec
  let prePubEnv := axEnvPrefix P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
    b.types.length (Nat.le_refl _)
  have hprePubSigs : prePubEnv.sigs = prePub :=
    axEnvPrefix_sigs P.E (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
      b.types.length (Nat.le_refl _)
  have hpubExt : Roles.Extends P.ρ (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh) prePubEnv :=
    axRoles_extends P.ρ (fun s : Fin b.types.length => bev.fe.A (Fin.castAdd syn.registry.length s))
      (primNamesFn b) (primNamesFn_inj bev.primNames_nodup)
      (fun s => coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s)))
      b.types.length (Nat.le_refl _)
  -- Step 1: Close `hrK` via `reads_openAtDepth_iff`
  have hrK0 := (reads_openAtDepth_iff hndK bev.priv (by simp [hPK, hfk]) hnd_K hd_cl).mpr hrK
  -- Step 2: `copyLevels` on `d`
  have hlen_raw : (syn.registry[a]).key.rawLevels.length = kLevels.length := by
    have h := hus.length_eq; simp at h; exact h
  have hus_fn : ∀ i : Fin kLevels.length,
      ULevel.Denotes syn.universes (ULevel.ofRaw ((syn.registry[a]).key.rawLevels[i.val]'(by omega)))
        ((hkl ▸ e.us) i) := fun i => by
    have hget := (List.forall₂_iff_get.mp hus).2 i.val
      (by simp only [List.length_map, Fin.getElem_fin] at hlen_raw ⊢; omega) (by simp)
    simp only [Fin.getElem_fin] at hget
    have heq : (hkl ▸ e.us) i = e.us (i.cast hkl) := by
      have hcast : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂) (f : Fin n₂ → Level syn.universes.length) (x : Fin n₁),
          (h ▸ f) x = f (x.cast h) := fun h _ _ => by subst h; rfl
      exact hcast hkl e.us i
    simpa [heq, Fin.getElem_fin] using hget
  obtain ⟨d_copy, hcopy⟩ := dexpr_copyLevels_total hlen_raw d
  -- Step 3: `reads_copyLevels`
  have hr1 := reads_copyLevels hndK bev.universes_nodup bev.priv hlen_raw hus_fn hcopy hrK0
  rw [localTeleInstL_ofCtx_exp, ctx_instL_cast_exp hkl] at hr1
  -- Step 4: Lift `hr1` and `hty` to `bev.fe.pubEnv`
  have hr2 := Reads.map hpubExt hr1
  rw [localTeleMap_ofCtx_exp, hprePubSigs, Expr.map_instL] at hr2
  have hty1 : P.E[((P.E.get e.η).block.params ++ Δ_K){e.us}] ⊢ e_K{hkl ▸ e.us} : T_K{hkl ▸ e.us} := by
    have h := hty.instLevel (hkl ▸ e.us)
    rwa [ctx_instL_cast_exp hkl] at h
  have hty2 : bev.fe.pubEnv[(((P.E.get e.η).block.params ++ Δ_K){e.us}).map prePub] ⊢
      (e_K.map prePub){hkl ▸ e.us} : (T_K.map prePub){hkl ▸ e.us} := by
    have h := hty1.map prePubEnv
    rw [hprePubSigs, Expr.map_instL, Expr.map_instL] at h
    exact h
  clear * - hd_cl hlen_raw hPK hfk hfb hcopy hus hd_lvl hθ hθ_none hfl hnd_b hlay hΔ_K hr2 hty2 hprePubSigs

resume_proof specOpen_reads_parts := by
  -- Step 5: `reads_instTerms` in `bev.fe.pubEnv`
  obtain ⟨_, _, hargsLen, hargsRd⟩ := bev.reads.2.2.2.2.2.1 a
  have hdsLen : (syn.registry[a]).key.abstractedParams.length = e.J.nparams := by
    simpa [List.length_map] using hargsLen
  have hpubWF := bev.fe.pubEnv_envWF P.wf
  have hΓ_base : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ ok := by
    have hm := (bev.fe.params_wf.map prePubEnv).appendCtxWF .nil
    rw [hprePubSigs] at hm
    simpa [Leap.SessionTheory.FormerEv.paramsUp] using hm
  have hblkPub : (bev.fe.pubEnv.get (e.η.map prePub)).block = (P.E.get e.η).block.map prePub := by
    have h := Env.get_map prePubEnv e.η
    rw [hprePubSigs] at h
    rw [h]; cases P.E.get e.η; rfl
  have hdwf : bev.fe.pubEnv[bev.fe.paramsUp b.types.length] ⊢ e.d ⊣
      (((P.E.get e.η).block.params.map prePub){e.us}) := by
    have h := entryEv_d_substWF P b syn bev a
    dsimp only at h
    rwa [hblkPub] at h
  have hΔ_pub : TeleWF bev.fe.pubEnv (fun _ => True)
      (((P.E.get e.η).block.params.map prePub){e.us}) ((Δ_K.map prePub){e.us}) := by
    have h1 := (hΔ_K.map prePubEnv).instLevel (Q := fun _ => True) e.us fun _ => trivial
    rwa [hprePubSigs] at h1
  have hΓ₁ : bev.fe.pubEnv[(((P.E.get e.η).block.params ++ Δ_K){e.us}).map prePub] ⊢ ok := by
    have hparWF : P.E[(P.E.get e.η).block.params] ⊢ ok := by
      simpa using (P.wf.inductiveWF e.η).params.appendCtxWF .nil
    have h0 := (hΔ_K.appendCtxWF hparWF).map prePubEnv
    have h1 := h0.instLevel e.us
    rwa [hprePubSigs, ← Ctx.map_instL] at h1
  have hΔ_sub : TeleWF bev.fe.pubEnv (fun _ => True)
      (bev.fe.paramsUp b.types.length) (Ctx.substN e.d k ((Δ_K.map prePub){e.us})) :=
    hΔ_pub.substitution hdwf
  have hΓ_pub : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ ok := by
    rw [localTele_ofCtx_toCtx]
    exact hΔ_sub.appendCtxWF hΓ_base
  have hsub : LocalTeleSubst bev.fe.pubEnv
      (LocalContext.ofCtx ((((P.E.get e.η).block.params ++ Δ_K){e.us}).map prePub))
      Ξ_pub (Subst.liftN e.d k) (Subst.liftN e.d k) := by
    refine ⟨?_, fun v => by
      simp only [Ξ_pub, localTele_ofCtx_letSubst, Subst.id]
      exact (Expr.subst_id (Subst.liftN e.d k v)).symm⟩
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx, Ctx.map_instL, Ctx.map_append, Ctx.instL_append]
    exact SubstWF.liftN hΔ_pub hdwf
  have hbase : LocalTeleSubst bev.fe.pubEnv
      (LocalContext.ofCtx (bev.fe.paramsUp b.types.length)) Ξ_pub
      (fun v => .var (Fin.castAdd k v)) (fun v => .var (Fin.castAdd k v)) := by
    refine ⟨?_, fun v => by simp [Ξ_pub, localTele_ofCtx_letSubst, Subst.id]⟩
    rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]
    intro v
    have hv := hΓ_pub.var (Fin.castAdd k v)
    rw [localTele_ofCtx_toCtx] at hv
    have hget : ((bev.fe.paramsUp b.types.length).get v).subst (fun w => .var (Fin.castAdd k w)) =
        (bev.fe.paramsUp b.types.length ++ Ctx.substN e.d k ((Δ_K.map prePub){e.us})).get (Fin.castAdd k v) := by
      rw [Ctx.get_eq_entry_rename (bev.fe.paramsUp b.types.length) v v.val v.isLt rfl,
        Ctx.get_eq_entry_rename _ (Fin.castAdd k v) v.val (by omega) rfl,
        Ctx.entry_append_left (bev.fe.paramsUp b.types.length) _ (Nat.zero_le _) v.isLt (by omega),
        Expr.rename_subst, ← Expr.subst_id (e := Expr.rename _ _), Expr.rename_subst]
      rfl
    rwa [hget]
  have hr3 := reads_instTerms hpubWF bev.priv hΓ_base hdsLen
    (fun q => by simpa [dexprToTerm, List.getElem_map] using (hargsRd q).1)
    (fun q => ⟨_, entryEv_d_typed P b syn bev a q⟩)
    (by rw [localTele_ofCtx_toCtx]; exact hΓ₁) hsub hbase hr2
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact hty2)
  clear * - hd_cl hlen_raw hdsLen hPK hfk hfb hcopy hus hd_lvl hθ hθ_none hfl hnd_b hargsRd hlay hr3

resume_proof specOpen_reads_parts := by
  -- Step 6: Open back via `reads_openAtDepth_iff` at `syn.P.map Prod.fst ++ fieldIds_b`
  have hPlen : syn.P.length = bev.fe.np := by
    have h1 : syn.P.length = b.params := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := bev.np_eq
    omega
  have habs_cl : ∀ p ∈ (syn.registry[a]).key.abstractedParams, (dexprToOpen p).ClosedAt syn.P.length := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi' : i < (bev.entry a).J.nparams := by dsimp only [e] at hdsLen; omega
    have hrd_i := (hargsRd ⟨i, hi'⟩).1
    have hcl_i := reads_closedAt_exp (by simpa [List.getElem_map] using hrd_i)
    rwa [hPlen]
  have hinst_cl : (dexprToOpen (DExpr.instTerms (syn.registry[a]).key.abstractedParams k d_copy)).ClosedAt (bev.fe.np + k) := by
    have hd_copy_cl : (dexprToOpen d_copy).ClosedAt ((syn.registry[a]).key.abstractedParams.length + k) := by
      rw [hdsLen]; exact dexpr_closedAt_copyLevels hd_cl hcopy
    exact dexpr_instTerms_closedAt (fun p hp => hPlen ▸ habs_cl p hp) d_copy k hd_copy_cl
  have hr4 := (reads_openAtDepth_iff bev.universes_nodup bev.priv
    (xs := syn.P.map Prod.fst ++ fieldIds_b) (by simp [hPlen, hfb]) hnd_b hinst_cl).mp hr3
  rw [openAtDepth_append, hfb, Nat.zero_add] at hr4
  clear * - hd_cl hlen_raw hdsLen hPK hfk hfb hcopy hus hd_lvl hθ hθ_none hfl hargsRd hr4 habs_cl

finish_proof specOpen_reads_parts := by
  -- Step 7: Transport across `specOpen_lvlMapEq_copyLevels_instTerms` via `reads_lvlMapEq_exists`
  have hlvlEq := specOpen_lvlMapEq_copyLevels_instTerms hlen_raw hdsLen hPK hfk hfb
    habs_cl θ fl hθ hθ_none hfl hd_cl hcopy
  have hus_pin : ∀ u ∈ (syn.registry[a]).key.rawLevels.map ULevel.ofRaw, u.ParamsIn syn.universes := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
    have hden := (List.forall₂_iff_get.mp hus).2 i hi
      (by simp only [List.length_ofFn, List.length_map, Fin.getElem_fin] at hi hlen_raw ⊢; omega)
    exact ulevel_denotes_paramsIn_exp hden
  have htspec_lvl : Term.LevelsIn syn.universes (t_spec.close bev.priv) := by
    refine specOpen_levelsIn (xs := P_K ++ fieldIds_K) hus_pin
      (by simp only [List.length_map, Fin.getElem_fin] at hlen_raw ⊢; exact hlen_raw)
      (fun x hx p hθx => ?_) (openAtDepth_dexpr_scoped d 0) (openAtDepth_levelsIn 0 hd_lvl)
    rcases List.mem_append.mp hx with hxP | hxF
    · obtain ⟨q, hqLt, rfl⟩ := List.mem_iff_getElem.mp hxP
      have hqLt' : q < (bev.entry a).J.nparams := by omega
      have hq : θ P_K[q] = some (dexprOpenAt syn.P
          ((syn.registry[a]).key.abstractedParams[q]'(by dsimp only [e] at hdsLen; omega))) :=
        hθ ⟨q, hqLt'⟩
      rw [hq] at hθx
      injection hθx with hpEq; subst hpEq
      exact openAtDepth_levelsIn 0 (reads_levelsIn (by simpa [List.getElem_map] using (hargsRd ⟨q, hqLt'⟩).1))
    · rw [hθ_none x hxF] at hθx; cases hθx
  have hr5 := reads_lvlMapEq_exists bev.universes_nodup (openTermH_lvlMapEq_symm hlvlEq) htspec_lvl hr4
  -- Step 8: Lift to `defAuxEnv` via `Reads.map (pubToDefAux_extends ...)`
  exact Reads.map (pubToDefAux_extends P b syn bev) hr5

/-- `specOpen` transports typed `Reads P.E` (on a closed container-scope `DExpr` opened at
`P_K ++ fieldIds_K`) to `Reads (defAuxEnv …)` at `syn.P ++ fieldIds_b`. -/
theorem specOpen_reads {P : Pred} {b : BlockDecl} {syn : BlockSyn b} {bev : BlockEv P b syn}
    {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) {kLevels : List Name} (hndK : kLevels.Nodup)
    (hkl : kLevels.length = (bev.entry a).J.nlevels)
    (hus : List.Forall₂ (ULevel.Denotes syn.universes)
      ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw)
      (List.ofFn fun j => (bev.entry a).us (j.cast hkl)))
    {k : Nat} {Δ_K : Ctx P.ζ (bev.entry a).J.nlevels (bev.entry a).J.nparams ((bev.entry a).J.nparams + k)}
    (hΔ_K : TeleWF P.E (fun _ => True) (P.E.get (bev.entry a).η).block.params Δ_K)
    {d : DExpr SessionHead}
    (hd_cl : (dexprToOpen d).ClosedAt ((bev.entry a).J.nparams + k))
    (hd_lvl : Term.LevelsIn kLevels (dexprToTerm bev.priv d))
    {e_K T_K : Expr P.ζ kLevels.length ((bev.entry a).J.nparams + k)}
    {P_K fieldIds_K fieldIds_b : List Nat} (hPK : P_K.length = (bev.entry a).J.nparams)
    (hfk : fieldIds_K.length = k) (hfb : fieldIds_b.length = k)
    (hnd_K : (P_K ++ fieldIds_K).Nodup) (hnd_b : (syn.P.map Prod.fst ++ fieldIds_b).Nodup)
    (θ : Nat → Option OpenTerm) (fl : Nat → Nat)
    (hθ : ∀ q : Fin (bev.entry a).J.nparams,
      θ (P_K[q.val]'(by omega)) = some (dexprOpenAt syn.P ((syn.registry[a]).key.abstractedParams[q.val]'(by
        have h := (bev.reads.2.2.2.2.2.1 a).2.2.1; simp only [List.length_map] at h; omega))))
    (hθ_none : ∀ x ∈ fieldIds_K, θ x = none)
    (hfl : ∀ j : Fin k, fl (fieldIds_K[j.val]'(by omega)) = fieldIds_b[j.val]'(by omega))
    (hrK : Reads P.E .all P.ρ kLevels hndK
      (LocalContext.ofCtx (hkl ▸ ((P.E.get (bev.entry a).η).block.params ++ Δ_K)))
      (localMapT (P_K ++ fieldIds_K) ((bev.entry a).J.nparams + k))
      ((openAtDepth 0 (P_K ++ fieldIds_K) (dexprToOpen d)).close bev.priv) e_K)
    (hty : P.E[hkl ▸ ((P.E.get (bev.entry a).η).block.params ++ Δ_K)] ⊢ e_K : T_K) :
    let e := bev.entry a
    let prePub := famAxPrefix P.ζ syn.universes.length b.types.length
    let Ξ_pub := LocalContext.ofCtx
      (bev.fe.paramsUp b.types.length ++ Ctx.substN e.d k ((Δ_K.map prePub){e.us}))
    let Ξ_def := localTeleMap (pubToDefAux P b syn bev).sigs Ξ_pub
    let t_spec := specOpen kLevels ((syn.registry[a]).key.rawLevels.map ULevel.ofRaw) θ fl
      (openAtDepth 0 (P_K ++ fieldIds_K) (dexprToOpen d))
    Reads (defAuxEnv P b syn bev) .all (defAuxRoles P b syn bev)
      syn.universes bev.universes_nodup Ξ_def
      (localMapT (syn.P.map Prod.fst ++ fieldIds_b) (bev.fe.np + k))
      (t_spec.close bev.priv)
      ((((e_K.map prePub){hkl ▸ e.us}).subst (Subst.liftN e.d k)).map (pubToDefAux P b syn bev).sigs) :=
  specOpen_reads_parts hlay a hndK hkl hus hΔ_K hd_cl hd_lvl hPK hfk hfb hnd_K hnd_b θ fl hθ hθ_none hfl hrK hty

end Model
