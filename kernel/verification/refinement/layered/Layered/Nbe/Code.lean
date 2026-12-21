import Kernel

/-!
# Layered NBE Value Codes (`CVal`, `CHead`, `CEnv`), Semantic Levels, `Grade`, and `TagVariant`

Layered NBE value codes (`CVal`, `CHead`, `CEnv`), semantic universe levels, checking grades,
and tag-equivalence relations:
- universe parameter names are `Std.U32` (matching `Kernel.env.Decl.params : Vec U32`),
- neutral spines are flat `List CVal`,
- projections live in `CHead.proj (owner : Std.U32) (field : Nat) (recv : CVal)`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

/-! ### 1. Semantic Universe Levels (`Lvl`) and Substitutions -/

/-- An assignment of naturals to physical universe parameter name IDs. -/
abbrev Assign := Std.U32 → Nat

/-- A universe level by its value at every assignment. -/
abbrev Lvl := Assign → Nat

namespace Lvl

def zero : Lvl := fun _ => 0
def succ (u : Lvl) : Lvl := fun φ => u φ + 1
def max (u v : Lvl) : Lvl := fun φ => Nat.max (u φ) (v φ)
def imax (u v : Lvl) : Lvl := fun φ => if v φ = 0 then 0 else Nat.max (u φ) (v φ)
def param (p : Std.U32) : Lvl := fun φ => φ p

/-- A level positive at every assignment. -/
def Positive (u : Lvl) : Prop := ∀ φ, 0 < u φ

/-- A level mentions only parameters listed in `ps`. -/
def AllowedIn (ps : List Std.U32) (u : Lvl) : Prop :=
  ∀ φ₁ φ₂ : Assign, (∀ p ∈ ps, φ₁ p = φ₂ p) → u φ₁ = u φ₂

end Lvl

/-- A declaration's own universe parameters as semantic levels. -/
def paramLevels (ps : List Std.U32) : List Lvl := ps.map Lvl.param

/-- The assignment induced by substituting formal parameters `ps` with levels `us`. -/
def substOf (ps : List Std.U32) (us : List Lvl) (φ : Assign) : Assign :=
  fun p => match (ps.zip us).find? (·.1 == p) with
    | some (_, u) => u φ
    | none => φ p

/-! ### 2. Value Codes (`CHead`, `CVal`, `CEnv`) with Flat Spines and `CHead.proj` -/

/-- Full checking vs infer-only grade. -/
inductive Grade where
  | full
  | io
  deriving DecidableEq, Repr

mutual

/-- The head of a neutral value at pin `9f5a5d8b4d`: rigid variable, opened local, constant
with its recorded evaluation class, or stuck structure projection `Head::Proj`. -/
inductive CHead where
  | rigid (level : Nat) (ty : CVal)
  | loc (id index : Nat) (ty : CVal) (value : Option Std.U32)
  | const (n : Std.U32) (levels : List Lvl) (cls : nbe.Class)
  | proj (owner : Std.U32) (field : Nat) (recv : CVal)
  | stuck (fn : CVal)
  | letVal (val ty : CVal)

/-- The logical content of a store value, without memo fields or allocation identities.
Neutral spines are flat `List CVal` (matching `nbe.Spine` / `spine_args` at `9f5a5d8b4d`). -/
inductive CVal where
  | neutral (head : CHead) (spine : List CVal)
  | lam (dom : Std.U32) (env : CEnv) (body : Std.U32)
  | pi (dom : Std.U32) (env : CEnv) (body : Std.U32)
  | lamType (dom : CVal) (env : CEnv) (body : Std.U32)
  | sort (u : Lvl)
  | nat (n : Nat)
  | str (e : Std.U32)
  | unused

/-- A captured environment: its optional universe substitution (`none` iff `env.subst = NONE`
in Rust, forcing `subst = id` definitionally) and its cells (innermost first; `none` for
pruned/dropped cells). -/
inductive CEnv where
  | mk (substOpt : Option (Assign → Assign)) (cells : List (Option CVal))

end

def CHead.bare (h : CHead) : CVal := .neutral h []

/-- Non-function head accepted by `apply_stuck` (`nbe.rs`): `Sort`, `Pi`, `Nat`, `Str`. -/
def StuckHead : CVal → Prop
  | .sort _ | .pi .. | .nat _ | .str _ => True
  | _ => False

namespace CEnv

def substOpt : CEnv → Option (Assign → Assign)
  | mk s _ => s

/-- Semantic universe substitution (`id` when `substOpt = none`). -/
def subst (σ : CEnv) : Assign → Assign := σ.substOpt.getD id

/-- Syntactic no-substitution flag (`true` iff `env.subst = nbe.NONE` in Rust; D1). -/
def noSubst (σ : CEnv) : Bool := σ.substOpt.isNone

theorem subst_of_noSubst {σ : CEnv} (h : σ.noSubst = true) : σ.subst = id := by
  cases σ with | mk s _ =>
  cases s with
  | none => rfl
  | some _ => simp [noSubst, substOpt] at h

def cells : CEnv → List (Option CVal)
  | mk _ c => c

/-- The value of de Bruijn index `i`, if present. -/
def cell (σ : CEnv) (i : Nat) : Option CVal := (σ.cells[i]?).join

/-- Extension by one innermost value, keeping the substitution (and `noSubst` flag). -/
def push (σ : CEnv) (a : CVal) : CEnv := mk σ.substOpt (some a :: σ.cells)

@[simp] theorem cell_push_zero (σ : CEnv) (a : CVal) : (σ.push a).cell 0 = some a := rfl
@[simp] theorem cell_push_succ (σ : CEnv) (a : CVal) (i : Nat) :
    (σ.push a).cell (i + 1) = σ.cell i := rfl
@[simp] theorem substOpt_push (σ : CEnv) (a : CVal) : (σ.push a).substOpt = σ.substOpt := rfl
@[simp] theorem subst_push (σ : CEnv) (a : CVal) : (σ.push a).subst = σ.subst := rfl
@[simp] theorem noSubst_push (σ : CEnv) (a : CVal) : (σ.push a).noSubst = σ.noSubst := rfl

/-- An environment retains its universe substitution (including `noSubst`) and uses only cells
of its source. -/
def Restricts (captured source : CEnv) : Prop :=
  captured.substOpt = source.substOpt ∧ ∀ i a, captured.cell i = some a → source.cell i = some a

theorem Restricts.subst_eq {captured source : CEnv} (h : captured.Restricts source) :
    captured.subst = source.subst := by
  simp [CEnv.subst, h.1]

theorem Restricts.noSubst_eq {captured source : CEnv} (h : captured.Restricts source) :
    captured.noSubst = source.noSubst := by
  simp [CEnv.noSubst, h.1]

theorem Restricts.refl (σ : CEnv) : σ.Restricts σ := ⟨rfl, fun _ _ h => h⟩

theorem Restricts.trans {σ τ υ : CEnv} (h₁ : σ.Restricts τ) (h₂ : τ.Restricts υ) :
    σ.Restricts υ := ⟨h₁.1.trans h₂.1, fun i a h => h₂.2 i a (h₁.2 i a h)⟩

theorem Restricts.push {σ τ : CEnv} (h : τ.Restricts σ) (a : CVal) :
    (τ.push a).Restricts (σ.push a) :=
  ⟨h.1, fun i v hv => match i with | 0 => hv | i + 1 => h.2 i v hv⟩

/-- Canonical root environment carrying an explicit universe substitution `substOf ps us`. -/
def root (ps : List Std.U32) (us : List Lvl) : CEnv := mk (some (substOf ps us)) []

/-- Empty root environment with no substitution (`nbe.ROOT`). -/
def empty : CEnv := mk none []

/-- Whether `σ` is a root environment (no cells) implementing `substOf ps us` — covers both
`nbe.ROOT` (when `identity_levels` succeeded and `substOf ps us = id`) and allocated `Subst`
roots (`noSubst = false`). -/
def IsRoot (σ : CEnv) (ps : List Std.U32) (us : List Lvl) : Prop :=
  σ.cells = [] ∧ σ.subst = substOf ps us

theorem IsRoot.root (ps : List Std.U32) (us : List Lvl) : (CEnv.root ps us).IsRoot ps us :=
  ⟨rfl, rfl⟩

end CEnv

/-- Apply an environment's universe substitution to a semantic level. -/
def Lvl.under (u : Lvl) (σ : CEnv) : Lvl := fun φ => u (σ.subst φ)

/-- The rigid variable introduced by a binder of domain `d` at depth `k`. -/
def CVal.rigidVar (k : Nat) (d : CVal) : CVal := .neutral (.rigid k d) []

/-- Whether a value is neutral. -/
def CVal.IsNeutral : CVal → Prop
  | .neutral .. => True
  | _ => False

/-- Extend a neutral value's flat spine by one application argument `a`. -/
def CVal.snocApp : CVal → CVal → CVal
  | .neutral h args, a => .neutral h (args ++ [a])
  | v, _ => v

/-! ### 3. Rigid-Variable Bound (`Below`) and Renaming -/

mutual
  /-- Every rigid variable reachable from `v` has binder level strictly below `k`. -/
  inductive CVal.Below (k : Nat) : CVal → Prop where
    | neutral {h args} : CHead.Below k h → (∀ a ∈ args, CVal.Below k a) →
        CVal.Below k (.neutral h args)
    | lam {d σ b} : CEnv.Below k σ → CVal.Below k (.lam d σ b)
    | pi {d σ b} : CEnv.Below k σ → CVal.Below k (.pi d σ b)
    | lamType {d σ b} : CVal.Below k d → CEnv.Below k σ → CVal.Below k (.lamType d σ b)
    | sort {u} : CVal.Below k (.sort u)
    | nat {n} : CVal.Below k (.nat n)
    | str {e} : CVal.Below k (.str e)
    | unused : CVal.Below k .unused

  inductive CHead.Below (k : Nat) : CHead → Prop where
    | rigid {lvl ty} : lvl < k → CVal.Below k ty → CHead.Below k (.rigid lvl ty)
    | loc {id idx ty val} : CVal.Below k ty → CHead.Below k (.loc id idx ty val)
    | const {n us cls} : CHead.Below k (.const n us cls)
    | proj {owner field recv} : CVal.Below k recv → CHead.Below k (.proj owner field recv)
    | stuck {fn} : CVal.Below k fn → CHead.Below k (.stuck fn)
    | letVal {v ty} : CVal.Below k v → CVal.Below k ty → CHead.Below k (.letVal v ty)

  inductive CEnv.Below (k : Nat) : CEnv → Prop where
    | mk {s cells} : (∀ a, some a ∈ cells → CVal.Below k a) → CEnv.Below k (.mk s cells)
end

/-! ### 4. Class-Tag Variation (`TagVariant`) over Flat Spines and `CHead.proj` -/

inductive TagKind where
  | val | head | spine | env | cells

def TagKind.Code : TagKind → Type
  | .val => CVal
  | .head => CHead
  | .spine => List CVal
  | .env => CEnv
  | .cells => List (Option CVal)

/-- Structural equality up to admissible constant-head class tags. -/
inductive TagRel (fits : Std.U32 → nbe.Class → Prop) :
    (kind : TagKind) → kind.Code → kind.Code → Prop where
  | neutral {h h' args args'} : TagRel fits .head h h' → TagRel fits .spine args args' →
      TagRel fits .val (.neutral h args) (.neutral h' args')
  | lam {dom body σ σ'} : TagRel fits .env σ σ' →
      TagRel fits .val (.lam dom σ body) (.lam dom σ' body)
  | pi {dom body σ σ'} : TagRel fits .env σ σ' →
      TagRel fits .val (.pi dom σ body) (.pi dom σ' body)
  | lamType {dom dom' σ σ' body} : TagRel fits .val dom dom' → TagRel fits .env σ σ' →
      TagRel fits .val (.lamType dom σ body) (.lamType dom' σ' body)
  | sort {u} : TagRel fits .val (.sort u) (.sort u)
  | nat {n} : TagRel fits .val (.nat n) (.nat n)
  | str {e} : TagRel fits .val (.str e) (.str e)
  | unused : TagRel fits .val .unused .unused
  | rigid {lvl ty} : TagRel fits .val ty ty →
      TagRel fits .head (.rigid lvl ty) (.rigid lvl ty)
  | loc {id idx ty val} : TagRel fits .val ty ty →
      TagRel fits .head (.loc id idx ty val) (.loc id idx ty val)
  | const {n us c c'} : fits n c → fits n c' →
      TagRel fits .head (.const n us c) (.const n us c')
  | proj {owner field recv recv'} : TagRel fits .val recv recv' →
      TagRel fits .head (.proj owner field recv) (.proj owner field recv')
  | stuck {fn fn'} : TagRel fits .val fn fn' →
      TagRel fits .head (.stuck fn) (.stuck fn')
  | letVal {v v' ty ty'} : TagRel fits .val v v' → TagRel fits .val ty ty' →
      TagRel fits .head (.letVal v ty) (.letVal v' ty')
  | nil : TagRel fits .spine [] []
  | cons {a a' rest rest'} : TagRel fits .val a a' → TagRel fits .spine rest rest' →
      TagRel fits .spine (a :: rest) (a' :: rest')
  | env {s cs cs'} : TagRel fits .cells cs cs' → TagRel fits .env (.mk s cs) (.mk s cs')
  | cellsNil : TagRel fits .cells [] []
  | none {rest rest'} : TagRel fits .cells rest rest' →
      TagRel fits .cells (none :: rest) (none :: rest')
  | some {a a' rest rest'} : TagRel fits .val a a' → TagRel fits .cells rest rest' →
      TagRel fits .cells (some a :: rest) (some a' :: rest')

abbrev TagVariant (fits : Std.U32 → nbe.Class → Prop) (v v' : CVal) : Prop :=
  TagRel fits .val v v'

abbrev TagsFit (fits : Std.U32 → nbe.Class → Prop) (v : CVal) : Prop :=
  TagVariant fits v v

end Layered.Nbe
