module

public import Model.Reserved
public import Metalean.Checker.Acceleration.Rule

/-!
# Native `Nat` arithmetic: basic types, builders, and substitution lemmas

`NatBinOp`, `numeral`, `Peano`, `Bools`, `NatEq`, `BoolEq`, `OpEq`,
`ClosedCheck`, `Inst`, `SchemaPred`, depth-polymorphic builders, and `@[simp]` substitution lemmas.
-/

@[expose] public section

namespace Model.Native

open Metalean

/-! ### The 14 native binary `Nat` operations -/

/-- The 14 binary `Nat` operations verified by `kernel/src/native.rs:35-50`. -/
inductive NatBinOp where
  | add | sub | mul | pow | div | mod | gcd
  | beq | ble | land | lor | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr

/-- Exact dependency list of `Op::dependencies` (`native.rs:117-127`). -/
def NatBinOp.deps : NatBinOp → List NatBinOp
  | .add | .sub | .beq | .ble => List.nil
  | .mul                      => ([.add])
  | .pow | .shiftLeft         => ([.mul])
  | .shiftRight               => ([.div])
  | .div | .mod               => ([.sub, .ble])
  | .gcd                      => ([.mod, .beq])
  | .land | .lor | .xor       => ([.beq, .mod, .div, .add])

/-- DAG rank proving `deps` is strictly acyclic (`∀ d ∈ op.deps, d.rank < op.rank`). -/
def NatBinOp.rank : NatBinOp → Nat
  | .add | .sub | .beq | .ble => 0
  | .mul | .div | .mod        => 1
  | .pow | .shiftLeft | .shiftRight | .gcd => 2
  | .land | .lor | .xor       => 3

theorem NatBinOp.rank_lt_of_mem_deps {op d : NatBinOp} (h : d ∈ op.deps) :
    d.rank < op.rank := by
  cases op <;> simp [deps, rank] at h ⊢ <;> rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Target `Nat`-valued arithmetic function for the 12 numeric operations. -/
def NatBinOp.natFn : NatBinOp → Option (Nat → Nat → Nat)
  | .add        => some Nat.add
  | .sub        => some Nat.sub
  | .mul        => some Nat.mul
  | .pow        => some Nat.pow
  | .div        => some Nat.div
  | .mod        => some Nat.mod
  | .gcd        => some Nat.gcd
  | .land       => some Nat.land
  | .lor        => some Nat.lor
  | .xor        => some Nat.xor
  | .shiftLeft  => some Nat.shiftLeft
  | .shiftRight => some Nat.shiftRight
  | .beq | .ble => none

/-- Target `Bool`-valued relation for `beq` and `ble`. -/
def NatBinOp.boolFn : NatBinOp → Option (Nat → Nat → Bool)
  | .beq => some (· == ·)
  | .ble => some (fun a b => decide (a ≤ b))
  | _    => none

/-- Truth table of `native::table` (`native.rs:341-347`). -/
def NatBinOp.bitsTable : NatBinOp → Bool → Bool → Bool
  | .land => and
  | .lor  => or
  | _     => bne

/-! ### Depth-polymorphic schema builders and telescopes -/

section Builders
variable {ζ : Sigs}

abbrev w {n : Nat} (h : Expr ζ 0 0) : Expr ζ 0 n := h.wkClosed (n := n)

def ap {n : Nat} (f : Expr ζ 0 n) (args : List (Expr ζ 0 n)) : Expr ζ 0 n :=
  args.foldl .app f

def ap₂ {n : Nat} (f a b : Expr ζ 0 n) : Expr ζ 0 n := .app (.app f a) b

def prop {n : Nat} : Expr ζ 0 n := .sort .zero

/-- Non-dependent arrow `dom → body` (`native.rs:492`). -/
def arrow {n : Nat} (dom body : Expr ζ 0 n) : Expr ζ 0 n := .forallE dom body.wk

/-- Constant lambda `fun _ : dom => body` (`native.rs:496`). -/
def konst {n : Nat} (dom body : Expr ζ 0 n) : Expr ζ 0 n := .lam dom body.wk

/-- Telescope variable `i` of a telescope of length `k` (`0` outermost, `k - 1` innermost). -/
abbrev v {k : Nat} (i : Nat) (hi : i < k := by omega) : Expr ζ 0 k := .var ⟨i, hi⟩

abbrev tele0 : Ctx ζ 0 0 0 := .nil
abbrev tele1 (t0 : Expr ζ 0 0) : Ctx ζ 0 0 1 := (.nil : Ctx ζ 0 0 0).snoc t0
abbrev tele2 (t0 : Expr ζ 0 0) (t1 : Expr ζ 0 1) : Ctx ζ 0 0 2 := (tele1 t0).snoc t1
abbrev tele3 (t0 : Expr ζ 0 0) (t1 : Expr ζ 0 1) (t2 : Expr ζ 0 2) : Ctx ζ 0 0 3 :=
  (tele2 t0 t1).snoc t2
abbrev tele4 (t0 : Expr ζ 0 0) (t1 : Expr ζ 0 1) (t2 : Expr ζ 0 2) (t3 : Expr ζ 0 3) :
    Ctx ζ 0 0 4 := (tele3 t0 t1 t2).snoc t3
abbrev tele5 (t0 : Expr ζ 0 0) (t1 : Expr ζ 0 1) (t2 : Expr ζ 0 2) (t3 : Expr ζ 0 3)
    (t4 : Expr ζ 0 4) : Ctx ζ 0 0 5 := (tele4 t0 t1 t2 t3).snoc t4
abbrev tele6 (t0 : Expr ζ 0 0) (t1 : Expr ζ 0 1) (t2 : Expr ζ 0 2) (t3 : Expr ζ 0 3)
    (t4 : Expr ζ 0 4) (t5 : Expr ζ 0 5) : Ctx ζ 0 0 6 := (tele5 t0 t1 t2 t3 t4).snoc t5

@[simp] theorem w_zero (h : Expr ζ 0 0) : w (n := 0) h = h := rfl

@[simp] theorem w_subst {k m : Nat} (h : Expr ζ 0 0) (σ : Subst ζ 0 k m) :
    (w h).subst σ = w h :=
  Expr.wkClosed_subst h σ

@[simp] theorem ap_nil {n : Nat} (f : Expr ζ 0 n) : ap f List.nil = f := rfl

@[simp] theorem ap_cons {n : Nat} (f a : Expr ζ 0 n) (as : List (Expr ζ 0 n)) :
    ap f (a :: as) = ap (.app f a) as := rfl

@[simp] theorem ap_subst {k m : Nat} (f : Expr ζ 0 k) (args : List (Expr ζ 0 k))
    (σ : Subst ζ 0 k m) :
    (ap f args).subst σ = ap (f.subst σ) (args.map (·.subst σ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a as ih => rw [ap_cons, ih]; rfl

@[simp] theorem ap₂_subst {k m : Nat} (f a b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (ap₂ f a b).subst σ = ap₂ (f.subst σ) (a.subst σ) (b.subst σ) := rfl

@[simp] theorem prop_subst {k m : Nat} (σ : Subst ζ 0 k m) :
    (prop : Expr ζ 0 k).subst σ = prop := rfl

@[simp] theorem wk_subst_lift {k m : Nat} (e : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    e.wk.subst σ.lift = (e.subst σ).wk := by
  simp

@[simp] theorem arrow_subst {k m : Nat} (d b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (arrow d b).subst σ = arrow (d.subst σ) (b.subst σ) := by
  simp [arrow, Expr.subst_forallE]

@[simp] theorem konst_subst {k m : Nat} (d b : Expr ζ 0 k) (σ : Subst ζ 0 k m) :
    (konst d b).subst σ = konst (d.subst σ) (b.subst σ) := by
  simp [konst, Expr.subst_lam]

@[simp] theorem var_last_subst_lift {k m : Nat} (σ : Subst ζ 0 k m) :
    (Expr.var (Fin.last k)).subst σ.lift = Expr.var (Fin.last m) := by
  rw [Expr.subst_var, Subst.lift_last]

@[simp] theorem var_castSucc_subst_lift {k m : Nat} (i : Var k) (σ : Subst ζ 0 k m) :
    (Expr.var i.castSucc).subst σ.lift = (σ i).wk := by
  rw [Expr.subst_var, Subst.lift_castSucc]

end Builders

/-! ### Peano numerals, `Bools`, `OpEq`, `ClosedCheck`, `Inst`, `SchemaPred` -/

/-- Unary Peano numeral built from arbitrary closed heads `zero` and `succ`. -/
def numeral {ζ : Sigs} (zero succ : Expr ζ 0 0) : Nat → Expr ζ 0 0
  | 0     => zero
  | k + 1 => .app succ (numeral zero succ k)

/-- Closed heads for `Nat`, `Nat.zero`, `Nat.succ` with every numeral typed. -/
structure Peano {ζ : Sigs} (E : Env ζ) where
  nat : Expr ζ 0 0
  zero : Expr ζ 0 0
  succ : Expr ζ 0 0
  lit_ty : ∀ k : Nat, E[(.nil : Ctx ζ 0 0 0)] ⊢ numeral zero succ k : nat

def Peano.lit {ζ : Sigs} {E : Env ζ} (P : Peano E) (k : Nat) : Expr ζ 0 0 :=
  numeral P.zero P.succ k

theorem Peano.litTy {ζ : Sigs} {E : Env ζ} (P : Peano E) (k : Nat) :
    E[(.nil : Ctx ζ 0 0 0)] ⊢ P.lit k : P.nat :=
  P.lit_ty k

abbrev Peano.N {ζ : Sigs} {E : Env ζ} (P : Peano E) {n : Nat} : Expr ζ 0 n := w P.nat
abbrev Peano.Z {ζ : Sigs} {E : Env ζ} (P : Peano E) {n : Nat} : Expr ζ 0 n := w P.zero
abbrev Peano.S {ζ : Sigs} {E : Env ζ} (P : Peano E) {n : Nat} (e : Expr ζ 0 n) : Expr ζ 0 n :=
  .app (w P.succ) e
abbrev Peano.L {ζ : Sigs} {E : Env ζ} (P : Peano E) {n : Nat} (k : Nat) : Expr ζ 0 n :=
  w (P.lit k)

@[simp] theorem Peano.S_zero {ζ : Sigs} {E : Env ζ} (P : Peano E) (e : Expr ζ 0 0) :
    P.S e = .app P.succ e := rfl

/-- Closed heads for `Bool`, `Bool.false`, `Bool.true`. -/
structure Bools {ζ : Sigs} (E : Env ζ) where
  bool : Expr ζ 0 0
  ff   : Expr ζ 0 0
  tt   : Expr ζ 0 0

def Bools.lit {ζ : Sigs} {E : Env ζ} (Bl : Bools E) (v : Bool) : Expr ζ 0 0 :=
  if v then Bl.tt else Bl.ff

abbrev Bools.B {ζ : Sigs} {E : Env ζ} (Bl : Bools E) {n : Nat} : Expr ζ 0 n := w Bl.bool
abbrev Bools.BL {ζ : Sigs} {E : Env ζ} (Bl : Bools E) {n : Nat} (val : Bool) : Expr ζ 0 n :=
  w (Bl.lit val)

/-- Defining equation of a `Nat`-valued binary operation on closed numerals. -/
def NatEq {ζ : Sigs} {E : Env ζ} (P : Peano E) (op : Expr ζ 0 0) (f : Nat → Nat → Nat) : Prop :=
  ∀ a b : Nat, E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ op (P.lit a) (P.lit b) ≡ P.lit (f a b) : P.nat

/-- Defining equation of a `Bool`-valued binary operation on closed numerals. -/
def BoolEq {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (op : Expr ζ 0 0)
    (f : Nat → Nat → Bool) : Prop :=
  ∀ a b : Nat, E[(.nil : Ctx ζ 0 0 0)] ⊢ ap₂ op (P.lit a) (P.lit b) ≡ Bl.lit (f a b) : Bl.bool

/-- Unified defining equation for all 14 operations. -/
def OpEq {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Option (Bools E))
    (op : NatBinOp) (h : Expr ζ 0 0) : Prop :=
  match op.natFn, op.boolFn with
  | some f, _      => NatEq P h f
  | none,   some f => ∃ B, Bl = some B ∧ BoolEq P B h f
  | none,   none   => False

/-- Abstract schema predicate (instantiated to `Inst E` or `ClosedCheck E`). -/
abbrev SchemaPred (ζ : Sigs) :=
  ∀ {k : Nat}, Ctx ζ 0 0 k → Expr ζ 0 k → Expr ζ 0 k → Expr ζ 0 k → Prop

/-- The exact pair of closed judgments established by `Verifier::holds` (`native.rs:513-531`). -/
structure ClosedCheck {ζ : Sigs} (E : Env ζ) {k : Nat}
    (Γ₀ : Ctx ζ 0 0 k) (T lhs rhs : Expr ζ 0 k) : Prop where
  type : ∃ u : Level 0, E[(.nil : Ctx ζ 0 0 0)] ⊢ Γ₀.pi T : .sort u
  conv : E[(.nil : Ctx ζ 0 0 0)] ⊢ Γ₀.lam lhs ≡ Γ₀.lam rhs : Γ₀.pi T

/-- Closed-substitution instance of an open schema `Γ₀ ⊢ lhs ≡ rhs : T`. -/
def Inst {ζ : Sigs} (E : Env ζ) {k : Nat}
    (Γ₀ : Ctx ζ 0 0 k) (T lhs rhs : Expr ζ 0 k) : Prop :=
  ∀ σ₁ σ₂ : Subst ζ 0 k 0,
    E[(.nil : Ctx ζ 0 0 0)] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀ →
    E[(.nil : Ctx ζ 0 0 0)] ⊢ lhs.subst σ₁ ≡ rhs.subst σ₂ : T.subst σ₁

end Model.Native
