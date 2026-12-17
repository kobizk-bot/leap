# Stateful layer, Milestone 1b: native arithmetic from verified schemas

This milestone is proved in Lean ([stateful-layer-plan.md](stateful-layer-plan.md) §4). The Lean text below is the plan the proof followed; where the two differ, the Lean stands. Rust references are to `kernel/src` at `fd7185ea7f`.

This file is the complete paper plan for Milestone 1b of [stateful-layer-plan.md](stateful-layer-plan.md) §4: proving in `Metalean` that the equation schemas checked by `kernel/src/native.rs` entail the defining equations on numerals for all 14 binary `Nat` operations (`add`, `sub`, `mul`, `pow`, `div`, `mod`, `gcd`, `beq`, `ble`, `land`, `lor`, `xor`, `shiftLeft`, `shiftRight`). It refines [host-theory.md](host-theory.md) in three ways:

1. **Abstract row-list interface** (§1): stated as a judgment over an abstract row list `rs : List Row` and any well-formed `Metalean` environment `E : Env ζ` denoting `rs`, independent of `BindingTable`/`World` and independent of Gregor's decision 1 ([stateful-layer-plan.md](stateful-layer-plan.md) §3.5) (judgments vs evaluator in `K`). Specializing to `K.Sound` or to `WorldAgreesC.nativeSound` (`NativeField`) is a short wrapper (§1.4).
2. **Complete term-by-term audit** (§0, §4–§6): all 17 `*Sch` schema structures (19 rows in §6.1, with `PowerSch` and `DecSch` instantiated twice each; 127 schema instances across `native.rs`, including the 22 + 4 + 4 + 13 = 43 schemas of `fix`, `unfolds_to_fix`, `gcd`, and `bitwise` that [host-theory.md](host-theory.md):285 only checked by list) are compared term-by-term against `FA` and verified sufficient.
3. **Transcribable Lean text** (§1–§5): exact Lean definitions for all builders, telescopes, substitution lemmas, schema structures, and named evaluation lemmas, with paper proofs naming every `Metalean` rule used.

---

## 0. Findings (soundness audit & quarry assessment)

1. **Zero soundness gaps across all 14 operations** (`native.rs:560–2002`, *read*). Every operation's schema suite in `f7b82d7bdb:kernel/src/native.rs` is sufficient to derive `E ⊢₀ op (lit a) (lit b) ≡ lit (f a b) : Nat` (or `Bool`) for all `a b : Nat` in `Metalean` (`EnvWF E`) using only `Defeq` rules — with **zero inductive-signature assumptions** on `Decidable`, `False`, `Nat.le`, `Eq`, `PSigma`, `Bool.Reflects`, `WellFounded.Nat.fix`, or any helper constant.
2. **The single external typing assumption (`Peano.lit_ty`).** `native.rs` checks `(x : Nat) ⊢ Nat.succ x : Nat` only in `add` (`:592–594`) and never checks `⊢ Nat.zero : Nat` as a schema. All 14 evaluation proofs require `Peano.lit_ty : ∀ k, E ⊢₀ numeral zero succ k : nat`. This comes directly from the reserved `Nat`, `Nat.zero`, `Nat.succ` rows validated by `builtins::validate` (`builtins.rs:171–175, 195–203`, *read*), which supply `E ⊢₀ zero : nat` and `E ⊢₀ succ : .forallE nat nat.wk` (`peano_of_typing`, §2.4). By contrast, `Bools` needs **no** external typing assumption: `Beq` and `Ble` prove their equations directly from their schemas, `DecBoolSch` explicitly checks `⊢ true : Bool` and `⊢ false : Bool` (`native.rs:888–893`), and `FixSch` checks `⊢ true : Bool` (`:1607–1608`).
3. **Three term-level differences between `native.rs` (`f7b82d7bdb`) and `FA` (`4a07cef17c`) — all parametric proof witnesses, zero proof impact.**
   - **`Fix.descent`** (`native.rs:1277, 1349–1355`): `WellFounded.Nat.fix._proof_1.{1} sig measure k s hs y hy`, whereas `FA/NatFix.lean:135–136` builds `Nat.lt_of_lt_of_le (μ y) (μ x) k hy (Nat.le_of_lt_succ (μ x) k hx)`. The proof (`fix_go_succ`, §4.3) uses this term exclusively through `FixSch.recursionBeta` and `FixSch.recProofType`, never unfolding it.
   - **`Euclid.proof`** (`native.rs:1726–1731, 1806`): `Nat.gcd._unary._proof_1 m n h`, whereas `FA/Gcd.lean:61–62` builds `Nat.mod_lt n m (Nat.zero_lt_of_ne_zero m h)`. The proof (`euclid_body_eval`, §5.3) uses it exclusively through `EuclidSch.onFalseBeta` and `EuclidSch.recLemmaType`.
   - **`Bits.proof`** (`native.rs:1827, 1917–1931, 1991`): `Nat.bitwise._unary._proof_1 n m h` (3 arguments), whereas `FA/Bitwise.lean:116, 177–181` builds `Nat.bitwise_rec_lemma n h` (2 arguments). The proof (`bits_body_eval`, §5.4) uses it exclusively through `BitsSch.onFalseBeta` and `BitsSch.recLemmaType`.
4. **Witness extraction (`Closure::of`, `fix_functional`, `bitwise_function`) is purely heuristic.** `Closure::of` (`:275–325`), `fix_functional` (`:2006–2024`), and `bitwise_function` (`:2027–2038`) only propose closed candidate expressions `g` and `fn` and candidate helper names. Soundness rests solely on the closed `holds`/`typed` checks (`UnfoldSch.funType`, `UnfoldSch.unfold`, `UnfoldSch.step`, `BitsSch.fType`, `BitsSch.fEval`), which check closed terms at an empty local context and therefore enforce closedness and typing in `E[·]`.
5. **Quarry assessment.** `Layered/Nbe/Sound/NatOpEquations.lean` (1,210 lines on `4a07cef17c`, *read*) is **not** reusable as-is because it requires fixed `Metalean` `IndSig` heads (`Head ζ (.inductive Nat.sig)`, `Nat.le.sig`, `False.sig`, `Eq.sig`, `Bool.sig`), whereas `native.rs` accepts arbitrary heads satisfying the schemas. By contrast, `FA` (`Metalean/Checker/Fast/Acceleration/`, 13 op/combinator files, ~2,100 lines on `4a07cef17c`, *read*) contains the exact induction proofs schema-by-schema. Translating `FA` from `FExpr`/`FEq` to closed `Metalean.Expr`/`Defeq` over `Peano` simplifies several proofs further because `P.lit 0 = P.zero` and `P.lit (k + 1) = .app P.succ (P.lit k)` hold by `rfl` (eliminating `zeroLit`/`succLit` conversion steps; 10 congruence schemas in `native.rs` become unused by the proofs — listed in §6.1 — though kept in the family structures for 1-to-1 correspondence with Rust).

---

## 1. Interface over an abstract row list

### 1.1 The 14 operations, their dependency DAG, and target functions

Matches `native::Op` (`native.rs:35–128`, *read*) and `table` (`:341–347`, *read*).

```lean
namespace Model.Native

open Metalean

/-- The 14 binary `Nat` operations verified by `kernel/src/native.rs:35-50`. -/
inductive NatBinOp where
  | add | sub | mul | pow | div | mod | gcd
  | beq | ble | land | lor | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr

/-- Exact dependency list of `Op::dependencies` (`native.rs:117-127`). -/
def NatBinOp.deps : NatBinOp → List NatBinOp
  | .add | .sub | .beq | .ble => []
  | .mul                      => [.add]
  | .pow | .shiftLeft         => [.mul]
  | .shiftRight               => [.div]
  | .div | .mod               => [.sub, .ble]
  | .gcd                      => [.mod, .beq]
  | .land | .lor | .xor       => [.beq, .mod, .div, .add]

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

/-- Truth table of `native::table` (`native.rs:341-347`): `(false,false), (false,true), (true,false), (true,true)`. -/
def NatBinOp.bitsTable : NatBinOp → Bool → Bool → Bool
  | .land => and
  | .lor  => or
  | _     => bne
```

### 1.2 Peano numerals, `Bools`, `OpEq`, `ClosedCheck`, and `Inst`

Fix `ζ : Sigs`, `E : Env ζ`. Write `E ⊢₀ a ≡ b : T` for `E[(.nil : Ctx ζ 0 0 0)] ⊢ a ≡ b : T` and `E ⊢₀ a : T` for `E ⊢₀ a ≡ a : T`. Write `ap f xs` for left-nested `.app` (`xs.foldl .app f`), and `ap₂ f a b` for `.app (.app f a) b`.

```lean
/-- Unary Peano numeral built from arbitrary closed heads `zero` and `succ`. -/
def numeral {ζ : Sigs} (zero succ : Expr ζ 0 0) : Nat → Expr ζ 0 0
  | 0     => zero
  | k + 1 => .app succ (numeral zero succ k)

/-- Closed heads for `Nat`, `Nat.zero`, `Nat.succ` with every numeral typed. -/
structure Peano {ζ : Sigs} (E : Env ζ) where
  nat    : Expr ζ 0 0
  zero   : Expr ζ 0 0
  succ   : Expr ζ 0 0
  lit_ty : ∀ k : Nat, E ⊢₀ numeral zero succ k : nat

def Peano.lit {ζ : Sigs} {E : Env ζ} (P : Peano E) (k : Nat) : Expr ζ 0 0 :=
  numeral P.zero P.succ k

/-- Closed heads for `Bool`, `Bool.false`, `Bool.true`. No external typing field is needed. -/
structure Bools {ζ : Sigs} (E : Env ζ) where
  bool : Expr ζ 0 0
  ff   : Expr ζ 0 0
  tt   : Expr ζ 0 0

def Bools.lit {ζ : Sigs} {E : Env ζ} (Bl : Bools E) (v : Bool) : Expr ζ 0 0 :=
  if v then Bl.tt else Bl.ff

/-- Defining equation of a `Nat`-valued binary operation on closed numerals. -/
def NatEq {ζ : Sigs} {E : Env ζ} (P : Peano E) (op : Expr ζ 0 0) (f : Nat → Nat → Nat) : Prop :=
  ∀ a b : Nat, E ⊢₀ ap₂ op (P.lit a) (P.lit b) ≡ P.lit (f a b) : P.nat

/-- Defining equation of a `Bool`-valued binary operation on closed numerals. -/
def BoolEq {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (op : Expr ζ 0 0)
    (f : Nat → Nat → Bool) : Prop :=
  ∀ a b : Nat, E ⊢₀ ap₂ op (P.lit a) (P.lit b) ≡ Bl.lit (f a b) : Bl.bool

/-- Unified defining equation for all 14 operations. -/
def OpEq {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Option (Bools E))
    (op : NatBinOp) (h : Expr ζ 0 0) : Prop :=
  match op.natFn, op.boolFn with
  | some f, _      => NatEq P h f
  | none,   some f => ∃ B, Bl = some B ∧ BoolEq P B h f
  | none,   none   => False

/-- The exact pair of closed judgments established by `Verifier::holds` (`native.rs:513-531`).
A typing schema (`Verifier::typed`, `:534-536`) is the diagonal case `rhs = lhs`. -/
structure ClosedCheck {ζ : Sigs} (E : Env ζ) {k : Nat}
    (Γ₀ : Ctx ζ 0 0 k) (T lhs rhs : Expr ζ 0 k) : Prop where
  type : ∃ u : Level 0, E ⊢₀ Γ₀.pi T : .sort u
  conv : E ⊢₀ Γ₀.lam lhs ≡ Γ₀.lam rhs : Γ₀.pi T

/-- Closed-substitution instance of an open schema `Γ₀ ⊢ lhs ≡ rhs : T`. -/
def Inst {ζ : Sigs} (E : Env ζ) {k : Nat}
    (Γ₀ : Ctx ζ 0 0 k) (T lhs rhs : Expr ζ 0 k) : Prop :=
  ∀ σ₁ σ₂ : Subst ζ 0 k 0,
    E[(.nil : Ctx ζ 0 0 0)] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀ →
    E ⊢₀ lhs.subst σ₁ ≡ rhs.subst σ₂ : T.subst σ₁
```

### 1.3 Abstract row-list judgment (`Pred`, `ReservedNatBool`, `native_row_sound`)

Milestone 1b shares the exact 1a interface objects used by [stateful-layer-m1a.md](stateful-layer-m1a.md) §§1, 3–4 and [stateful-layer-m1c.md](stateful-layer-m1c.md) §1 (`Term`, `Row`, `Roles E pre`, `Reads E R ρ`, `RowsDenote E ρ rows`, packaged into `Pred` with `pre` and `supported`), together with the 1a head-denotation function `roleHead P.E P.ρ r ls := P.ρ.head r.name ls` that projects a row's role in `ρ` to its closed head expression in `E` at closed universe levels `ls` (the tree-level counterpart of `denoteCoord E B rc ls`, `EndStatement/Syntax.lean:487`).

```lean
/-- Shared 1a predecessor interface (identical to `stateful-layer-m1c.md` §1). -/
structure Pred where
  ζ       : Sigs
  E       : Env ζ
  wf      : EnvWF E
  rows    : List Row
  ρ       : Roles ζ
  denotes : RowsDenote E ρ rows

/-- Reserved `Nat` and `Bool` rows present in `P.rows`, using 1a's fixed `roleHead P.E P.ρ`
(not a free map). -/
structure ReservedNatBool (P : Pred) where
  natRows   : Row × Row × Row
  natMem    : natRows.1 ∈ P.rows ∧ natRows.2.1 ∈ P.rows ∧ natRows.2.2 ∈ P.rows
  natTyped  : ∃ nat zero succ,
    roleHead P.E P.ρ natRows.1 [] = some nat ∧
    roleHead P.E P.ρ natRows.2.1 [] = some zero ∧
    roleHead P.E P.ρ natRows.2.2 [] = some succ ∧
    (P.E ⊢₀ zero : nat) ∧ (P.E ⊢₀ succ : .forallE nat nat.wk)
  boolRows  : Option (Row × Row × Row)
  boolMem   : ∀ rB rF rT, boolRows = some (rB, rF, rT) → rB ∈ P.rows ∧ rF ∈ P.rows ∧ rT ∈ P.rows
  boolHeads : ∀ rB rF rT, boolRows = some (rB, rF, rT) →
    ∃ bool ff tt,
      roleHead P.E P.ρ rB [] = some bool ∧
      roleHead P.E P.ρ rF [] = some ff ∧
      roleHead P.E P.ρ rT [] = some tt
```

From `R : ReservedNatBool P`:
- `R.peano` constructs `Peano P.E` via `peano_of_typing P.wf` (§2.4), with `nat`, `zero`, `succ` from `R.natTyped` (exported with `ReservedNatBool.peano_heads` stating that `R.peano.{nat,zero,succ}` are the `roleHead`s of `R.natRows`).
- **Who discharges `natTyped` (and `ReservedNatBool P`):** Milestone 1a, via a lemma `reserved_nat_typed` from `P.denotes` (`RowsDenote`) at the rows named `Nat`, `Nat.zero`, `Nat.succ` (and `Bool`, `Bool.false`, `Bool.true` when present). The model's reserved-name check (`builtins::validate`, `builtins.rs:171–175, 195–203`) enforces that reserved rows have their canonical shapes and are safe (depending on reserved rows being safe, the kernel option decided for finding C, so they live in the logical environment `P.E`), from which the two constructors' head terms are typed by `Defeq.ctorDF` (the exact step of [inductive-theory.md](inductive-theory.md) §11 item 5, "Nat").
- `R.bools : Option (Bools P.E)` is `some ⟨bool, ff, tt⟩` when `R.boolRows = some (rB, rF, rT)` and `none` otherwise (exported with `ReservedNatBool.bools_heads` stating that those heads are the `roleHead`s of `rB`, `rF`, `rT`).

Given a row `rOp ∈ P.rows` with `roleHead P.E P.ρ rOp [] = some hOp`, **a verified schema certificate over `P`** is `VerifiedClosed R.peano R.bools op hOp` (defined identically to `Verified` in §5.5, with `ClosedCheck` in place of `Inst`, or directly `Verified` via `inst_of_closed`, §2.3). The top-level theorem of Milestone 1b is:

```lean
/-- **Milestone 1b headline theorem (abstract row-list interface).**
For any predecessor `P : Pred` (an abstract row list `P.rows` denoting a well-formed `Metalean`
environment `P.E`), reserved `Nat`/`Bool` rows `R : ReservedNatBool P`, and any row `rOp ∈ P.rows`
whose role head in `P.ρ` is `hOp` and whose `native.rs` schemas hold as closed `Metalean` checks
(together with those of its `NatBinOp.deps`), `hOp` satisfies the defining equation of `op` on
every pair of Peano numerals, at every universe level `ℓ` and every local context `Γ`. -/
theorem native_row_sound (P : Pred) (R : ReservedNatBool P)
    {rOp : Row} {op : NatBinOp} {hOp : Expr P.ζ 0 0}
    (hMem : rOp ∈ P.rows) (hHead : roleHead P.E P.ρ rOp [] = some hOp)
    (hVer : VerifiedClosed R.peano R.bools op hOp) :
    OpEq R.peano R.bools op hOp ∧
    (∀ f, op.natFn = some f →
      ∀ ⦃ℓ n : Nat⦄ (Γ : Ctx P.ζ ℓ 0 n) (a b : Nat),
        P.E[Γ] ⊢ ((ap₂ hOp (R.peano.lit a) (R.peano.lit b)).instLevel Fin.elim0).wkClosed ≡
          ((R.peano.lit (f a b)).instLevel Fin.elim0).wkClosed :
          (R.peano.nat.instLevel Fin.elim0).wkClosed) ∧
    (∀ f, op.boolFn = some f →
      ∃ Bl, R.bools = some Bl ∧
        ∀ ⦃ℓ n : Nat⦄ (Γ : Ctx P.ζ ℓ 0 n) (a b : Nat),
          P.E[Γ] ⊢ ((ap₂ hOp (R.peano.lit a) (R.peano.lit b)).instLevel Fin.elim0).wkClosed ≡
            ((Bl.lit (f a b)).instLevel Fin.elim0).wkClosed :
            (Bl.bool.instLevel Fin.elim0).wkClosed)
```

### 1.4 Fitting both §3.6 decision-1 options and `WorldAgreesC.nativeSound`

- **If `K` states checks as calculus judgments (plan §3.5 decision 1):** `K.Sound` supplies `P : Pred` for the rows before each check, and Milestone 1a's `reserved_nat_typed` supplies `R : ReservedNatBool P` from `P.denotes` whenever `Nat` is installed. Whenever a check or query uses a native `Nat` operation at row `rOp`, Milestone 3's simulation of `native::authorized` (using the `Layered/Check/Verifier*.lean` files already on trunk `4a07cef17c`, see §6.3) produces `VerifiedClosed R.peano R.bools op hOp` directly from the returned `Verifier::holds` calls; `native_row_sound` yields `OpEq` and its lifted `Defeq` in any context `Γ`.
- **If `K` ran an evaluator:** `K`'s evaluator invokes native arithmetic only after checking the same schemas; soundness of `K`'s native evaluation step calls `native_row_sound` on the exact same `Pred` and `ReservedNatBool P` (from 1a).
- **Specialization to `WorldAgreesC.nativeSound` (outside milestone 1b — belongs to the `Layered` / Milestone 3 bridge, since `Model` must not import `Layered`):** instantiate `Row := U32`, `P.rows` := the domain of safe rows of `W`, `roleHead E B n ls := B.resolve n >>= B.coord >>= (denoteCoord E B · ls)`. The `natTyped` fields come from the reserved-`Nat` clause of `reservedBuiltins` (`Layered/Nbe/Motives.lean:890–893`, *read*), and `litN E B k = some (R.peano.lit k)` by induction on `k` from `litC E B \`Nat.zero [] = some R.peano.zero` and `litC E B \`Nat.succ [] = some R.peano.succ` (`EndStatement/Syntax.lean:524–530`). Then `nativeField_of_row_sound` is a 15-line case split on `NativeResult W op x y r` (`Layered/Nbe/Judgments.lean:323–342`), exactly as in [host-theory.md](host-theory.md) §4.4.

---

## 2. Closed checks to open rules and instances

Every `Metalean` theorem cited here exists on trunk `4a07cef17c` (*read*).

| Trunk lemma | Location on `4a07cef17c` | Role |
| --- | --- | --- |
| `Rule`, `Rule.inst` | `Metalean/Checker/Acceleration/Rule.lean:19, 25` | Open defeq rule over `Γ₀`, instantiated at convertible substitutions |
| `Ctx.pi_isType_invR` | `Metalean/Typing/Telescope.lean:265` | `E[Γ] ⊢ Δ.pi e : .sort l` ⇒ `E[Γ ++ Δ] ⊢ ok ∧ E[Γ ++ Δ] ⊢ e typ` |
| `Ctx.lam_wkClosed_apps_beta` | `Metalean/Checker/Value/PartialHead.lean:132` | `E[Γ] ⊢ ((Δ.lam body).wkClosed).apps xs : T` ⇒ `≡ body.subst xs : T` |
| `pi_wkClosed_apps_aux` | `Layered/Nbe/Sound/ProjectionAndEtaRules.lean:1811` | Typing of `f.apps xs` from `f : (Δ.pi ret).wkClosed`; generalized to congruence below |
| `Defeq.wkClosed`, `CtxWF.var`, `SubstWF.id` | `Metalean/Typing/Context.lean:37, 66, 106` | Closed weakening, identity substitution typing |
| `Defeq.instLevel` | `Metalean/Typing/InstLevel.lean` | Universe-level instantiation of `Defeq` |
| `Defeq.left`, `Defeq.regular`, `Defeq.appDF`, `Defeq.defeqDF` | `Metalean/Typing/Defs.lean` | Regularity, dependent application congruence, type conversion |
| `SubstEq.nil`, `SubstEq.extend` | `Metalean/Typing/Substitution.lean` | Building `E[Γ] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀` entry by entry |
| `Expr.subst_id`, `Expr.inst_wk`, `Expr.wkN_subst`, `Expr.subst_closed`, `Expr.wkClosed_subst` | `Metalean/Syntax/Expr.lean:528`, `Substitution.lean:37, 58, 79, 88` | Substitution identities (already `@[simp]`) |

### 2.1 Lemma `pi_wkClosed_apps_congr`

```lean
theorem pi_wkClosed_apps_congr {ζ : Sigs} {E : Env ζ} {ℓ n k : Nat}
    {Γ : Ctx ζ ℓ 0 n} (Δ : Ctx ζ ℓ 0 k) (ret : Expr ζ ℓ k)
    {f₁ f₂ : Expr ζ ℓ n} (xs : Fin k → Expr ζ ℓ n)
    (hTele : E[Δ] ⊢ ok) (hRet : E[Δ] ⊢ ret typ)
    (hf : E[Γ] ⊢ f₁ ≡ f₂ : (Δ.pi ret).wkClosed)
    (hxs : E[Γ] ⊢ xs ⊣ Δ) :
    E[Γ] ⊢ f₁.apps xs ≡ f₂.apps xs : ret.subst xs
```

*Paper proof.* Generalize `k` to `0 + k` (exact pattern of `pi_wkClosed_apps_aux`, `ProjectionAndEtaRules.lean:1811–1860`, *read*) and induct on `Δ` using `Tele.addInduction`:
- `nil`: `xs = Fin.elim0`, `ret.subst Fin.elim0 = ret.wkClosed` (`Expr.subst_closed`), `(Ctx.nil.pi ret).wkClosed = ret.wkClosed`, and `f.apps Fin.elim0 = f`; exact `hf`.
- `snoc m Δ₀ t ih`: peel `hTele` into `hΔ₀ : E[Δ₀] ⊢ ok` and `⟨u, ht⟩ : E[Δ₀] ⊢ t typ`; `⟨v, hret⟩ := hRet` gives `E[Δ₀] ⊢ .forallE t ret typ` by `Defeq.forallEDF ht hret hret`. Restrict `hxs` to `hxs0` on `Δ₀` via `Ctx.get_castSucc` and `Expr.wk_subst`. By `ih`, `hfn : E[Γ] ⊢ f₁.apps (xs ∘ castSucc) ≡ f₂.apps (xs ∘ castSucc) : .forallE (t.subst xs₀) (ret.subst (Subst.lift xs₀))`. Extract `hlast : E[Γ] ⊢ xs (Fin.last m) : t.subst xs₀` from `hxs (Fin.last m)`. Substitute `ht` and `hret` along `hxs0` and `hxs0.lift ⟨u, ht⟩`. Apply `Defeq.appDF ht_sub hret_sub hfn hlast (hret_sub.inst_congr hlast)` — note `Defeq.appDF` already accepts a conversion `hfn` on the function position! Rewrite `(ret.subst (Subst.lift xs₀)).inst (xs (Fin.last m)) = ret.subst xs` (`Expr.inst_subst_lift`) and `Expr.apps_last`. ∎

### 2.2 Lemma `rule_of_closed`

```lean
theorem rule_of_closed {ζ : Sigs} {E : Env ζ} {k : Nat}
    {Γ₀ : Ctx ζ 0 0 k} {T lhs rhs : Expr ζ 0 k}
    (hE : EnvWF E) (h : ClosedCheck E Γ₀ T lhs rhs) :
    Metalean.Checker.Acceleration.Rule E Γ₀ lhs rhs T
```

*Paper proof.*
1. `obtain ⟨u, hPi⟩ := h.type`. Apply `Ctx.pi_isType_invR Γ₀ .nil hPi` (`Telescope.lean:265`) to get `hΓ₀ : E[Γ₀] ⊢ ok` and `hT : E[Γ₀] ⊢ T typ`.
2. Weaken `h.conv` to `Γ₀` by `Defeq.wkClosed`:
   `hWk : E[Γ₀] ⊢ (Γ₀.lam lhs).wkClosed ≡ (Γ₀.lam rhs).wkClosed : (Γ₀.pi T).wkClosed`.
3. Apply `pi_wkClosed_apps_congr Γ₀ T (fun v => .var v) hΓ₀ hT hWk (SubstWF.id hΓ₀)` and rewrite `T.subst Subst.id = T` (`Expr.subst_id`):
   `hApps : E[Γ₀] ⊢ ((Γ₀.lam lhs).wkClosed).apps Var ≡ ((Γ₀.lam rhs).wkClosed).apps Var : T`.
4. `Defeq.left hApps` and `Defeq.left hApps.symm` give typing of both sides at `T`. Apply `Ctx.lam_wkClosed_apps_beta Γ₀ lhs Var hE hΓ₀` (`PartialHead.lean:132`) and symmetrically for `rhs`, rewriting `lhs.subst Subst.id = lhs` and `rhs.subst Subst.id = rhs`:
   `hβL : E[Γ₀] ⊢ ((Γ₀.lam lhs).wkClosed).apps Var ≡ lhs : T`,
   `hβR : E[Γ₀] ⊢ ((Γ₀.lam rhs).wkClosed).apps Var ≡ rhs : T`.
5. `⟨hΓ₀, hβL.symm.trans (hApps.trans hβR)⟩`. No η and no Π-extensionality are used. ∎

### 2.3 Lemma `inst_of_closed`

```lean
theorem inst_of_closed {ζ : Sigs} {E : Env ζ} {k : Nat}
    {Γ₀ : Ctx ζ 0 0 k} {T lhs rhs : Expr ζ 0 k}
    (hE : EnvWF E) (h : ClosedCheck E Γ₀ T lhs rhs) :
    Inst E Γ₀ T lhs rhs :=
  fun _ _ hσ => (rule_of_closed hE h).inst hσ
```

*Paper proof.* Direct composition of `rule_of_closed` and `Rule.inst` (`Rule.lean:25`). Note that for a closed schema (`k = 0`, `Γ₀ = .nil`), `inst_of_closed` at `σ₁ = σ₂ = Fin.elim0` (`SubstEq.nil`) recovers `E ⊢₀ lhs ≡ rhs : T` directly (or even more directly, `h.conv` already is `E ⊢₀ lhs ≡ rhs : T` when `Γ₀ = .nil`). ∎

### 2.4 Helpers `peano_of_typing` and `opEq_lift_ctx`

```lean
theorem peano_of_typing {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {nat zero succ : Expr ζ 0 0}
    (hZ : E ⊢₀ zero : nat) (hS : E ⊢₀ succ : .forallE nat nat.wk) :
    ∀ k : Nat, E ⊢₀ numeral zero succ k : nat
```

*Paper proof.* By regularity (`Defeq.regular hE .nil hS`), `⟨u, hPi⟩ : E ⊢₀ .forallE nat nat.wk typ`; invert via `Defeq.forallE_inv` to get `hNat : E ⊢₀ nat : .sort v₁` and `hNatWk : E[Ctx.nil.snoc nat] ⊢ nat.wk : .sort v₂`. Induct on `k`:
- `k = 0`: `hZ`.
- `k + 1`: given `ih : E ⊢₀ numeral zero succ k : nat`, apply `Defeq.appDF hNat hNatWk hS ih (hNatWk.inst_congr ih)` and rewrite `nat.wk.inst (numeral zero succ k) = nat` (`Expr.inst_wk`, `Substitution.lean:37`). ∎

```lean
theorem opEq_lift_nat {ζ : Sigs} {E : Env ζ} {P : Peano E} {op : Expr ζ 0 0}
    {f : Nat → Nat → Nat} (h : NatEq P op f) :
    ∀ ⦃ℓ n : Nat⦄ (Γ : Ctx ζ ℓ 0 n) (a b : Nat),
      E[Γ] ⊢ ((ap₂ op (P.lit a) (P.lit b)).instLevel Fin.elim0).wkClosed ≡
        ((P.lit (f a b)).instLevel Fin.elim0).wkClosed :
        (P.nat.instLevel Fin.elim0).wkClosed

theorem opEq_lift_bool {ζ : Sigs} {E : Env ζ} {P : Peano E} {Bl : Bools E} {op : Expr ζ 0 0}
    {f : Nat → Nat → Bool} (h : BoolEq P Bl op f) :
    ∀ ⦃ℓ n : Nat⦄ (Γ : Ctx ζ ℓ 0 n) (a b : Nat),
      E[Γ] ⊢ ((ap₂ op (P.lit a) (P.lit b)).instLevel Fin.elim0).wkClosed ≡
        ((Bl.lit (f a b)).instLevel Fin.elim0).wkClosed :
        (Bl.bool.instLevel Fin.elim0).wkClosed
```

*Paper proof.* `((h a b).instLevel Fin.elim0).wkClosed (Γ := Γ)` (exact pattern of `NatOpEq.ofClosed`/`BoolOpEq.ofClosed`, `Metalean/Checker/Acceleration/Operations.lean:28–42`, *read*). ∎

---

## 3. Schema builders, telescopes, and substitution discipline

Every `Verifier` builder in `native.rs:445–508` (*read*) is mirrored by a depth-polymorphic Lean combinator over `Expr ζ 0 n`. Closed heads `h : Expr ζ 0 0` embed at depth `n` via `h.wkClosed (n := n)` (`w h`), matching `Verifier::c` (`:450`) and `Verifier::c1` (`:454`, where universe levels `1` are already baked into the closed head `Expr ζ 0 0`).

```lean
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

/-- Telescope variable `i` of a telescope of length `k` (`0` is outermost, `k - 1` is innermost). -/
abbrev v {k : Nat} (i : Nat) (hi : i < k := by omega) : Expr ζ 0 k := .var ⟨i, hi⟩

/-- Telescope constructors for `k = 0..6`, outermost entry first. -/
abbrev tele0 : Ctx ζ 0 0 0 := .nil
abbrev tele1 (t0 : Expr ζ 0 0) : Ctx ζ 0 0 1 := (.nil).snoc t0
abbrev tele2 (t0 : Expr ζ 0 0) (t1 : Expr ζ 0 1) : Ctx ζ 0 0 2 := (tele1 t0).snoc t1
abbrev tele3 (t0 : Expr ζ 0 0) (t1 : Expr ζ 0 1) (t2 : Expr ζ 0 2) : Ctx ζ 0 0 3 :=
  (tele2 t0 t1).snoc t2
abbrev tele4 (t0 : Expr ζ 0 0) (t1 : Expr ζ 0 1) (t2 : Expr ζ 0 2) (t3 : Expr ζ 0 3) :
    Ctx ζ 0 0 4 := (tele3 t0 t1 t2).snoc t3
abbrev tele5 (t0 : Expr ζ 0 0) (t1 : Expr ζ 0 1) (t2 : Expr ζ 0 2) (t3 : Expr ζ 0 3)
    (t4 : Expr ζ 0 4) : Ctx ζ 0 0 5 := (tele4 t0 t1 t2 t3).snoc t4
abbrev tele6 (t0 : Expr ζ 0 0) (t1 : Expr ζ 0 1) (t2 : Expr ζ 0 2) (t3 : Expr ζ 0 3)
    (t4 : Expr ζ 0 4) (t5 : Expr ζ 0 5) : Ctx ζ 0 0 6 := (tele5 t0 t1 t2 t3 t4).snoc t5

end Builders
```

### 3.1 Uniform substitution lemmas (`@[simp]`)

Every combinator commutes with `Expr.subst σ` (`σ : Subst ζ 0 k m`):

- `w_subst`: `(w h).subst σ = w h` (`Expr.wkClosed_subst`, `Substitution.lean:88`, already `@[simp]`).
- `ap_subst`: `(ap f args).subst σ = ap (f.subst σ) (args.map (·.subst σ))` (induction on `args`).
- `ap₂_subst`: `(ap₂ f a b).subst σ = ap₂ (f.subst σ) (a.subst σ) (b.subst σ)` (`rfl`).
- `prop_subst`: `(prop : Expr ζ 0 k).subst σ = prop` (`rfl`).
- `arrow_subst`: `(arrow d b).subst σ = arrow (d.subst σ) (b.subst σ)` (by `Expr.subst` + `Expr.wkN_subst` at `k = 1`, `Substitution.lean:58`).
- `konst_subst`: `(konst d b).subst σ = konst (d.subst σ) (b.subst σ)` (by `Expr.subst` + `Expr.wkN_subst` at `k = 1`).
- **Dependent-binder builders** (such as `onPositive`, `onFits`, `recTy`, `recursion`, `euclidOnFalse`, `bitsOnFalse`, `bitsLam`): written parametrically at depth `n` by weakening outer arguments across each `.lam`/`.forallE` binder with `.wk`, so for any builder `B a₁ … aₘ : Expr ζ 0 n` that binds `r` inner variables, `(B a₁ … aₘ).subst σ = B (a₁.subst σ) … (aₘ.subst σ)` follows mechanically by `Expr.subst` and `r` applications of `Expr.wkN_subst` at `k = 1` (and `Expr.wkClosed_subst` for closed heads `w h`).
- **Crucial special case (`bitsLam_subst`):** In `BitsSch.bodyBeta` (`native.rs:1895–1899`), `BitsHeads.lam … (v 0)` has `g = v 0` (outermost telescope variable at depth 4) inside three inner lambdas `(n : Nat) (m : Nat) (R : recTy ⟨n, m⟩)`. When instantiated at `σ = [fn, P.lit a, P.lit b, R]` with `fn : Expr ζ 0 0` closed, pushing `Subst.lift` through the three lambdas and applying `Expr.wkN_subst` thrice gives `((v 0).wk.wk.wk).subst (lift³ σ) = ((v 0).subst σ).wk.wk.wk = fn.wk.wk.wk`, hence:
  `(BitsHeads.lam … (v 0)).subst σ = BitsHeads.lam … fn`,
  matching the exact closed `body = BitsHeads.lam … fn` passed to `UnfoldSch` (`native.rs:1997–1998`).

### 3.2 Instantiating an `Inst` rule at closed arguments (`inst_k`)

For `k ∈ {0..6}`, we define small helper lemmas `inst0`..`inst6` (analogous to `rule_have`, `Metalean/Checker/Acceleration/Rule.lean:39–55`, *read*) that assemble `σ₁, σ₂ : Subst ζ 0 k 0` via `SubstEq.nil` and `k` uses of `SubstEq.extend`, reducing `lhs.subst σ₁`, `rhs.subst σ₂`, and `T.subst σ₁` using the `@[simp]` lemmas of §3.1. Crucially, `SubstEq.extend` checks each entry `i` at `Γ₀[i].subst σ₁` — the **left** substitution — matching `FA/Schema.lean:155–160` (*read*). Every proof step below applies `Inst` via `inst0`..`inst6`.

---

## 4. Shared schema families and combinator proofs

In §§4–5, fix `ζ : Sigs`, `E : Env ζ`, `P : Peano E`. For readability inside schema code blocks, `N` denotes `w P.nat`, `Z` denotes `w P.zero`, `S e` denotes `.app (w P.succ) e`, `L k` denotes `w (P.lit k)`, and `B` denotes `w Bl.bool`, `BL v` denotes `w (Bl.lit v)`. Each family structure holds `Inst` fields; `ClosedCheck` versions (used in `VerifiedClosed`) are identical with `ClosedCheck` in place of `Inst`, converted uniformly by `inst_of_closed hE` (§2.3).

### 4.1 Decidability (`DiteSch`, `DecSch`, `DecBoolSch` — `native.rs:723–895`)

Matches `FA/Decide/Basic.lean` and `FA/Decide/Structure.lean` (*read*).

```lean
/-- Six closed heads for Lean 4.35 structure `Decidable` (`native.rs:723-732`).
`dite` is already instantiated at universe level `1` (`native.rs:743`). -/
structure LogicHeads {ζ : Sigs} (E : Env ζ) where
  dite           : Expr ζ 0 0  -- `dite.{1}`
  decidable      : Expr ζ 0 0  -- `Decidable`
  intro          : Expr ζ 0 0  -- `Decidable.intro`
  false_         : Expr ζ 0 0  -- `False`
  reflects       : Expr ζ 0 0  -- `Bool.Reflects`
  reflectsDecide : Expr ζ 0 0  -- `Decidable.reflects_decide`

namespace LogicHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E) {n : Nat}

def not (p : Expr ζ 0 n) : Expr ζ 0 n := arrow p (w L.false_)
def dec (p : Expr ζ 0 n) : Expr ζ 0 n := .app (w L.decidable) p
def diteNat (p d t e : Expr ζ 0 n) : Expr ζ 0 n := ap (w L.dite) [w P.nat, p, d, t, e]
def cditeNat (p d x y : Expr ζ 0 n) : Expr ζ 0 n :=
  diteNat P L p d (konst p x) (konst (L.not p) y)
def introApp (p b r : Expr ζ 0 n) : Expr ζ 0 n := ap (w L.intro) [p, b, r]
def reflApp (b p : Expr ζ 0 n) : Expr ζ 0 n := ap₂ (w L.reflects) b p
def reflDecApp (p d : Expr ζ 0 n) : Expr ζ 0 n := ap₂ (w L.reflectsDecide) p d

end LogicHeads

/-- `dite_schemas` (`native.rs:766-825`; 7 schemas = 3 + 2×2). Matches `FA/Decide/Structure.lean:56-83`. -/
structure DiteSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (L : LogicHeads E) : Prop where
  /-- `:772-781`: `(P : Prop) (d : Dec P) (t : P → Nat) (e : ¬P → Nat) ⊢ dite P d t e : Nat` -/
  congr : Inst E (tele4 prop (L.dec (v 0)) (arrow (v 0) N) (arrow (L.not (v 0)) N))
    N (L.diteNat P (v 0) (v 1) (v 2) (v 3)) (L.diteNat P (v 0) (v 1) (v 2) (v 3))
  /-- `:783-794`: `(P) (β : Bool) (r : Reflects β P) (t) (e) ⊢ dite P (intro P β r) t e : Nat` -/
  intro : Inst E (tele5 prop B (L.reflApp (v 1) (v 0)) (arrow (v 0) N) (arrow (L.not (v 0)) N))
    N (L.diteNat P (v 0) (L.introApp (v 0) (v 1) (v 2)) (v 3) (v 4))
      (L.diteNat P (v 0) (L.introApp (v 0) (v 1) (v 2)) (v 3) (v 4))
  /-- `:796-799`: `(P : Prop) (β : Bool) ⊢ Reflects β P : Prop` -/
  reflectsCongr : Inst E (tele2 prop B) prop (L.reflApp (v 1) (v 0)) (L.reflApp (v 1) (v 0))
  /-- `:805-816`: `(P) (r : Reflects v P) (t) (e) ⊢ dite P (intro P v r) t e ≡ (if v then t else e) r : Nat` -/
  lit : ∀ val : Bool,
    Inst E (tele4 prop (L.reflApp (BL val) (v 0)) (arrow (v 0) N) (arrow (L.not (v 0)) N))
      N (L.diteNat P (v 0) (L.introApp (v 0) (BL val) (v 1)) (v 2) (v 3))
        (.app (if val then v 2 else v 3) (v 1))
  /-- `:818-821`: `(P : Prop) ⊢ Reflects v P ≡ (if v then P else ¬P) : Prop` -/
  reflectsLit : ∀ val : Bool,
    Inst E (tele1 prop) prop (L.reflApp (BL val) (v 0)) (if val then v 0 else L.not (v 0))

/-- `decides` (`native.rs:829-853`; 3 schemas). Used for `≤`/`Nat.decLe`/`Nat.ble` and `=`/`instDecidableEqNat`/`Nat.beq`. -/
structure DecSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E)
    (rel : ∀ {n}, Expr ζ 0 n → Expr ζ 0 n → Expr ζ 0 n)
    (decInst boolOp : Expr ζ 0 0) : Prop where
  /-- `:832-835`: `(y x : Nat) ⊢ rel y x : Prop` -/
  propType : Inst E (tele2 N N) prop (rel (v 0) (v 1)) (rel (v 0) (v 1))
  /-- `:836-844`: `(y x : Nat) ⊢ dec y x ≡ intro (rel y x) (op y x) (reflects_decide (rel y x) (dec y x))` -/
  unfold : Inst E (tele2 N N) (L.dec (rel (v 0) (v 1)))
    (ap₂ (w decInst) (v 0) (v 1))
    (L.introApp (rel (v 0) (v 1)) (ap₂ (w boolOp) (v 0) (v 1))
      (L.reflDecApp (rel (v 0) (v 1)) (ap₂ (w decInst) (v 0) (v 1))))
  /-- `:845-852`: `(y x : Nat) ⊢ reflects_decide (rel y x) (dec y x) : Reflects (op y x) (rel y x)` -/
  reflects : Inst E (tele2 N N) (L.reflApp (ap₂ (w boolOp) (v 0) (v 1)) (rel (v 0) (v 1)))
    (L.reflDecApp (rel (v 0) (v 1)) (ap₂ (w decInst) (v 0) (v 1)))
    (L.reflDecApp (rel (v 0) (v 1)) (ap₂ (w decInst) (v 0) (v 1)))

/-- `decides_bool` (`native.rs:869-895`; 14 schemas = 4×3 + 2). `eqHead` is `Eq.{1}`. -/
structure DecBoolSch {ζ : Sigs} {E : Env ζ} (Bl : Bools E) (L : LogicHeads E)
    (eqHead decEqBool : Expr ζ 0 0) : Prop where
  /-- `:877-878`: `⊢ Eq.{1} Bool u v : Prop` -/
  propType : ∀ u v : Bool,
    Inst E tele0 prop (ap eqHead [Bl.bool, Bl.lit u, Bl.lit v]) (ap eqHead [Bl.bool, Bl.lit u, Bl.lit v])
  /-- `:879-883`: `⊢ decEqBool u v ≡ intro p (u == v) (reflects_decide p (decEqBool u v)) : Dec p` -/
  unfold : ∀ u v : Bool,
    let p := ap eqHead [Bl.bool, Bl.lit u, Bl.lit v]
    let d := ap₂ decEqBool (Bl.lit u) (Bl.lit v)
    Inst E tele0 (L.dec p) d (L.introApp p (Bl.lit (u == v)) (L.reflDecApp p d))
  /-- `:884-885`: `⊢ reflects_decide p (decEqBool u v) : Reflects (u == v) p` -/
  reflects : ∀ u v : Bool,
    let p := ap eqHead [Bl.bool, Bl.lit u, Bl.lit v]
    let d := ap₂ decEqBool (Bl.lit u) (Bl.lit v)
    Inst E tele0 (L.reflApp (Bl.lit (u == v)) p) (L.reflDecApp p d) (L.reflDecApp p d)
  /-- `:888-893`: `⊢ lit v : Bool` -/
  boolLitType : ∀ v : Bool, Inst E tele0 Bl.bool (Bl.lit v) (Bl.lit v)

/-- Representation-independent `dite` reduction predicate (`FA/Decide/Basic.lean:119`). -/
def Reduces {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E)
    (propE d : Expr ζ 0 0) (val : Bool) : Prop :=
  ∀ {t e : Expr ζ 0 0},
    (E ⊢₀ t : arrow propE P.nat) →
    (E ⊢₀ e : arrow (L.not propE) P.nat) →
    ∃ h : Expr ζ 0 0,
      (E ⊢₀ h : if val then propE else L.not propE) ∧
      (E ⊢₀ L.diteNat P propE d t e ≡ .app (if val then t else e) h : P.nat)
```

**Named lemmas of §4.1** (exact translation of `FA/Decide/Structure.lean:94–318`, *read*):

1. **`dite_reduces`** (`DiteSch P Bl L → E ⊢₀ p : prop → E ⊢₀ t : arrow p P.nat → E ⊢₀ e : arrow (L.not p) P.nat → E ⊢₀ d ≡ L.introApp p β (L.reflDecApp p d) : L.dec p → E ⊢₀ L.reflDecApp p d : L.reflApp β p → E ⊢₀ β ≡ Bl.lit val : Bl.bool → ∃ h, (E ⊢₀ h : if val then p else L.not p) ∧ (E ⊢₀ L.diteNat P p d t e ≡ .app (if val then t else e) h : P.nat)`):
   - *Proof.* Let `r := L.reflDecApp p d`.
     1. `c₁` := `DiteSch.congr` at `(p≡p, d ≡ intro p β r, t≡t, e≡e)`.
     2. `c₂` := `DiteSch.intro` at `(p≡p, β ≡ Bl.lit val, r≡r, t≡t, e≡e)` (left-side type of `r` is `Reflects β p`, matching `hr`).
     3. `hty` := `DiteSch.reflectsCongr` at `(p≡p, β ≡ Bl.lit val)`; `hr' := Defeq.defeqDF hr hty`.
     4. `hty'` := `DiteSch.reflectsLit val` at `(p≡p)`; `hr'' := Defeq.defeqDF hr' hty'`.
     5. `c₃` := `DiteSch.lit val` at `(p≡p, r≡r, t≡t, e≡e)` using `hr'`.
     6. Return `⟨r, hr'', c₁.trans (c₂.trans c₃)⟩`. ∎
2. **`decLe_reduces`** (`DiteSch P Bl L → DecSch P L (fun a b => ap₂ (w le) a b) decLe ble → BoolEq P Bl ble (fun a b => decide (a ≤ b)) → ∀ b a, Reduces P L (ap₂ le (P.lit b) (P.lit a)) (ap₂ decLe (P.lit b) (P.lit a)) (decide (b ≤ a))`):
   - *Proof.* Instantiate `DecSch.{propType, unfold, reflects}` at `(P.lit b, P.lit a)` using `P.lit_ty b`, `P.lit_ty a`; combine with `hble b a` and apply `dite_reduces`. ∎
3. **`decEqNat_reduces`** (`DiteSch P Bl L → DecSch P L (fun a b => ap eq [N, a, b]) decEqNat beq → BoolEq P Bl beq (· == ·) → ∀ a b, Reduces P L (ap eq [P.nat, P.lit a, P.lit b]) (ap₂ decEqNat (P.lit a) (P.lit b)) (a == b)`):
   - *Proof.* Same as `decLe_reduces` with `hbeq a b`. ∎
4. **`decEqBool_reduces`** (`DiteSch P Bl L → DecBoolSch Bl L eq decEqBool → ∀ u v, Reduces P L (ap eq [Bl.bool, Bl.lit u, Bl.lit v]) (ap₂ decEqBool (Bl.lit u) (Bl.lit v)) (u == v)`):
   - *Proof.* Instantiate the four closed schemas `DecBoolSch.{propType, unfold, reflects, boolLitType}` at `u, v` and apply `dite_reduces`. ∎

---

### 4.2 Fuel recursion (`FuelSch`, `RecSch` — `native.rs:899–1172`)

Matches `FA/Fuel.lean` (*read*). Every binder order and argument order was checked against `native.rs:926–1158`.

```lean
/-- Five closed heads of a fuel recursion (`native.rs:899-907`). -/
structure FuelHeads {ζ : Sigs} (E : Env ζ) where
  le         : Expr ζ 0 0  -- `Nat.le`
  decLe      : Expr ζ 0 0  -- `Nat.decLe`
  sub        : Expr ζ 0 0  -- `Nat.sub`
  ltSuccSelf : Expr ζ 0 0  -- `Nat.lt_succ_self`
  lemma      : Expr ζ 0 0  -- `Nat.div_rec_fuel_lemma`

/-- Parameterization of one fuel recursion (`native.rs:374-378, 966-975`). -/
structure RecHeads {ζ : Sigs} (E : Env ζ) where
  go       : Expr ζ 0 0    -- `Nat.div.go` or `Nat.modCore.go`
  entry    : Expr ζ 0 0    -- `Nat.div` or `Nat.modCore`
  division : Bool          -- `true` for `div`, `false` for `modCore`

namespace RecHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (R : RecHeads E) {n : Nat}

def goApp (y hy fuel x h : Expr ζ 0 n) : Expr ζ 0 n := ap (w R.go) [y, hy, fuel, x, h]
def stepApp (e : Expr ζ 0 n) : Expr ζ 0 n := if R.division then S e else e
def baseApp (x : Expr ζ 0 n) : Expr ζ 0 n := if R.division then Z else x

end RecHeads

namespace FuelHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E) (F : FuelHeads E) (R : RecHeads E)
  {n : Nat}

def leApp (a b : Expr ζ 0 n) : Expr ζ 0 n := ap₂ (w F.le) a b
def ltApp (a b : Expr ζ 0 n) : Expr ζ 0 n := F.leApp (S a) b
def ltSuccApp (x : Expr ζ 0 n) : Expr ζ 0 n := .app (w F.ltSuccSelf) x
def lemmaApp (x y fuel hy hle h : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w F.lemma) [x, y, fuel, hy, hle, h]

/-- `fun p : 1 ≤ y => go y p (succ x) x (lt_succ_self x)` (`native.rs:978-986`). -/
def onPositive (x y : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (F.leApp (L 1) y)
    (R.goApp y.wk (.var (Fin.last n)) (S x.wk) x.wk (F.ltSuccApp x.wk))

/-- `fun _ : ¬(1 ≤ y) => base x` (`native.rs:988-994`). -/
def onZero (x y : Expr ζ 0 n) : Expr ζ 0 n :=
  konst (L.not (F.leApp (L 1) y)) (R.baseApp P x)

/-- `fun p : y ≤ x => step (go y hy fuel (x - y) (lemma x y fuel hy p h))` (`native.rs:996-1005`). -/
def onFits (y hy fuel x h : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (F.leApp y x)
    (R.stepApp P
      (R.goApp y.wk hy.wk fuel.wk (ap₂ (w F.sub) x.wk y.wk)
        (F.lemmaApp x.wk y.wk fuel.wk hy.wk (.var (Fin.last n)) h.wk)))

/-- `fun _ : ¬(y ≤ x) => base x` (`native.rs:1007-1012`). -/
def onShort (y x : Expr ζ 0 n) : Expr ζ 0 n :=
  konst (L.not (F.leApp y x)) (R.baseApp P x)

/-- Step telescope `(y : Nat) (hy : 1 ≤ y) (fuel : Nat) (x : Nat) (h : succ x ≤ succ fuel)` (`:1015-1027`). -/
abbrev stepTele : Ctx ζ 0 0 5 :=
  tele5 N (F.leApp (L 1) (v 0)) N N (F.ltApp P (v 3) (S (v 2)))

end FuelHeads

/-- `fuel_schemas` (`native.rs:926-957`; 3 schemas). Matches `FA/Fuel.lean:71-89`. -/
structure FuelSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (F : FuelHeads E) : Prop where
  /-- `:930-933`: `(x fuel : Nat) ⊢ succ x ≤ fuel : Prop` -/
  ltCongr : Inst E (tele2 N N) prop (F.ltApp P (v 0) (v 1)) (F.ltApp P (v 0) (v 1))
  /-- `:935-939`: `(x : Nat) ⊢ lt_succ_self x : succ x ≤ succ x` -/
  ltSuccSelfType : Inst E (tele1 N) (F.leApp (S (v 0)) (S (v 0)))
    (F.ltSuccApp (v 0)) (F.ltSuccApp (v 0))
  /-- `:942-956`: `(y) (hy : 1 ≤ y) (fuel) (x) (h : succ x ≤ succ fuel) (hle : y ≤ x) ⊢ lemma … : succ (x - y) ≤ fuel` -/
  fuelLemmaType : Inst E ((F.stepTele P).snoc (F.leApp (v 0) (v 3)))
    (F.ltApp P (ap₂ (w F.sub) (v 3) (v 0)) (v 2))
    (F.lemmaApp (v 3) (v 0) (v 2) (v 1) (v 5) (v 4))
    (F.lemmaApp (v 3) (v 0) (v 2) (v 1) (v 5) (v 4))

/-- `fuel_entry_schemas`..`fuel_step_branch_schemas` (`native.rs:1030-1159`; 12 schemas). Matches `FA/Fuel.lean:179-191`. -/
structure RecSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E)
    (F : FuelHeads E) (R : RecHeads E) : Prop where
  unfold        : Inst E (tele2 N N) N (ap₂ (w R.entry) (v 0) (v 1))
                    (L.diteNat P (F.leApp (L 1) (v 1)) (ap₂ (w F.decLe) (L 1) (v 1))
                      (F.onPositive P R (v 0) (v 1)) (F.onZero P L R (v 0) (v 1)))   -- :1034-1042
  onTrueType    : Inst E (tele2 N N) (arrow (F.leApp (L 1) (v 1)) N)
                    (F.onPositive P R (v 0) (v 1)) (F.onPositive P R (v 0) (v 1))   -- :1044-1049
  onFalseType   : Inst E (tele2 N N) (arrow (L.not (F.leApp (L 1) (v 1))) N)
                    (F.onZero P L R (v 0) (v 1)) (F.onZero P L R (v 0) (v 1))       -- :1050-1056
  onTrueBeta    : Inst E (tele3 N N (F.leApp (L 1) (v 1))) N
                    (.app (F.onPositive P R (v 0) (v 1)) (v 2))
                    (R.goApp (v 1) (v 2) (S (v 0)) (v 0) (F.ltSuccApp (v 0)))       -- :1065-1074
  onFalseBeta   : Inst E (tele3 N N (L.not (F.leApp (L 1) (v 1)))) N
                    (.app (F.onZero P L R (v 0) (v 1)) (v 2)) (R.baseApp P (v 0))   -- :1076-1084
  step          : Inst E (F.stepTele P) N
                    (R.goApp (v 0) (v 1) (S (v 2)) (v 3) (v 4))
                    (L.diteNat P (F.leApp (v 0) (v 3)) (ap₂ (w F.decLe) (v 0) (v 3))
                      (F.onFits P R (v 0) (v 1) (v 2) (v 3) (v 4))
                      (F.onShort P L R (v 0) (v 3)))                                -- :1092-1100
  stepTrueType  : Inst E (F.stepTele P) (arrow (F.leApp (v 0) (v 3)) N)
                    (F.onFits P R (v 0) (v 1) (v 2) (v 3) (v 4))
                    (F.onFits P R (v 0) (v 1) (v 2) (v 3) (v 4))                    -- :1102-1106
  stepFalseType : Inst E (tele2 N N) (arrow (L.not (F.leApp (v 0) (v 1))) N)
                    (F.onShort P L R (v 0) (v 1)) (F.onShort P L R (v 0) (v 1))     -- :1108-1114
  stepTrueBeta  : Inst E ((F.stepTele P).snoc (F.leApp (v 0) (v 3))) N
                    (.app (F.onFits P R (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5))
                    (R.stepApp P
                      (R.goApp (v 0) (v 1) (v 2) (ap₂ (w F.sub) (v 3) (v 0))
                        (F.lemmaApp (v 3) (v 0) (v 2) (v 1) (v 5) (v 4))))          -- :1123-1133
  stepFalseBeta : Inst E (tele3 N N (L.not (F.leApp (v 0) (v 1)))) N
                    (.app (F.onShort P L R (v 0) (v 1)) (v 2)) (R.baseApp P (v 1))  -- :1135-1143
  goCongr       : Inst E (tele5 N (F.leApp (L 1) (v 0)) N N (F.ltApp P (v 3) (v 2))) N
                    (R.goApp (v 0) (v 1) (v 2) (v 3) (v 4))
                    (R.goApp (v 0) (v 1) (v 2) (v 3) (v 4))                         -- :1145-1153
  stepCongr     : Inst E (tele1 N) N (R.stepApp P (v 0)) (R.stepApp P (v 0))        -- :1155-1157

/-- Arithmetic specification satisfied by `R.division = true` (`Nat.div`) or `false` (`Nat.mod`). -/
structure RecComputes {ζ : Sigs} {E : Env ζ} (P : Peano E) (R : RecHeads E)
    (f : Nat → Nat → Nat) : Prop where
  step : ∀ a b, 0 < b → b ≤ a →
    E ⊢₀ R.stepApp P (P.lit (f (a - b) b)) ≡ P.lit (f a b) : P.nat
  base : ∀ a b, b = 0 ∨ a < b →
    E ⊢₀ R.baseApp P (P.lit a) ≡ P.lit (f a b) : P.nat
```

**Named lemmas of §4.2** (exact translation of `FA/Fuel.lean:237–332`, *read*, simplified because `P.lit (k + 1) = .app P.succ (P.lit k)` by `rfl`):

1. **`fuel_go_eval`** (`(∀ b a, Reduces P L (F.leApp (P.lit b) (P.lit a)) (ap₂ F.decLe (P.lit b) (P.lit a)) (decide (b ≤ a))) → FuelSch P F → RecSch P L F R → NatEq P F.sub Nat.sub → RecComputes P R f → ∀ {b}, 0 < b → ∀ {hy}, (E ⊢₀ hy : F.leApp (P.lit 1) (P.lit b)) → ∀ {k a}, a < k → ∀ {hfuel}, (E ⊢₀ hfuel : F.ltApp P (P.lit a) (P.lit k)) → E ⊢₀ R.goApp (P.lit b) hy (P.lit k) (P.lit a) hfuel ≡ P.lit (f a b) : P.nat`):
   - *Proof.* Induction on `k` generalizing `a, hfuel`:
     - `k = 0`: impossible (`a < 0`).
     - `k + 1`: since `P.lit (k + 1) = S (P.lit k)` syntactically, `RecSch.step` at `(P.lit b, hy, P.lit k, P.lit a, hfuel)` gives `c₁ : go b hy (S k) a hfuel ≡ dite (b ≤ a) (decLe b a) (onFits …) (onShort b a)`. `RecSch.stepTrueType` and `RecSch.stepFalseType` type the branches; `hDec b a` gives `⟨p, hp, c₂⟩`.
       - Case `hba : b ≤ a`: `RecSch.stepTrueBeta` gives `c₃ : onFits … p ≡ step (go b hy k (sub a b) (lemma a b k hy p hfuel))`. `FuelSch.fuelLemmaType` gives `hp' : lemma … : succ (sub a b) ≤ k`. `hs := hsub a b : sub a b ≡ P.lit (a - b)`. `FuelSch.ltCongr` at `(hs, P.lit_ty k)` gives `hlt₂ : succ (sub a b) ≤ k ≡ succ (P.lit (a - b)) ≤ k : Prop`. `RecSch.goCongr` at `(b, hy, k, hs, hp')` gives `c₅ : go b hy k (sub a b) (lemma …) ≡ go b hy k (P.lit (a - b)) (lemma …)`. Since `0 < b ≤ a < k + 1`, `a - b < k`, so `ih (by omega) (Defeq.defeqDF hp' hlt₂)` evaluates `go b hy k (P.lit (a - b)) (lemma …)` to `P.lit (f (a - b) b)`. Lift through `RecSch.stepCongr` and chain with `RecComputes.step a b hb hba`.
       - Case `¬(b ≤ a)`: `RecSch.stepFalseBeta` gives `c₃ : onShort b a p ≡ base (P.lit a)`, chained with `RecComputes.base a b (.inr (Nat.lt_of_not_le hba))`. ∎
2. **`fuel_entry_eval`** (same hypotheses → `NatEq P R.entry f`):
   - *Proof.* Given `a, b`: `RecSch.unfold`, `RecSch.onTrueType`, `RecSch.onFalseType`, and `hDec 1 b` give `⟨p, hp, c₂⟩`.
     - Case `1 ≤ b`: `RecSch.onTrueBeta` gives `onPositive a b p ≡ go b p (S a) a (lt_succ_self a)`. `FuelSch.ltSuccSelfType` at `P.lit a` types `lt_succ_self (P.lit a) : F.ltApp P (P.lit a) (P.lit (a + 1))` syntactically (since `P.lit (a + 1) = S (P.lit a)`!). Apply `fuel_go_eval` at `k := a + 1`.
     - Case `¬(1 ≤ b)` (so `b = 0`): `RecSch.onFalseBeta` + `RecComputes.base a b (.inl (by omega))`. ∎

---

### 4.3 Well-founded recursion (`FixSch`, `UnfoldSch` — `native.rs:1270–1690`)

Every one of the 22 schemas of `FixSch` and 4 schemas of `UnfoldSch` was verified term-by-term against `native.rs:1270–1690` and `FA/NatFix.lean:66–318` (*read*).

```lean
/-- Ten closed heads of `WellFounded.Nat.fix` over `(_ : Nat) ×' Nat` (`native.rs:1270-1283`).
Universe arguments `1` are baked into the closed heads:
`sigma`, `mk`, `go` at `[1, 1]`; `cases` at `[1, 1, 1]`; `descent`, `eq` at `[1]`. -/
structure FixHeads {ζ : Sigs} (E : Env ζ) where
  sigma     : Expr ζ 0 0  -- `PSigma.{1, 1}`
  mk        : Expr ζ 0 0  -- `PSigma.mk.{1, 1}`
  cases     : Expr ζ 0 0  -- `PSigma.casesOn.{1, 1, 1}`
  go        : Expr ζ 0 0  -- `WellFounded.Nat.fix.go.{1, 1}`
  eager     : Expr ζ 0 0  -- `WellFounded.Nat.eager`
  descent   : Expr ζ 0 0  -- `WellFounded.Nat.fix._proof_1.{1}` (differs syntactically from `FA/NatFix.lean:135`)
  eq        : Expr ζ 0 0  -- `Eq.{1}`
  decEqNat  : Expr ζ 0 0  -- `instDecidableEqNat`
  decEqBool : Expr ζ 0 0  -- `instDecidableEqBool`
  beq       : Expr ζ 0 0  -- `Nat.beq`

namespace FixHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (L : LogicHeads E)
  (F : FuelHeads E) (X : FixHeads E) {n : Nat}

def family : Expr ζ 0 n := konst N N                                         -- :1285
def sig : Expr ζ 0 n := ap (w X.sigma) [N, FixHeads.family P]                -- :1290
def pair (m k : Expr ζ 0 n) : Expr ζ 0 n := ap (w X.mk) [N, FixHeads.family P, m, k] -- :1296
/-- `fun s => PSigma.casesOn s fun m _ => m` (`:1303-1315`). -/
def measure : Expr ζ 0 n :=
  .lam (X.sig P) (ap (w X.cases) [N, FixHeads.family P, konst (X.sig P) N, .var (Fin.last n),
    .lam N (konst N (.var (Fin.last (n + 1))))])
def mu (s : Expr ζ 0 n) : Expr ζ 0 n := .app (X.measure P) s                 -- :1316
/-- `(y : sig) → μ y < μ s → Nat` (`:1321-1330`). -/
def recTy (s : Expr ζ 0 n) : Expr ζ 0 n :=
  .forallE (X.sig P) (arrow (F.ltApp P (X.mu P (.var (Fin.last n))) (X.mu P s.wk)) N)
/-- `(s : sig) → recTy s → Nat` (`:1332-1339`). -/
def funTy : Expr ζ 0 n :=
  .forallE (X.sig P) (arrow (X.recTy P F (.var (Fin.last n))) N)
def fixGo (g fuel s h : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w X.go) [X.sig P, konst (X.sig P) N, X.measure P, g, fuel, s, h]       -- :1340
def descentApp (k s hs y hy : Expr ζ 0 n) : Expr ζ 0 n :=
  ap (w X.descent) [X.sig P, X.measure P, k, s, hs, y, hy]                   -- :1349
/-- `fun (y : sig) (hy : μ y < μ s) => go g k y (descent k s hs y hy)` (`:1357-1368`). -/
def recursion (g k s hs : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (X.sig P) (.lam (F.ltApp P (X.mu P (.var (Fin.last n))) (X.mu P s.wk))
    (X.fixGo P g.wk.wk k.wk.wk (.var (Fin.last n).castSucc)
      (X.descentApp P k.wk.wk s.wk.wk hs.wk.wk (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1))))))
def eagerApp (e : Expr ζ 0 n) : Expr ζ 0 n := .app (w X.eager) e             -- :1369
def eqApp (α a b : Expr ζ 0 n) : Expr ζ 0 n := ap (w X.eq) [α, a, b]         -- :863
def eqNat (a b : Expr ζ 0 n) : Expr ζ 0 n := X.eqApp N a b                   -- :1383
def ifTrue (t a b : Expr ζ 0 n) : Expr ζ 0 n :=
  L.cditeNat P (X.eqApp B t (BL true)) (ap₂ (w X.decEqBool) t (BL true)) a b -- :1374
def start (m : Expr ζ 0 n) : Expr ζ 0 n := F.ltApp P m (X.eagerApp (S m))    -- :1388
/-- `fun m n (R : recTy ⟨m, n⟩) => g ⟨m, n⟩ R` (`:1394-1405`). -/
def stepLam (g : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam N (.lam N (.lam (X.recTy P F (X.pair P (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1)))))
    (ap g.wk.wk.wk [X.pair P (.var (Fin.last n).castSucc.castSucc) (.var (Fin.last (n + 1)).castSucc),
      .var (Fin.last (n + 2))])))
/-- `(m n : Nat) → recTy ⟨m, n⟩ → Nat` (`:1407-1416`). -/
def stepTy : Expr ζ 0 n :=
  .forallE N (.forallE N
    (arrow (X.recTy P F (X.pair P (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1))))) N))
/-- `(m n : Nat) → m < eager (succ m) → Nat` (`:1418-1426`). -/
def fuelTy : Expr ζ 0 n :=
  .forallE N (.forallE N (arrow (X.start P F (.var (Fin.last n).castSucc)) N))
/-- `fun m n (_ : m < eager (succ m)) => op m n` (`:1428-1437`). -/
def opLam (op : Expr ζ 0 0) : Expr ζ 0 n :=
  .lam N (.lam N (konst (X.start P F (.var (Fin.last n).castSucc))
    (ap₂ (w op) (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1))))))
/-- `fun m n (π : m < eager (succ m)) => go g (eager (succ m)) ⟨m, n⟩ π` (`:1439-1452`). -/
def goLam (g : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam N (.lam N (.lam (X.start P F (.var (Fin.last n).castSucc))
    (X.fixGo P g.wk.wk.wk (X.eagerApp (S (.var (Fin.last n).castSucc.castSucc)))
      (X.pair P (.var (Fin.last n).castSucc.castSucc) (.var (Fin.last (n + 1)).castSucc))
      (.var (Fin.last (n + 2))))))

/-- Step telescope `(G : funTy) (k : Nat) (s : sig) (hs : μ s < succ k)` (`:1455-1467`). -/
abbrev fixTele : Ctx ζ 0 0 4 :=
  tele4 (X.funTy P F) N (X.sig P) (F.ltApp P (X.mu P (v 2)) (S (v 1)))
/-- Step-body telescope `(m n : Nat) (R : recTy ⟨m, n⟩)` (`:1708-1716`). -/
abbrev stepCtx : Ctx ζ 0 0 3 :=
  tele3 N N (X.recTy P F (X.pair P (v 0) (v 1)))

end FixHeads

/-- `fix_schemas` (`native.rs:1470-1660`; all 22 schemas verified term-by-term against `FA/NatFix.lean:189-311`). -/
structure FixSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E)
    (L : LogicHeads E) (F : FuelHeads E) (X : FixHeads E) : Prop where
  -- `fix_recursion_schemas` (`:1470-1519`, 5 schemas)
  goStep        : Inst E (X.fixTele P F) N
                    (X.fixGo P (v 0) (S (v 1)) (v 2) (v 3))
                    (ap (v 0) [v 2, X.recursion P F (v 0) (v 1) (v 2) (v 3)])              -- 1. :1475-1480
  recursionType : Inst E (X.fixTele P F) (X.recTy P F (v 2))
                    (X.recursion P F (v 0) (v 1) (v 2) (v 3))
                    (X.recursion P F (v 0) (v 1) (v 2) (v 3))                              -- 2. :1482-1485
  recursionBeta : Inst E (((X.fixTele P F).snoc (X.sig P)).snoc
                    (F.ltApp P (X.mu P (v 4)) (X.mu P (v 2)))) N
                    (ap (X.recursion P F (v 0) (v 1) (v 2) (v 3)) [v 4, v 5])
                    (X.fixGo P (v 0) (v 1) (v 4) (X.descentApp P (v 1) (v 2) (v 3) (v 4) (v 5))) -- 3. :1487-1498
  recProofType  : Inst E (tele5 N (X.sig P) (F.ltApp P (X.mu P (v 1)) (S (v 0)))
                    (X.sig P) (F.ltApp P (X.mu P (v 3)) (X.mu P (v 1))))
                    (F.ltApp P (X.mu P (v 3)) (v 0))
                    (X.descentApp P (v 0) (v 1) (v 2) (v 3) (v 4))
                    (X.descentApp P (v 0) (v 1) (v 2) (v 3) (v 4))                         -- 4. :1500-1508
  goCongr       : Inst E (tele4 (X.funTy P F) N (X.sig P) (F.ltApp P (X.mu P (v 2)) (v 1))) N
                    (X.fixGo P (v 0) (v 1) (v 2) (v 3)) (X.fixGo P (v 0) (v 1) (v 2) (v 3)) -- 5. :1510-1517
  -- `fix_measure_schemas` (`:1522-1557`, 5 schemas)
  pairCongr     : Inst E (tele2 N N) (X.sig P) (X.pair P (v 0) (v 1)) (X.pair P (v 0) (v 1)) -- 6. :1527-1530
  ltCongr       : Inst E (tele2 (X.sig P) N) prop
                    (F.ltApp P (X.mu P (v 0)) (v 1)) (F.ltApp P (X.mu P (v 0)) (v 1))      -- 7. :1532-1536
  ltMeasure     : Inst E (tele3 N N N) prop
                    (F.ltApp P (X.mu P (X.pair P (v 0) (v 1))) (v 2)) (F.ltApp P (v 0) (v 2)) -- 8. :1538-1545
  eagerUnfold   : Inst E (tele1 N) N
                    (X.eagerApp (v 0)) (X.ifTrue P Bl L (ap₂ (w X.beq) (v 0) (v 0)) (v 0) (v 0)) -- 9. :1547-1551
  eagerCongr    : Inst E (tele1 N) N (X.eagerApp (v 0)) (X.eagerApp (v 0))                 -- 10. :1553-1555
  -- `fix_logic_schemas` (`:1560-1610`, 8 schemas)
  cditeCongr    : Inst E (tele4 prop (L.dec (v 0)) N N) N
                    (L.cditeNat P (v 0) (v 1) (v 2) (v 3)) (L.cditeNat P (v 0) (v 1) (v 2) (v 3)) -- 11. :1566-1572
  constLamType  : Inst E (tele2 prop N) (arrow (v 0) N)
                    (konst (v 0) (v 1)) (konst (v 0) (v 1))                                -- 12. :1574-1578
  constBeta     : Inst E (tele3 prop N (v 0)) N (.app (konst (v 0) (v 1)) (v 2)) (v 1)     -- 13. :1580-1585
  notType       : Inst E (tele1 prop) prop (L.not (v 0)) (L.not (v 0))                     -- 14. :1587-1589
  eqNatType     : Inst E (tele2 N N) prop (X.eqNat P (v 0) (v 1)) (X.eqNat P (v 0) (v 1))  -- 15. :1591-1594
  eqBoolType    : Inst E (tele2 B B) prop (X.eqApp B (v 0) (v 1)) (X.eqApp B (v 0) (v 1))  -- 16. :1595-1598
  decEqBoolType : Inst E (tele2 B B) (L.dec (X.eqApp B (v 0) (v 1)))
                    (ap₂ (w X.decEqBool) (v 0) (v 1)) (ap₂ (w X.decEqBool) (v 0) (v 1))    -- 17. :1600-1605
  trueType      : Inst E tele0 Bl.bool Bl.tt Bl.tt                                         -- 18. :1607-1608
  -- `fix_step_schemas` (`:1613-1660`, 4 schemas)
  stepBeta      : Inst E (tele4 (X.funTy P F) N N (X.recTy P F (X.pair P (v 1) (v 2)))) N
                    (ap (X.stepLam P F (v 0)) [v 1, v 2, v 3])
                    (ap (v 0) [X.pair P (v 1) (v 2), v 3])                                 -- 19. :1617-1626
  stepCongr     : Inst E (tele4 (X.stepTy P F) N N (X.recTy P F (X.pair P (v 1) (v 2)))) N
                    (ap (v 0) [v 1, v 2, v 3]) (ap (v 0) [v 1, v 2, v 3])                  -- 20. :1628-1636
  goLamBeta     : Inst E (tele4 (X.funTy P F) N N (X.start P F (v 1))) N
                    (ap (X.goLam P F (v 0)) [v 1, v 2, v 3])
                    (X.fixGo P (v 0) (X.eagerApp (S (v 1))) (X.pair P (v 1) (v 2)) (v 3))  -- 21. :1638-1649
  fuelCongr     : Inst E (tele4 (X.fuelTy P F) N N (X.start P F (v 1))) N
                    (ap (v 0) [v 1, v 2, v 3]) (ap (v 0) [v 1, v 2, v 3])                  -- 22. :1651-1658

/-- `unfolds_to_fix` (`native.rs:1671-1690`; all 4 schemas verified term-by-term against `FA/NatFix.lean:274-317`). -/
structure UnfoldSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (F : FuelHeads E) (X : FixHeads E)
    (op g body : Expr ζ 0 0) : Prop where
  funType   : Inst E tele0 (X.funTy P F) g g                                               -- 1. :1674
  unfold    : Inst E tele0 (X.fuelTy P F) (X.opLam P F op) (X.goLam P F g)                 -- 2. :1675-1678
  opLamBeta : Inst E (tele3 N N (X.start P F (v 0))) N
                (ap (X.opLam P F op) [v 0, v 1, v 2]) (ap₂ (w op) (v 0) (v 1))             -- 3. :1679-1686
  step      : Inst E tele0 (X.stepTy P F) (X.stepLam P F g) body                           -- 4. :1687-1689

/-- Step-body contract for `WellFounded.Nat.fix` (`FA/NatFix.lean:358-365`). -/
def BodyEval {ζ : Sigs} {E : Env ζ} (P : Peano E) (F : FuelHeads E) (X : FixHeads E)
    (body : Expr ζ 0 0) (f : Nat → Nat → Nat) : Prop :=
  ∀ a b R,
    (E ⊢₀ R : X.recTy P F (X.pair P (P.lit a) (P.lit b))) →
    (∀ {y hy : Expr ζ 0 0} {a' b' : Nat}, a' < a →
      (E ⊢₀ y ≡ X.pair P (P.lit a') (P.lit b') : X.sig P) →
      (E ⊢₀ hy : F.ltApp P (X.mu P y) (X.mu P (X.pair P (P.lit a) (P.lit b)))) →
      E ⊢₀ ap R [y, hy] ≡ P.lit (f a' b') : P.nat) →
    E ⊢₀ ap body [P.lit a, P.lit b, R] ≡ P.lit (f a b) : P.nat
```

**Named lemmas of §4.3** (exact translation of `FA/NatFix.lean:373–522`, *read*):

1. **`fix_cdite_reduce`** (`FixSch P Bl L F X → Reduces P L p d val → E ⊢₀ p : prop → E ⊢₀ x : P.nat → E ⊢₀ y : P.nat → E ⊢₀ L.cditeNat P p d x y ≡ (if val then x else y) : P.nat`):
   - *Proof.* `FixSch.constLamType` at `(p, x)` and `(FixSch.notType p, y)` type the two constant branches. `Reduces` returns `⟨w, hw, c₁⟩`; `FixSch.constBeta` at `(if val then p else L.not p, if val then x else y, w)` gives `c₂ : .app (konst …) w ≡ if val then x else y`; `c₁.trans c₂`. ∎
2. **`fix_ifTrue_eval`** (`FixSch P Bl L F X → (∀ u v, Reduces P L (X.eqApp Bl.bool (Bl.lit u) (Bl.lit v)) (ap₂ X.decEqBool (Bl.lit u) (Bl.lit v)) (u == v)) → E ⊢₀ t ≡ Bl.lit val : Bl.bool → E ⊢₀ x ≡ P.lit m : P.nat → E ⊢₀ y ≡ P.lit n : P.nat → E ⊢₀ X.ifTrue P Bl L t x y ≡ P.lit (if val then m else n) : P.nat`):
   - *Proof.* `htrue := FixSch.trueType`. `hp := FixSch.eqBoolType` at `(ht, htrue)`, `hd := FixSch.decEqBoolType` at `(ht, htrue)`. `c₁ := FixSch.cditeCongr` at `(hp, hd, Defeq.left hx, Defeq.left hy)` replaces `t` with `Bl.lit val`. `c₂ := fix_cdite_reduce` with `hdb val true`, `Defeq.left hp.symm`, `Defeq.left hx`, `Defeq.left hy`. Case split on `val` and chain with `hx` or `hy`. ∎
3. **`fix_go_succ`** (`FixSch P Bl L F X → E ⊢₀ G : X.funTy P F → E ⊢₀ s : X.sig P → ∀ k {q}, E ⊢₀ q : F.ltApp P (X.mu P s) (P.lit (k + 1)) → ∃ R, (E ⊢₀ R : X.recTy P F s) ∧ (E ⊢₀ X.fixGo P G (P.lit (k + 1)) s q ≡ ap G [s, R] : P.nat) ∧ ∀ {y₁ y₂ r}, E ⊢₀ y₁ ≡ y₂ : X.sig P → E ⊢₀ r : F.ltApp P (X.mu P y₁) (X.mu P s) → ∃ q', (E ⊢₀ q' : F.ltApp P (X.mu P y₂) (P.lit k)) ∧ (E ⊢₀ ap R [y₁, r] ≡ X.fixGo P G (P.lit k) y₂ q' : P.nat)`):
   - *Proof.* Since `P.lit (k + 1) = S (P.lit k)` syntactically, `c₁ := FixSch.goStep` at `(G, P.lit k, s, q)` and `hr := FixSch.recursionType` at `(G, P.lit k, s, q)` give `R := X.recursion P F G (P.lit k) s q`. For any `y₁ ≡ y₂` and `r`: `hs := FixSch.recProofType` at `(P.lit k, s, q, y₁, r)` types `descent … : μ y₁ < k`; `hlt' := FixSch.ltCongr` at `(hy, P.lit_ty k)` converts its type to `μ y₂ < k`; `c₂ := FixSch.recursionBeta` at `(G, P.lit k, s, q, y₁, r)` and `c₃ := FixSch.goCongr` at `(G, P.lit_ty k, hy, hs)` give `⟨descent …, Defeq.defeqDF hs hlt', c₂.trans c₃⟩`. ∎
4. **`fix_go_eval`** (`FixSch P Bl L F X → E ⊢₀ G : X.funTy P F → E ⊢₀ X.stepLam P F G ≡ body : X.stepTy P F → BodyEval P F X body f → ∀ k a b q, a < k → E ⊢₀ q : F.ltApp P (X.mu P (X.pair P (P.lit a) (P.lit b))) (P.lit k) → E ⊢₀ X.fixGo P G (P.lit k) (X.pair P (P.lit a) (P.lit b)) q ≡ P.lit (f a b) : P.nat`):
   - *Proof.* Induction on `k` generalizing `a, b, q`:
     - `k = 0`: impossible (`a < 0`).
     - `k + 1`: `hp := FixSch.pairCongr` at `(P.lit a, P.lit b)`; `⟨R, hr, c₁, hrec⟩ := fix_go_succ hG hp k hq`. `c₂ := FixSch.stepBeta` at `(G, P.lit a, P.lit b, R)`; `c₃ := FixSch.stepCongr` at `(hstep, P.lit a, P.lit b, R)`. Apply `hbody a b R hr` with recursive callback `fun ha' hy hr => let ⟨s, hs, c⟩ := hrec hy hr; c.trans (ih a' b' s (by omega) hs)`. Return `c₁.trans (c₂.symm.trans (c₃.trans c₄))`. ∎
5. **`fix_eager_lit`** (`FixSch P Bl L F X → DecEqBool → BoolEq P Bl X.beq (· == ·) → ∀ k, E ⊢₀ X.eagerApp (P.lit k) ≡ P.lit k : P.nat`):
   - *Proof.* `hβ := hbeq k k` (since `(k == k) = true`), `c := FixSch.eagerUnfold` at `P.lit k`, `c.trans (fix_ifTrue_eval hβ (P.lit_ty k) (P.lit_ty k))`. ∎
6. **`fix_eval`** (`FuelSch P F → FixSch P Bl L F X → DecEqBool → BoolEq P Bl X.beq (· == ·) → UnfoldSch P F X op G body → BodyEval P F X body f → NatEq P op f`):
   - *Proof.* Given `a, b`:
     1. `hg := UnfoldSch.funType`; `hs := fix_eager_lit (a + 1)` (`: eager (S (P.lit a)) ≡ P.lit (a + 1)` syntactically).
     2. `hπ₀ := FuelSch.ltSuccSelfType` at `P.lit a` (`: S (P.lit a) ≤ S (P.lit a)`).
     3. `hlt₁ := FuelSch.ltCongr` at `(P.lit_ty a, hs.symm)`; `hπ := Defeq.defeqDF hπ₀ hlt₁ : X.start P F (P.lit a)`.
     4. `hp := FixSch.pairCongr` at `(P.lit a, P.lit b)`.
     5. `c₁ := UnfoldSch.opLamBeta` at `(P.lit a, P.lit b, hπ)` (`: opLam op a b π ≡ op a b`).
     6. `c₂ := FixSch.fuelCongr` at `(UnfoldSch.unfold, P.lit a, P.lit b, hπ)` (`: opLam op a b π ≡ goLam G a b π`).
     7. `c₃ := FixSch.goLamBeta` at `(hg, P.lit a, P.lit b, hπ)` (`: goLam G a b π ≡ fixGo G (eager (S a)) ⟨a, b⟩ π`).
     8. `hm := FixSch.ltMeasure` at `(P.lit a, P.lit b, Defeq.left hs)`; `hπ' := Defeq.defeqDF hπ hm.symm`.
     9. `c₄ := FixSch.goCongr` at `(hg, hs, hp, hπ')` (`: fixGo G (eager (S a)) ⟨a, b⟩ π ≡ fixGo G (P.lit (a + 1)) ⟨a, b⟩ π`).
     10. `hlt₂ := FixSch.ltCongr` at `(hp, hs)`.
     11. `c₅ := fix_go_eval hg UnfoldSch.step hbody (a + 1) a b _ (Nat.lt_succ_self a) (Defeq.defeqDF hπ' hlt₂)`.
     12. Return `c₁.symm.trans (c₂.trans (c₃.trans (c₄.trans c₅)))`. ∎

---

## 5. Per-operation schema structures and evaluation theorems (all 14 ops)

Grouped by `NatBinOp.rank` (0 through 3). Every schema structure matches `native.rs:560–2002` line-for-line (*read*).

### 5.1 Rank 0: `add`, `sub`, `beq`, `ble`

```lean
/-- `native.rs:581-595` (4 schemas). Matches `FA/Add.lean:24-38`. -/
structure AddSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (add : Expr ζ 0 0) : Prop where
  base      : Inst E (tele1 N) N (ap₂ (w add) (v 0) Z) (v 0)                                 -- :583
  step      : Inst E (tele2 N N) N (ap₂ (w add) (v 0) (S (v 1))) (S (ap₂ (w add) (v 0) (v 1))) -- :584-590
  opCongr   : Inst E (tele2 N N) N (ap₂ (w add) (v 0) (v 1)) (ap₂ (w add) (v 0) (v 1))       -- :591
  succCongr : Inst E (tele1 N) N (S (v 0)) (S (v 0))                                         -- :592-594

/-- `native.rs:598-621` (6 schemas). Matches `FA/Pred.lean:32-50` + `FA/Sub.lean:24-40`. -/
structure SubSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (sub pred : Expr ζ 0 0) : Prop where
  predBase  : Inst E tele0 P.nat (.app pred P.zero) P.zero                                   -- :603-604
  predStep  : Inst E (tele1 N) N (.app (w pred) (S (v 0))) (v 0)                             -- :605-608
  predCongr : Inst E (tele1 N) N (.app (w pred) (v 0)) (.app (w pred) (v 0))                 -- :609-611
  base      : Inst E (tele1 N) N (ap₂ (w sub) (v 0) Z) (v 0)                                 -- :612
  step      : Inst E (tele2 N N) N (ap₂ (w sub) (v 0) (S (v 1))) (.app (w pred) (ap₂ (w sub) (v 0) (v 1))) -- :613-619
  opCongr   : Inst E (tele2 N N) N (ap₂ (w sub) (v 0) (v 1)) (ap₂ (w sub) (v 0) (v 1))       -- :620

/-- `native.rs:671-689` (5 schemas). Matches `FA/Beq.lean:24-49`. -/
structure BeqSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (beq : Expr ζ 0 0) : Prop where
  zeroZero : Inst E tele0 Bl.bool (ap₂ beq P.zero P.zero) Bl.tt                              -- :677-678
  zeroSucc : Inst E (tele1 N) B (ap₂ (w beq) Z (S (v 0))) (BL false)                         -- :679-682
  succZero : Inst E (tele1 N) B (ap₂ (w beq) (S (v 0)) Z) (BL false)                         -- :683-686
  succSucc : Inst E (tele2 N N) B (ap₂ (w beq) (S (v 0)) (S (v 1))) (ap₂ (w beq) (v 0) (v 1)) -- :687
  opCongr  : Inst E (tele2 N N) B (ap₂ (w beq) (v 0) (v 1)) (ap₂ (w beq) (v 0) (v 1))        -- :688

/-- `native.rs:692-707` (4 schemas). Matches `FA/Ble.lean:24-43`. -/
structure BleSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (ble : Expr ζ 0 0) : Prop where
  zero     : Inst E (tele1 N) B (ap₂ (w ble) Z (v 0)) (BL true)                              -- :698-700
  succZero : Inst E (tele1 N) B (ap₂ (w ble) (S (v 0)) Z) (BL false)                         -- :701-704
  succSucc : Inst E (tele2 N N) B (ap₂ (w ble) (S (v 0)) (S (v 1))) (ap₂ (w ble) (v 0) (v 1)) -- :705
  opCongr  : Inst E (tele2 N N) B (ap₂ (w ble) (v 0) (v 1)) (ap₂ (w ble) (v 0) (v 1))        -- :706
```

**Named lemmas of §5.1:**
1. **`add_eval`** (`AddSch P add → NatEq P add Nat.add`): Induction on `b`: `b = 0` by `AddSch.base` at `P.lit a`; `b + 1` by `AddSch.step` at `(P.lit a, P.lit b)` chained with `AddSch.succCongr` at `ih` (since `P.lit (a + (b + 1)) = .app P.succ (P.lit (a + b))` by `rfl`). ∎
2. **`pred_eval`** (`SubSch P sub pred → E ⊢₀ x ≡ P.lit a : P.nat → E ⊢₀ .app pred x ≡ P.lit (Nat.pred a) : P.nat`): Case split on `a`: `a = 0` by `SubSch.predCongr` at `hx` + `SubSch.predBase`; `a + 1` by `SubSch.predCongr` at `hx` + `SubSch.predStep` at `P.lit a`. ∎
3. **`sub_eval`** (`SubSch P sub pred → NatEq P sub Nat.sub`): Induction on `b`: `b = 0` by `SubSch.base`; `b + 1` by `SubSch.step` at `(P.lit a, P.lit b)` + `pred_eval ih`. ∎
4. **`beq_eval`** (`BeqSch P Bl beq → BoolEq P Bl beq (· == ·)`): Induction on `a` generalizing `b`, case splitting `b`: `(0,0)` by `BeqSch.zeroZero`; `(0, b+1)` by `BeqSch.zeroSucc`; `(a+1, 0)` by `BeqSch.succZero`; `(a+1, b+1)` by `BeqSch.succSucc` + `ih b` (using `Nat.succ_beq_succ` / `rfl`). ∎
5. **`ble_eval`** (`BleSch P Bl ble → BoolEq P Bl ble (fun a b => decide (a ≤ b))`): Induction on `a` generalizing `b`: `a = 0` by `BleSch.zero` (since `decide (0 ≤ b) = true`); `(a+1, 0)` by `BleSch.succZero` (since `decide (a + 1 ≤ 0) = false`); `(a+1, b+1)` by `BleSch.succSucc` + `ih b` (since `decide (a + 1 ≤ b + 1) = decide (a ≤ b)`). ∎

### 5.2 Rank 1: `mul`, `div`, `mod`

```lean
/-- `native.rs:625-637` (4 schemas). `unit = 0` for `Mul` over `Add`, `unit = 1` for `Pow` over `Mul`. -/
structure PowerSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (op stepOp : Expr ζ 0 0) (unit : Nat) : Prop where
  base      : Inst E (tele1 N) N (ap₂ (w op) (v 0) Z) (L unit)                               -- :627
  step      : Inst E (tele2 N N) N (ap₂ (w op) (v 0) (S (v 1)))
                (ap₂ (w stepOp) (ap₂ (w op) (v 0) (v 1)) (v 0))                              -- :628-634
  opCongr   : Inst E (tele2 N N) N (ap₂ (w op) (v 0) (v 1)) (ap₂ (w op) (v 0) (v 1))         -- :635
  stepCongr : Inst E (tele2 N N) N (ap₂ (w stepOp) (v 0) (v 1)) (ap₂ (w stepOp) (v 0) (v 1)) -- :636

namespace ModHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E) (F : FuelHeads E)
  (core : Expr ζ 0 0) {n : Nat}

def modFits (x y : Expr ζ 0 n) : Expr ζ 0 n := konst (F.leApp y x) (ap₂ (w core) x y)        -- :1175
def modShort (x y : Expr ζ 0 n) : Expr ζ 0 n := konst (L.not (F.leApp y x)) x                -- :1181
def modBranch (x y : Expr ζ 0 n) : Expr ζ 0 n :=
  L.diteNat P (F.leApp y x) (ap₂ (w F.decLe) y x) (modFits F core x y) (modShort L F x y)    -- :1187

end ModHeads

/-- `native.rs:1196-1265` (8 schemas). Matches `FA/Mod.lean:78-122`. -/
structure ModSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E) (F : FuelHeads E)
    (mod core : Expr ζ 0 0) : Prop where
  modCongr    : Inst E (tele2 N N) N (ap₂ (w mod) (v 0) (v 1)) (ap₂ (w mod) (v 0) (v 1))     -- :1263
  zeroUnfold  : Inst E (tele1 N) N (ap₂ (w mod) Z (v 0)) Z                                   -- :1199-1202
  succUnfold  : Inst E (tele2 N N) N (ap₂ (w mod) (S (v 0)) (v 1))
                  (ModHeads.modBranch P L F core (S (v 0)) (v 1))                            -- :1204-1209
  diteCongr   : Inst E (tele2 N N) N
                  (ModHeads.modBranch P L F core (v 0) (v 1))
                  (ModHeads.modBranch P L F core (v 0) (v 1))                                -- :1211-1214
  onTrueType  : Inst E (tele2 N N) (arrow (F.leApp (v 1) (v 0)) N)
                  (ModHeads.modFits F core (v 0) (v 1)) (ModHeads.modFits F core (v 0) (v 1)) -- :1222-1227
  onFalseType : Inst E (tele2 N N) (arrow (L.not (F.leApp (v 1) (v 0))) N)
                  (ModHeads.modShort L F (v 0) (v 1)) (ModHeads.modShort L F (v 0) (v 1))    -- :1228-1234
  onTrueBeta  : Inst E (tele3 N N (F.leApp (v 1) (v 0))) N
                  (.app (ModHeads.modFits F core (v 0) (v 1)) (v 2)) (ap₂ (w core) (v 0) (v 1)) -- :1237-1243
  onFalseBeta : Inst E (tele3 N N (L.not (F.leApp (v 1) (v 0)))) N
                  (.app (ModHeads.modShort L F (v 0) (v 1)) (v 2)) (v 0)                    -- :1244-1251
```

**Named lemmas of §5.2:**
1. **`power_eval`** (generic helper for both `mul` and `pow`: `PowerSch P op stepOp unit → NatEq P stepOp g → (∀ a, f a 0 = unit) → (∀ a b, f a (b + 1) = g (f a b) a) → NatEq P op f`): Induction on `b`: `b = 0` by `PowerSch.base`; `b + 1` by `PowerSch.step` at `(P.lit a, P.lit b)` + `PowerSch.stepCongr` at `(ih, P.lit_ty a)` + `hStep (f a b) a`. ∎
2. **`mul_eval`** (`PowerSch P mul add 0 → NatEq P add Nat.add → NatEq P mul Nat.mul`): `power_eval` with `Nat.mul_zero` and `Nat.mul_succ`. ∎
3. **`div_computes`** (`RecComputes P ⟨go, div, true⟩ Nat.div`): `step` by `Nat.div_eq_sub_div hb hba` (and `rfl` on `P.lit (_ + 1) = .app P.succ (P.lit _)`); `base` by `Nat.div_eq_zero_iff.mpr h` (and `rfl` on `P.lit 0 = P.zero`). ∎
4. **`div_eval`** (`FuelSch P F → DiteSch P Bl L → DecSch P L F.leApp F.decLe ble → RecSch P L F ⟨go, div, true⟩ → NatEq P F.sub Nat.sub → BoolEq P Bl ble (fun a b => decide (a ≤ b)) → NatEq P div Nat.div`): `fuel_entry_eval` (§4.2) with `decLe_reduces` (§4.1) and `div_computes`. ∎
5. **`mod_computes`** (`RecComputes P ⟨go, core, false⟩ Nat.mod`): `step` by `Nat.mod_eq_sub_mod hba` + `P.lit_ty`; `base` by `Nat.mod_zero` (if `b = 0`) or `Nat.mod_eq_of_lt` (if `a < b`) + `P.lit_ty`. ∎
6. **`modCore_eval`** (same fuel hypotheses with `division := false` → `NatEq P core Nat.mod`): `fuel_entry_eval` with `decLe_reduces` and `mod_computes`. ∎
7. **`mod_eval`** (same fuel hypotheses + `ModSch P L F mod core` → `NatEq P mod Nat.mod`): Case split on `a`:
   - `a = 0`: `ModSch.zeroUnfold` at `P.lit b` (since `0 % b = 0`, `Nat.zero_mod`).
   - `a + 1`: `ModSch.succUnfold` at `(P.lit a, P.lit b)` gives `mod (S a) b ≡ modBranch (S a) b`; since `P.lit (a + 1) = S (P.lit a)` syntactically, `ModSch.onTrueType`, `ModSch.onFalseType`, and `decLe_reduces b (a + 1)` give `⟨p, hp, c₂⟩`. If `b ≤ a + 1`: `ModSch.onTrueBeta` + `modCore_eval (a + 1) b`. If `¬(b ≤ a + 1)`: `ModSch.onFalseBeta` + `Nat.mod_eq_of_lt (Nat.lt_of_not_le _)`. ∎

### 5.3 Rank 2: `pow`, `shiftLeft`, `shiftRight`, `gcd`

```lean
/-- `native.rs:640-652` (3 schemas). Matches `FA/ShiftLeft.lean:24-39`. -/
structure ShlSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (shl mul : Expr ζ 0 0) : Prop where
  base    : Inst E (tele1 N) N (ap₂ (w shl) (v 0) Z) (v 0)                                   -- :642
  step    : Inst E (tele2 N N) N (ap₂ (w shl) (v 0) (S (v 1)))
              (ap₂ (w shl) (ap₂ (w mul) (L 2) (v 0)) (v 1))                                  -- :643-650
  opCongr : Inst E (tele2 N N) N (ap₂ (w shl) (v 0) (v 1)) (ap₂ (w shl) (v 0) (v 1))         -- :651

/-- `native.rs:655-668` (4 schemas). Matches `FA/ShiftRight.lean:24-40`. -/
structure ShrSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (shr div : Expr ζ 0 0) : Prop where
  base     : Inst E (tele1 N) N (ap₂ (w shr) (v 0) Z) (v 0)                                  -- :657
  step     : Inst E (tele2 N N) N (ap₂ (w shr) (v 0) (S (v 1)))
               (ap₂ (w div) (ap₂ (w shr) (v 0) (v 1)) (L 2))                                 -- :658-665
  opCongr  : Inst E (tele2 N N) N (ap₂ (w shr) (v 0) (v 1)) (ap₂ (w shr) (v 0) (v 1))        -- :666
  divCongr : Inst E (tele2 N N) N (ap₂ (w div) (v 0) (v 1)) (ap₂ (w div) (v 0) (v 1))        -- :667

namespace EuclidHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E) (F : FuelHeads E)
  (X : FixHeads E) (mod prf : Expr ζ 0 0) {n : Nat}

def call (m k r h : Expr ζ 0 n) : Expr ζ 0 n :=
  ap r [X.pair P (ap₂ (w mod) k m) m, ap (w prf) [m, k, h]]                                   -- :1726
def onFalse (m k r : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (L.not (X.eqNat P m (L 0))) (call P X mod prf m.wk k.wk r.wk (.var (Fin.last n)))     -- :1734
def body (m k r : Expr ζ 0 n) : Expr ζ 0 n :=
  L.diteNat P (X.eqNat P m (L 0)) (ap₂ (w X.decEqNat) m (L 0))
    (konst (X.eqNat P m (L 0)) k) (onFalse P L X mod prf m k r)                              -- :1743
def lam : Expr ζ 0 n :=
  .lam N (.lam N (.lam (X.recTy P F (X.pair P (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1)))))
    (body P L X mod prf (.var (Fin.last n).castSucc.castSucc) (.var (Fin.last (n + 1)).castSucc)
      (.var (Fin.last (n + 2))))))                                                           -- :1751

end EuclidHeads

/-- `euclid_schemas` (`native.rs:1758-1800`; all 4 schemas verified term-by-term against `FA/Gcd.lean:83-109`). -/
structure EuclidSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (L : LogicHeads E) (F : FuelHeads E)
    (X : FixHeads E) (mod prf : Expr ζ 0 0) : Prop where
  bodyBeta     : Inst E (X.stepCtx P F) N
                   (ap (EuclidHeads.lam P L F X mod prf) [v 0, v 1, v 2])
                   (EuclidHeads.body P L X mod prf (v 0) (v 1) (v 2))                        -- 1. :1763-1767
  onFalseType  : Inst E (X.stepCtx P F) (arrow (L.not (X.eqNat P (v 0) (L 0))) N)
                   (EuclidHeads.onFalse P L X mod prf (v 0) (v 1) (v 2))
                   (EuclidHeads.onFalse P L X mod prf (v 0) (v 1) (v 2))                     -- 2. :1769-1774
  onFalseBeta  : Inst E ((X.stepCtx P F).snoc (L.not (X.eqNat P (v 0) (L 0)))) N
                   (.app (EuclidHeads.onFalse P L X mod prf (v 0) (v 1) (v 2)) (v 3))
                   (EuclidHeads.call P X mod prf (v 0) (v 1) (v 2) (v 3))                    -- 3. :1776-1783
  recLemmaType : Inst E (tele3 N N (L.not (X.eqNat P (v 0) (L 0))))
                   (F.ltApp P (X.mu P (X.pair P (ap₂ (w mod) (v 1) (v 0)) (v 0)))
                     (X.mu P (X.pair P (v 0) (v 1))))
                   (ap (w prf) [v 0, v 1, v 2]) (ap (w prf) [v 0, v 1, v 2])                 -- 4. :1785-1798
```

**Named lemmas of §5.3:**
1. **`pow_eval`** (`PowerSch P pow mul 1 → NatEq P mul Nat.mul → NatEq P pow Nat.pow`): `power_eval` with `Nat.pow_zero` and `Nat.pow_succ`. ∎
2. **`shl_eval`** (`ShlSch P shl mul → NatEq P mul Nat.mul → NatEq P shl Nat.shiftLeft`): Induction on `b` **generalizing `a`** (matching `FA/ShiftLeft.lean:51–66`):
   - `b = 0`: `ShlSch.base` at `P.lit a` (since `Nat.shiftLeft a 0 = a`).
   - `b + 1`: `ShlSch.step` at `(P.lit a, P.lit b)` gives `shl a (S b) ≡ shl (mul 2 a) b`; `ShlSch.opCongr` at `(hmul 2 a, P.lit_ty b)` gives `shl (mul 2 a) b ≡ shl (P.lit (2 * a)) b`; chain with `ih (2 * a)` (since `Nat.shiftLeft a (b + 1) = Nat.shiftLeft (2 * a) b` by `rfl`). ∎
3. **`shr_eval`** (`ShrSch P shr div → NatEq P div Nat.div → NatEq P shr Nat.shiftRight`): Induction on `b`: `b = 0` by `ShrSch.base`; `b + 1` by `ShrSch.step` + `ShrSch.divCongr` at `(ih, P.lit_ty 2)` + `hdiv (a >>> b) 2` (since `Nat.shiftRight a (b + 1) = (Nat.shiftRight a b) / 2` by `rfl`). ∎
4. **`euclid_body_eval`** (`FixSch P Bl L F X → EuclidSch P L F X mod prf → (∀ a b, Reduces P L (X.eqNat P (P.lit a) (P.lit b)) (ap₂ X.decEqNat (P.lit a) (P.lit b)) (a == b)) → NatEq P mod Nat.mod → BodyEval P F X (EuclidHeads.lam P L F X mod prf) Nat.gcd`):
   - *Proof* (matching `FA/Gcd.lean:136–164`): Given `a, b, R, hr, hrec`:
     - `c₁ := EuclidSch.bodyBeta` at `(P.lit a, P.lit b, R)`; `heq := FixSch.eqNatType` at `(P.lit a, P.lit 0)`; `ht := FixSch.constLamType` at `(heq, P.lit_ty b)`; `he := EuclidSch.onFalseType` at `(P.lit a, P.lit b, R)`.
     - `⟨p, hp, c₂⟩ := hDecEq a 0 ht he`.
     - Case `a = 0`: `c₃ := FixSch.constBeta` at `(heq, P.lit_ty b, hp)`; `Nat.gcd_zero_left b : Nat.gcd 0 b = b`; `c₁.trans (c₂.trans c₃)`.
     - Case `ha₀ : a ≠ 0`: `c₃ := EuclidSch.onFalseBeta` at `(P.lit a, P.lit b, R, hp)`; `hy := FixSch.pairCongr` at `(hmod b a, P.lit_ty a)`; `hq := EuclidSch.recLemmaType` at `(P.lit a, P.lit b, hp)`; `c₄ := hrec (Nat.mod_lt b (Nat.pos_of_ne_zero ha₀)) hy hq`; rewrite `Nat.gcd_rec a b`; `c₁.trans (c₂.trans (c₃.trans c₄))`. ∎
5. **`gcd_eval`** (`FuelSch P F → FixSch P Bl L F X → DecSch P L (X.eqNat P) X.decEqNat X.beq → DiteSch P Bl L → DecBoolSch Bl L X.eq X.decEqBool → UnfoldSch P F X gcd G (EuclidHeads.lam P L F X mod prf) → EuclidSch P L F X mod prf → NatEq P mod Nat.mod → BoolEq P Bl X.beq (· == ·) → NatEq P gcd Nat.gcd`):
   - *Proof.* `fix_eval` (§4.3) with `decEqBool_reduces`, `decEqNat_reduces`, and `euclid_body_eval`. ∎

### 5.4 Rank 3: `land`, `lor`, `xor`

Every one of the 13 schemas of `BitsSch` was verified term-by-term against `native.rs:1813–2001`, `FA/Bitwise.lean:105–213`, and `FA/Decide/Structure.lean:337–342` (*read*).

```lean
/-- Five extra closed heads of `Nat.bitwise` (`native.rs:408-417, 1983-1992`). -/
structure BitsHeads {ζ : Sigs} (E : Env ζ) where
  mod    : Expr ζ 0 0  -- `Nat.mod`
  div    : Expr ζ 0 0  -- `Nat.div`
  add    : Expr ζ 0 0  -- `Nat.add`
  decide : Expr ζ 0 0  -- `Decidable.decide`
  proof  : Expr ζ 0 0  -- `Nat.bitwise._unary._proof_1` (takes `[n, m, h]`, differs from `FA/Bitwise.lean:116`)

namespace BitsHeads
variable {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (L : LogicHeads E)
  (F : FuelHeads E) (X : FixHeads E) (Bh : BitsHeads E) {n : Nat}

def boolArrow2 : Expr ζ 0 n := arrow B (arrow B B)                                          -- :1882
def odd (e : Expr ζ 0 n) : Expr ζ 0 n :=
  let em := ap₂ (w Bh.mod) e (L 2)
  ap₂ (w Bh.decide) (X.eqNat P em (L 1)) (ap₂ (w X.decEqNat) em (L 1))                      -- :1814
def step (g x y r h : Expr ζ 0 n) : Expr ζ 0 n :=
  let call := ap r [X.pair P (ap₂ (w Bh.div) x (L 2)) (ap₂ (w Bh.div) y (L 2)),
                    ap (w Bh.proof) [x, y, h]]
  let twice := ap₂ (w Bh.add) call call
  X.ifTrue P Bl L (ap g [Bh.odd P X x, Bh.odd P X y]) (ap₂ (w Bh.add) twice (L 1)) twice    -- :1822
def right (g x y r h : Expr ζ 0 n) : Expr ζ 0 n :=
  L.cditeNat P (X.eqNat P y (L 0)) (ap₂ (w X.decEqNat) y (L 0))
    (X.ifTrue P Bl L (ap g [BL true, BL false]) x (L 0))
    (Bh.step P Bl L X g x y r h)                                                            -- :1838
def onFalse (g x y r : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam (L.not (X.eqNat P x (L 0)))
    (Bh.right P Bl L X g.wk x.wk y.wk r.wk (.var (Fin.last n)))                             -- :1849
def body (g x y r : Expr ζ 0 n) : Expr ζ 0 n :=
  L.diteNat P (X.eqNat P x (L 0)) (ap₂ (w X.decEqNat) x (L 0))
    (konst (X.eqNat P x (L 0)) (X.ifTrue P Bl L (ap g [BL false, BL true]) y (L 0)))
    (Bh.onFalse P Bl L X g x y r)                                                           -- :1858
def lam (g : Expr ζ 0 n) : Expr ζ 0 n :=
  .lam N (.lam N (.lam (X.recTy P F (X.pair P (.var (Fin.last n).castSucc) (.var (Fin.last (n + 1)))))
    (Bh.body P Bl L X g.wk.wk.wk (.var (Fin.last n).castSucc.castSucc)
      (.var (Fin.last (n + 1)).castSucc) (.var (Fin.last (n + 2))))))                       -- :1869

/-- Context `(g : Bool → Bool → Bool) (n m : Nat) (R : recTy ⟨n, m⟩)` (`:1875-1880`). -/
abbrev bitsCtx : Ctx ζ 0 0 4 :=
  tele4 (BitsHeads.boolArrow2 Bl) N N (X.recTy P F (X.pair P (v 1) (v 2)))

end BitsHeads

/-- `bits_schemas` + `bits_function_schemas` (`native.rs:1890-1975`; all 13 schemas verified term-by-term). -/
structure BitsSch {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Bools E) (L : LogicHeads E)
    (F : FuelHeads E) (X : FixHeads E) (Bh : BitsHeads E)
    (fn : Expr ζ 0 0) (tbl : Bool → Bool → Bool) : Prop where
  -- `bits_schemas` (`:1890-1933`, 4 schemas)
  bodyBeta     : Inst E (BitsHeads.bitsCtx P Bl F X) N
                   (ap (Bh.lam P Bl L F X (v 0)) [v 1, v 2, v 3])
                   (Bh.body P Bl L X (v 0) (v 1) (v 2) (v 3))                               -- 1. :1895-1899
  onFalseType  : Inst E (BitsHeads.bitsCtx P Bl F X) (arrow (L.not (X.eqNat P (v 1) (L 0))) N)
                   (Bh.onFalse P Bl L X (v 0) (v 1) (v 2) (v 3))
                   (Bh.onFalse P Bl L X (v 0) (v 1) (v 2) (v 3))                            -- 2. :1901-1906
  onFalseBeta  : Inst E ((BitsHeads.bitsCtx P Bl F X).snoc (L.not (X.eqNat P (v 1) (L 0)))) N
                   (.app (Bh.onFalse P Bl L X (v 0) (v 1) (v 2) (v 3)) (v 4))
                   (Bh.right P Bl L X (v 0) (v 1) (v 2) (v 3) (v 4))                        -- 3. :1908-1915
  recLemmaType : Inst E (tele3 N N (L.not (X.eqNat P (v 0) (L 0))))
                   (F.ltApp P
                     (X.mu P (X.pair P (ap₂ (w Bh.div) (v 0) (L 2)) (ap₂ (w Bh.div) (v 1) (L 2))))
                     (X.mu P (X.pair P (v 0) (v 1))))
                   (ap (w Bh.proof) [v 0, v 1, v 2]) (ap (w Bh.proof) [v 0, v 1, v 2])      -- 4. :1917-1931
  -- `bits_function_schemas` (`:1936-1975`, 9 schemas = 5 + 4 truth-table equations)
  fApp         : Inst E (tele3 (BitsHeads.boolArrow2 Bl) B B) B
                   (ap (v 0) [v 1, v 2]) (ap (v 0) [v 1, v 2])                              -- 5. :1943-1947
  decideCongr  : Inst E (tele2 N N) B
                   (ap₂ (w Bh.decide) (X.eqNat P (v 0) (v 1)) (ap₂ (w X.decEqNat) (v 0) (v 1)))
                   (ap₂ (w Bh.decide) (X.eqNat P (v 0) (v 1)) (ap₂ (w X.decEqNat) (v 0) (v 1))) -- 6. :1949-1954
  decideUnfold : Inst E (tele2 N N) B
                   (ap₂ (w Bh.decide) (X.eqNat P (v 0) (v 1)) (ap₂ (w X.decEqNat) (v 0) (v 1)))
                   (ap₂ (w X.beq) (v 0) (v 1))                                              -- 7. :1956-1962
  addCongr     : Inst E (tele2 N N) N (ap₂ (w Bh.add) (v 0) (v 1)) (ap₂ (w Bh.add) (v 0) (v 1)) -- 8. :1963
  fType        : Inst E tele0 (BitsHeads.boolArrow2 Bl) fn fn                               -- 9. :1965
  fEval        : ∀ u v : Bool,
                   Inst E tele0 Bl.bool (ap fn [Bl.lit u, Bl.lit v]) (Bl.lit (tbl u v))     -- 10-13. :1966-1973
```

**Named lemmas of §5.4** (exact translation of `FA/Decide/Structure.lean:353–362` and `FA/Bitwise.lean:255–392`, *read*):

1. **`bits_decide_eq_nat`** (`BitsSch … → BoolEq P Bl X.beq (· == ·) → ∀ a c, E ⊢₀ ap₂ Bh.decide (X.eqNat P (P.lit a) (P.lit c)) (ap₂ X.decEqNat (P.lit a) (P.lit c)) ≡ Bl.lit (a == c) : Bl.bool`):
   - *Proof.* `BitsSch.decideUnfold` at `(P.lit a, P.lit c)` trans `hbeq a c`. ∎
2. **`bits_decide_odd_eval`** (`BitsSch … → BoolEq P Bl X.beq (· == ·) → NatEq P Bh.mod Nat.mod → ∀ a, E ⊢₀ Bh.odd P X (P.lit a) ≡ Bl.lit (a % 2 == 1) : Bl.bool`):
   - *Proof.* `BitsSch.decideCongr` at `(hmod a 2, P.lit_ty 1)` trans `bits_decide_eq_nat (a % 2) 1`. ∎
3. **`bits_add_eval`** (`BitsSch … → NatEq P Bh.add Nat.add → E ⊢₀ x ≡ P.lit m : P.nat → E ⊢₀ y ≡ P.lit n : P.nat → E ⊢₀ ap₂ Bh.add x y ≡ P.lit (m + n) : P.nat`):
   - *Proof.* `BitsSch.addCongr` at `(hx, hy)` trans `hadd m n`. ∎
4. **`bits_body_eval`** (`FixSch … → BitsSch … fn tbl → DecEqNat → DecEqBool → BoolEq P Bl X.beq (· == ·) → NatEq P Bh.mod Nat.mod → NatEq P Bh.div Nat.div → NatEq P Bh.add Nat.add → BodyEval P F X (Bh.lam P Bl L F X fn) (Nat.bitwise tbl)`):
   - *Proof* (matching `FA/Bitwise.lean:270–348`): Given `a, b, R, hr, hrec`:
     1. `hf := BitsSch.fType`; `hfl u v := BitsSch.fEval u v`.
     2. `c₁ := BitsSch.bodyBeta` at `(hf, P.lit a, P.lit b, R)`. By `bitsLam_subst` (§3.1), `(Bh.lam (v 0)).subst [fn, …] = Bh.lam fn`, so `c₁ : ap (Bh.lam fn) [P.lit a, P.lit b, R] ≡ Bh.body fn (P.lit a) (P.lit b) R`.
     3. `heq := FixSch.eqNatType` at `(P.lit a, P.lit 0)`; `hx := fix_ifTrue_eval (hfl false true) (P.lit_ty b) (P.lit_ty 0)`; `ht := FixSch.constLamType` at `(heq, Defeq.left hx)`; `he := BitsSch.onFalseType` at `(hf, P.lit a, P.lit b, R)`.
     4. `⟨p, hp, c₂⟩ := hDecEq a 0 ht he`.
     5. Case `a = 0`: `c₃ := FixSch.constBeta` at `(heq, Defeq.left hx, hp)`; `Nat.bitwise tbl 0 b = if tbl false true then b else 0` (`Nat.bitwise.eq_def`); `c₁.trans (c₂.trans (c₃.trans hx))`.
     6. Case `ha₀ : a ≠ 0`:
        - `c₃ := BitsSch.onFalseBeta` at `(hf, P.lit a, P.lit b, R, hp)`.
        - `hy := FixSch.pairCongr` at `(hdiv a 2, hdiv b 2)`; `hq := BitsSch.recLemmaType` at `(P.lit a, P.lit b, hp)`.
        - `hcall := hrec (Nat.div_lt_self (Nat.pos_of_ne_zero ha₀) (by decide)) hy hq`.
        - `hdbl := bits_add_eval hcall hcall`; `hdbl₁ := bits_add_eval hdbl (P.lit_ty 1)`.
        - `hbits := BitsSch.fApp` at `(hf, bits_decide_odd_eval a, bits_decide_odd_eval b)`.
        - `hl := fix_ifTrue_eval (hbits.trans (hfl _ _)) hdbl₁ hdbl`; `hy₀ := fix_ifTrue_eval (hfl true false) (P.lit_ty a) (P.lit_ty 0)`.
        - `heq' := FixSch.eqNatType` at `(P.lit b, P.lit 0)`; `c₄ := fix_cdite_reduce (hDecEq b 0) heq' (Defeq.left hy₀) (Defeq.left hl)`.
        - Subcase `b = 0`: `Nat.bitwise tbl a 0 = if tbl true false then a else 0` (`Nat.bitwise.eq_def`); `c₁.trans (c₂.trans (c₃.trans (c₄.trans hy₀)))`.
        - Subcase `b ≠ 0`: `Nat.bitwise tbl a b = if tbl (a % 2 == 1) (b % 2 == 1) then r + r + 1 else r + r` (`Nat.bitwise.eq_def`); `c₁.trans (c₂.trans (c₃.trans (c₄.trans hl)))`. ∎
5. **`bitwise_eval`** (combining `fix_eval`, `decEqBool_reduces`, `decEqNat_reduces`, and `bits_body_eval` → `NatEq P op (Nat.bitwise tbl)`).
6. **`land_eval`, `lor_eval`, `xor_eval`**: `bitwise_eval` at `tbl = and`, `or`, `bne`, using the Lean 4 definitional identities `Nat.land = Nat.bitwise and`, `Nat.lor = Nat.bitwise or`, `Nat.xor = Nat.bitwise bne` (`rfl`, verified in `FA/Bitwise.lean:375, 383, 391`). ∎

### 5.5 Inductive `Verified` and top-level theorems `verified_eq` / `native_row_sound`

```lean
/-- Schema-verified binary `Nat` operation at arbitrary closed head `h : Expr ζ 0 0`.
Matches `Verifier::op` (`native.rs:560-578`) and `Op::dependencies` (`:117-127`) 1-to-1. -/
inductive Verified {ζ : Sigs} {E : Env ζ} (P : Peano E) (Bl : Option (Bools E)) :
    NatBinOp → Expr ζ 0 0 → Prop
  | add {h} : AddSch P h → Verified P Bl .add h
  | sub {h pred} : SubSch P h pred → Verified P Bl .sub h
  | mul {h add} : Verified P Bl .add add → PowerSch P h add 0 → Verified P Bl .mul h
  | pow {h mul} : Verified P Bl .mul mul → PowerSch P h mul 1 → Verified P Bl .pow h
  | shl {h mul} : Verified P Bl .mul mul → ShlSch P h mul → Verified P Bl .shiftLeft h
  | shr {h div} : Verified P Bl .div div → ShrSch P h div → Verified P Bl .shiftRight h
  | beq {h B} : Bl = some B → BeqSch P B h → Verified P Bl .beq h
  | ble {h B} : Bl = some B → BleSch P B h → Verified P Bl .ble h
  | div {h B L F go ble} :
      Bl = some B → Verified P Bl .sub F.sub → Verified P Bl .ble ble →
      FuelSch P F → DiteSch P B L → DecSch P L F.leApp F.decLe ble →
      RecSch P L F ⟨go, h, true⟩ → Verified P Bl .div h
  | mod {h B L F go core ble} :
      Bl = some B → Verified P Bl .sub F.sub → Verified P Bl .ble ble →
      FuelSch P F → DiteSch P B L → DecSch P L F.leApp F.decLe ble →
      RecSch P L F ⟨go, core, false⟩ → ModSch P L F h core → Verified P Bl .mod h
  | gcd {h B L F X mod prf g} :
      Bl = some B → Verified P Bl .mod mod → Verified P Bl .beq X.beq →
      FuelSch P F → FixSch P B L F X → DecSch P L (X.eqNat P) X.decEqNat X.beq →
      DiteSch P B L → DecBoolSch B L X.eq X.decEqBool →
      UnfoldSch P F X h g (EuclidHeads.lam P L F X mod prf) →
      EuclidSch P L F X mod prf → Verified P Bl .gcd h
  | bits {op h B L F X Bh fn g} :
      op = .land ∨ op = .lor ∨ op = .xor →
      Bl = some B → Verified P Bl .beq X.beq → Verified P Bl .mod Bh.mod →
      Verified P Bl .div Bh.div → Verified P Bl .add Bh.add →
      FuelSch P F → FixSch P B L F X → DecSch P L (X.eqNat P) X.decEqNat X.beq →
      DiteSch P B L → DecBoolSch B L X.eq X.decEqBool →
      UnfoldSch P F X h g (Bh.lam P B L F X fn) →
      BitsSch P B L F X Bh fn op.bitsTable → Verified P Bl op h
```

`VerifiedClosed` is the identical inductive with `ClosedCheck`-valued copies of the 17 `*Sch` structures (`AddSchC`, …, `BitsSchC`, parameterized uniformly over `SchemaPred ζ`); `verified_of_closed (hE : EnvWF E) : VerifiedClosed P Bl op h → Verified P Bl op h` maps every schema field through `inst_of_closed hE` (§2.3) by structural induction on `VerifiedClosed`.

**Theorem `verified_eq`:** `Verified P Bl op h → OpEq P Bl op h`.
*Proof.* Structural induction on `Verified`, dispatching each of the 12 constructors to the corresponding named lemma of §§5.1–5.4 (`add_eval`, `sub_eval`, `mul_eval`, `pow_eval`, `shl_eval`, `shr_eval`, `beq_eval`, `ble_eval`, `div_eval`, `mod_eval`, `gcd_eval`, and `land_eval`/`lor_eval`/`xor_eval` by cases on `op = .land ∨ op = .lor ∨ op = .xor`). Note that `Bl = some B` uniquely extracts `B` from the `Option` in the recursive `OpEq` hypotheses for `.beq` and `.ble`. ∎

**Theorem `native_row_sound`** (§1.3): Compose `verified_of_closed P.wf` with `verified_eq`, then lift `NatEq` / `BoolEq` to arbitrary `(ℓ, n, Γ)` via `opEq_lift_nat` / `opEq_lift_bool` (§2.4). ∎

---

## 6. Complete schema audit table, file layout, and size estimate

### 6.1 Term-by-term inventory of all 17 `*Sch` structures (19 table rows)

Every row below was checked term-by-term against `f7b82d7bdb:kernel/src/native.rs` and `4a07cef17c:Metalean/Checker/Fast/Acceleration/` (*read*).

| # | Family | Schema count | `native.rs` lines (`f7b82d7bdb`) | `FA` counterpart (`4a07cef17c`) | Term-by-term verdict |
| --- | --- | ---: | --- | --- | --- |
| 1 | `AddSch` | 4 | `:581–595` | `Add.lean:24–38` | Exact match (`opCongr` redundant over `Peano`) |
| 2 | `SubSch` | 6 | `:598–621` | `Pred.lean:32–50`, `Sub.lean:24–40` | Exact match (`opCongr` redundant over `Peano`) |
| 3 | `PowerSch` (`Mul`) | 4 | `:564, 625–637` | `Mul.lean:24–38` | Exact match (`opCongr` redundant over `Peano`) |
| 4 | `PowerSch` (`Pow`) | 4 | `:565, 625–637` | `Pow.lean:24–38` | Exact match (`opCongr` redundant over `Peano`) |
| 5 | `ShlSch` | 3 | `:640–652` | `ShiftLeft.lean:24–39` | Exact match (all 3 used) |
| 6 | `ShrSch` | 4 | `:655–668` | `ShiftRight.lean:24–40` | Exact match (`opCongr` redundant over `Peano`) |
| 7 | `BeqSch` | 5 | `:671–689` | `Beq.lean:24–49` | Exact match (`opCongr` redundant over `Peano`) |
| 8 | `BleSch` | 4 | `:692–707` | `Ble.lean:24–43` | Exact match (`opCongr` redundant over `Peano`) |
| 9 | `DiteSch` | 7 | `:766–825` | `Decide/Structure.lean:56–83` | Exact match (all 7 used) |
| 10 | `DecSch` (`≤`) | 3 | `:829–853, 960–964` | `Decide/Structure.lean:137–155` | Exact match (all 3 used) |
| 11 | `DecSch` (`=`) | 3 | `:829–853, 1701` | `Decide/Structure.lean:206–226` | Exact match (all 3 used) |
| 12 | `DecBoolSch` | 14 | `:869–895` | `Decide/Structure.lean:276–301` | Exact match (all 14 used) |
| 13 | `FuelSch` | 3 | `:926–957` | `Fuel.lean:71–89` | Exact match (all 3 used) |
| 14 | `RecSch` | 12 | `:1030–1159` | `Fuel.lean:118–191` | Exact match (all 12 used) |
| 15 | `ModSch` | 8 | `:1196–1265` | `Mod.lean:78–122` | Exact match (`modCongr`, `diteCongr` redundant over `Peano`) |
| 16 | `FixSch` | 22 | `:1470–1660` | `NatFix.lean:189–311` | Exact match modulo black-box `descent` (`eagerCongr` redundant over `Peano`) |
| 17 | `UnfoldSch` | 4 | `:1671–1690` | `NatFix.lean:274–317` | Exact match (all 4 used) |
| 18 | `EuclidSch` | 4 | `:1758–1800` | `Gcd.lean:83–109` | Exact match modulo black-box `prf` (all 4 used) |
| 19 | `BitsSch` | 13 | `:1890–1975` | `Bitwise.lean:159–213`, `Structure.lean:337–342` | Exact match modulo black-box `proof` (all 13 used) |

Total distinct schema definitions across the 19 rows (17 `*Sch` structures, with `PowerSch` instantiated twice and `DecSch` twice): **127** schema instances (counting `DiteSch`/`DecBoolSch`/`FuelSch`/`FixSch` once each). Zero mismatches, zero missing schemas.

### 6.2 Proposed Lean module layout and refined size estimate

Everything in Milestone 1b depends **only** on `Metalean` (zero dependency on Aeneas, `Kernel`, or `Layered/Nbe`), uses only `[propext, Classical.choice, Quot.sound]`, and can be built immediately in parallel with Milestone 1a and Milestone 1c:

| File | Contents | Estimated lines |
| --- | --- | ---: |
| `Native/Basic.lean` | `NatBinOp`, `deps`/`rank`/`natFn`/`boolFn`/`bitsTable`, `numeral`, `Peano`, `Bools`, `NatEq`, `BoolEq`, `OpEq`, `ClosedCheck`, `Inst`, `ReservedNatBool`, builders & `@[simp]` substitution lemmas (§1, §3) | ~250 |
| `Native/ClosedRule.lean` | `pi_wkClosed_apps_congr`, `rule_of_closed`, `inst_of_closed`, `peano_of_typing`, `opEq_lift_nat`/`bool`, `inst0`..`inst6` (§2, §3.2) | ~180 |
| `Native/Decide.lean` | `LogicHeads`, `DiteSch`, `DecSch`, `DecBoolSch`, `Reduces`, `dite_reduces`, `decLe_reduces`, `decEqNat_reduces`, `decEqBool_reduces` (§4.1) | ~200 |
| `Native/PrimRec.lean` | `AddSch`, `SubSch`, `PowerSch`, `ShlSch`, `ShrSch`, `BeqSch`, `BleSch`, and `add_eval`..`ble_eval` (§5.1–§5.3) | ~220 |
| `Native/FuelRec.lean` | `FuelHeads`, `RecHeads`, `FuelSch`, `RecSch`, `RecComputes`, `ModSch`, `fuel_go_eval`, `fuel_entry_eval`, `div_eval`, `mod_eval` (§4.2, §5.2) | ~320 |
| `Native/NatFix.lean` | `FixHeads`, `FixSch`, `UnfoldSch`, `BodyEval`, `fix_cdite_reduce`..`fix_eval` (§4.3) | ~420 |
| `Native/Ops.lean` | `EuclidHeads`, `EuclidSch`, `BitsHeads`, `BitsSch`, `euclid_body_eval`, `gcd_eval`, `bits_body_eval`, `land_eval`/`lor_eval`/`xor_eval`, `Verified`, `VerifiedClosed`, `verified_eq`, `native_row_sound` (§5.3–§5.5, §1.3) | ~400 |
| **Total** | **Complete Milestone 1b** | **~1,800–2,100 lines** |

*(Refines [stateful-layer-plan.md](stateful-layer-plan.md) §4's Milestone 1b estimate: instead of 1,500–2,500 lines using `AccelVerify` + 7 new ops, the uniform schema approach covers all 14 ops cleanly in ~1,800–2,100 lines with direct mechanical transcription from `FA`.)*

### 6.3 Handoff note for Milestone 3 (Rust `native::authorized` → `VerifiedClosed`)

The port holds most of the Rust-to-`ClosedCheck` bridge needed in Milestone 3 (*read*):
- `Layered/Check/VerifierCalls.lean` (`nativeAuthorized_callsP`, `nativeVerify_dependencies_startP`, `nativeVerifyLoop_dependenciesP`, `nativeVerifyLoop_tailP`: the parts of a returning run of the generated `authorized` and of a run of `verify` that returned `true`) and `Layered/Check/VerifierSchemaP.lean` (`nativeHolds_positive_callsP`: the checks inside a positive run of `holds`),
- `Layered/Check/VerifierHolds.lean` (`holds_calls`),
- `Layered/Check/VerifierTelescope.lean` (`holds_loop_terms`, `holds_telescope_certificate`),
- `Layered/Check/VerifierRowInterpretation.lean` (`bitwise_function_reading`, `fix_functional_reading`, `fix_functional_wrapped_reading`),
- `Layered/Check/NativeVerdicts.lean` (`native_verify_frameP`, the verifier's frame, with `authorized_verdictsP` and `record_frame_verdictsP` from it).

Milestone 3 must connect the physical receipt to the consumer's arithmetic proof.

1. **Read `Node::Nat` literals as unary numerals `P.lit k` (`L k`).** In Rust, `Verifier::zero` builds the constant `Nat.zero` (`native.rs:468`), whereas `Verifier::lit k` builds a literal node `Node::Nat(k)` (`:476`) for `1`, `2`, and the base values `0`/`1` of `mul`/`pow`/`gcd`/`bitwise`, on an engine with native arithmetic off. In §§4–5, `L k` is the unary numeral `w (P.lit k) = w (numeral P.zero P.succ k)`. Identifying `Node::Nat(k)` with `P.lit k` is the literal-reading rule of `ExprDenotes` (`litN`, `EndStatement/Syntax.lean:524–530, 613–668`) together with the engine's soundness on literal nodes (`derives_sound`), owed by Milestone 3 when turning a returned `Verifier::holds` into a `ClosedCheck`.
2. Connect `holds_telescope_certificate` (`SchemaCert`) through `declCertificate_metalean_sound` + `derives_sound` to `ClosedCheck` (V4–V6 of [host-native-refinement.md](host-native-refinement.md)), unfold `Verifier.op` per family (V9), and induct on `NatBinOp.rank` (V10) to produce `VerifiedClosed` and invoke `native_row_sound` (with `ReservedNatBool P` supplied by Milestone 1a's `reserved_nat_typed`).
3. Supply the consumer agreement for those checks using [V7 and V10](host-native-refinement.md#stateful-receipt-interpretation). Interpret the physical receipt with the worker's declaration mask or the query's false mask. Prove the receipt transports and preserve masked agreement through verifier initialization and extensions before applying the closed-schema lemmas.
