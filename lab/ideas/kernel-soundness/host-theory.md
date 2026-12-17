# Host theorem, theory side: native arithmetic from schema instances

**Signed by the Astra reviewer and the Fable reviewer.**

2026-12-05 — These signatures cover the host execution graph and the session worker amendment, extraction and executable inventories, checkpoint identity, delivered worker outcomes, native arithmetic and its verifier frame, and the two returning witnesses. The reference extraction is Rust `574a24aeff` at proof image `c3abae55a7`. The mutable cancellation poll is at Rust `1d988be105` (`CancelToken::poll`, `limits.rs:45`, called once, by `Budget::beat` at `:116`). The implementation pin for the affected equations is the production image regenerated and stamped at that revision. The operational interpreter and its two adequacy theorems follow the consuming equations and witnesses.

This is the pure half of the extraction and host milestone. It is Lean over Metalean's rules; it mentions no Rust state and no extracted code. Its subject is the one semantic input the earlier milestones take from this one: the `nativeSound` field of `WorldAgreesC`, in the forms `NativeAt` of the [session refinement](session-refinement.md) and `hNatStep` of the registered settlement contracts. It proves that field from closed typing and conversion judgments about schema terms. The [native refinement](host-native-refinement.md) obtains those judgments from a returned `native::authorized`; the [host interface](host-interface.md) and [host refinement](host-refinement.md) supply the linked kernel and its executions.

## Scope

In scope: the abstract Peano system and its numerals; the lemma that recovers an open rule from four closed judgments; the fourteen evaluation theorems, each from the schema instances of its family and the evaluation theorems of the operations it builds on; the assembly of the `nativeSound` field at an arbitrary environment and binding table; `hNatStep`; and the composition of a returned run with the session and module theorems.

Not in scope: that a verifier run yields the closed judgments (native refinement); the structural frame of the verifier (native refinement); the transcripts of `M1Witnesses` (native refinement); the operational host (host interface and refinement).

The existing theorems of `layered/Layered/Nbe/Sound/NatOpEquations.lean` (`natDiv_eq`, `natGcd_eq`, `nativeSound_of_all_natOpEq` and the rest) are not used. They take typed Metalean heads: `ηNat : Head ζ (.inductive Nat.sig)`, `Nat.le`, `False`, `Eq`, `Bool` as inductive heads of fixed signatures, `dite` as a constant of one level. The kernel selects every helper by spelling in the definition closure (`574a24aeff:kernel/src/native.rs:327-332`, `:723-731`, `:899-907`, `:1270-1283`) and only `Nat`, its two constructors, `Bool` and its two constructors have a validated shape (`builtins.rs:164-185`). An operation is native whenever its schemas hold, whatever its helpers are, so the theorem has to hold for arbitrary closed head expressions. Nothing in the proof tree produces `Head L.ζ (.inductive Nat.sig)` for a world, and `nativeSound_of_all_natOpEq` has no caller. The statements below need neither.

## 1. Lemmas used

Metalean sources are relative to `kernel/verification/metalean` on `origin/kernel-metatheory`, layered sources to `kernel/verification/refinement`. FA is `Metalean/Checker/Fast/Acceleration`.

| Name | Source | Statement used |
| --- | --- | --- |
| `Rule`, `Rule.inst` | `Metalean/Checker/Acceleration/Rule.lean:19, 25` | an equation over a well-formed telescope; its instance at convertible substitutions |
| `Ctx.pi_isType_inv` | `Metalean/Typing/Telescope.lean:265` | `E[Γ] ⊢ Δ.pi e : .sort l` gives `E[Γ ++ Δ] ⊢ ok` and `e` a type there |
| `Ctx.lam_wkClosed_apps_beta` | `Metalean/Checker/Value/PartialHead.lean:132` | `((Δ.lam body).wkClosed).apps xs ≡ body.subst xs : T` when the application is typed |
| `pi_wkClosed_apps_aux` | `layered/Layered/Nbe/Sound/ProjectionAndEtaRules.lean:1810` (private) | typing of `f.apps xs` for `f : (Δ.pi ret).wkClosed`; its proof is reused for a congruence |
| `Defeq.wkClosed`, `CtxWF.var`, `SubstWF.id` | `Metalean/Typing/Context.lean:37, 66, 106` | weakening of a closed judgment; variables; the identity substitution |
| `Defeq.left`, `Defeq.regular`, `Defeq.appDF`, `Defeq.defeqDF` | `Metalean/Typing/Defs.lean:658, 661` and the rule constructors | regularity, application congruence, conversion |
| `SubstEq.nil`, `SubstEq.extend` | `Metalean/Typing/Substitution.lean:302, 314` | building a closed substitution equation entry by entry |
| `Expr.subst_id`, `Expr.subst_closed` | `Metalean/Syntax/Expr.lean:528`, `Metalean/Syntax/Substitution.lean:79` | substitution identities |
| `denoteCoord`, `litC`, `litN` | `src/LeapRefinement/EndStatement/Syntax.lean:487, 518, 524` | coordinate denotation and the named Peano expansion |
| `NativeResult` | `layered/Layered/Nbe/Judgments.lean:323` | result of a native operation in a world |
| `WorldAgreesC.nativeSound` | `layered/Layered/Nbe/Motives.lean:913-926` | the field proved |

The proofs of section 4 are those of Metalean's verified accelerations, which the kernel's verifier ports schema by schema: `LiteralRec.natOp`, `LiteralRec.succ_natLit`, `LiteralRec.boolOp_congr` (FA/`LiteralRec.lean:40-75`), `Add.Spec.eval` (`Add.lean:51`), `Pred.Spec.eval` (`Pred.lean:62`), `Sub.Spec.eval` (`Sub.lean:53`), `Mul.Spec.eval` (`Mul.lean:51`), `Pow.Spec.eval` (`Pow.lean:51`), `ShiftLeft.Spec.eval` (`ShiftLeft.lean:51`), `ShiftRight.Spec.eval` (`ShiftRight.lean:53`), `Beq.Spec.eval` (`Beq.lean:63`), `Ble.Spec.eval` (`Ble.lean:56`), `Fuel.RecSpec.goEval`, `Fuel.RecSpec.eval` (`Fuel.lean:237, 303`), `Div.computes` (`Div.lean`), `Mod.computes` and `Mod.Spec.modEval` (`Mod.lean:59, 142`), the reductions of `Decide/Structure.lean` to `Decide.Reduces` (`Decide/Basic.lean`), `NatFix.Spec.cditeReduce`, `NatFix.Spec.ifTrueEval` and the evaluation of `fix.go` (`NatFix.lean:358ff`), `Gcd.Spec.bodyEval` (`Gcd.lean:136`), `Bitwise.Spec.decideOddEval`, `addEval`, `bodyEval` (`Bitwise.lean:255, 263, 270`). They are stated there over Metalean's fast-checker syntax; section 4.1 fixes the translation.

## 2. Definitions

Fix `ζ : Sigs`, `E : Env ζ` with `EnvWF E`. Write `E ⊢₀ a ≡ b : t` for `E[(.nil : Ctx ζ 0 0 0)] ⊢ a ≡ b : t` and `E ⊢₀ a : t` for its diagonal. A head is a closed expression `Expr ζ 0 0`. `ap f [a₁, …, aₖ]` is the left-nested application.

```lean
def numeral (zero succ : Expr ζ 0 0) : Nat → Expr ζ 0 0
  | 0 => zero
  | k + 1 => .app succ (numeral zero succ k)

/-- `Nat`, `Nat.zero` and `Nat.succ` as closed heads, with every numeral typed. -/
structure Peano (E : Env ζ) where
  nat : Expr ζ 0 0
  zero : Expr ζ 0 0
  succ : Expr ζ 0 0
  lit_ty : ∀ k, E ⊢₀ numeral zero succ k : nat

def Peano.lit (P : Peano E) (k : Nat) : Expr ζ 0 0 := numeral P.zero P.succ k

/-- `Bool` and its two literals as closed heads. -/
structure Bools (E : Env ζ) where
  bool : Expr ζ 0 0
  ff : Expr ζ 0 0
  tt : Expr ζ 0 0

def Bools.lit (Bl : Bools E) (v : Bool) : Expr ζ 0 0 := if v then Bl.tt else Bl.ff

def NatEq (P : Peano E) (op : Expr ζ 0 0) (f : Nat → Nat → Nat) : Prop :=
  ∀ a b, E ⊢₀ ap op [P.lit a, P.lit b] ≡ P.lit (f a b) : P.nat

def BoolEq (P : Peano E) (Bl : Bools E) (op : Expr ζ 0 0) (f : Nat → Nat → Bool) : Prop :=
  ∀ a b, E ⊢₀ ap op [P.lit a, P.lit b] ≡ Bl.lit (f a b) : Bl.bool
```

`Peano.lit` is `litN E B` whenever `litC E B \`Nat.zero [] = some P.zero` and `litC E B \`Nat.succ [] = some P.succ`, by unfolding `litN` (E/Syntax:524-530); the two are syntactically equal, no conversion. `lit_ty` is a field and is not derived from schemas. Its source is the reserved-`Nat` clause (the first conjunct of `reservedBuiltins`, MO:890-893), which is conditional on a resolved safe `Nat`; a `Peano` therefore exists only where an operation is authorized, and section 4.4 asks for it there and nowhere else.

The function computed by an operation: `natFn : nbe.NatOp → Option (Nat → Nat → Nat)` is `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `(· / ·)`, `(· % ·)`, `Nat.gcd`, `(· &&& ·)`, `(· ||| ·)`, `(· ^^^ ·)`, `(· <<< ·)`, `(· >>> ·)` on the twelve numeric constructors and `none` on `.Beq`, `.Ble`; `boolFn` is `(· == ·)` on `.Beq`, `decide (· ≤ ·)` on `.Ble` and `none` elsewhere. These are the right-hand sides of `NativeResult` (Judgments:323-342).

```lean
def OpEq (P : Peano E) (Bl : Option (Bools E)) (op : nbe.NatOp) (h : Expr ζ 0 0) : Prop :=
  match natFn op, boolFn op with
  | some f, _ => NatEq P h f
  | none, some f => ∃ B, Bl = some B ∧ BoolEq P B h f
  | none, none => False

/-- The `nativeSound` field at an arbitrary environment, table and world. -/
def NativeField (W : World) (E : Env ζ) {pre} (B : BindingTable E pre) : Prop :=
  ∀ cname op x y r occ rc,
    W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
    NativeResult W op x y r → B.resolve cname = some occ → B.coord occ = some rc →
    ∃ (h' a' b' T r' : Expr ζ 0 0),
      denoteCoord E B rc [] = some h' ∧ litN E B x = some a' ∧ litN E B y = some b' ∧
      (∀ z, r = .nat z → litN E B z = some r') ∧
      (∀ bname cls, r = .neutral (.const bname [] cls) [] →
        ∃ bocc brc, B.resolve bname = some bocc ∧ B.coord bocc = some brc ∧
          denoteCoord E B brc [] = some r') ∧
      (E ⊢₀ .app (.app h' a') b' ≡ r' : T)
```

`WorldAgreesC.nativeSound` of `(W, L)` is `NativeField W L.E L.B` by definition; `NativeAt h W hE a Wp` of the session refinement is `NativeField Wp` at the environment and table of each `Lc W hE h a ps hnd u p`.

### Schema terms and instances

A schema is a telescope `Γ₀ : Ctx ζ 0 0 k` with `T lhs rhs : Expr ζ 0 k`. Its closed check is the pair of judgments the verifier's `holds` establishes (`native.rs:513-531`):

```lean
structure ClosedCheck (E : Env ζ) {k} (Γ₀ : Ctx ζ 0 0 k) (T lhs rhs : Expr ζ 0 k) : Prop where
  type : ∃ u : Level 0, E ⊢₀ Γ₀.pi T : .sort u
  conv : E ⊢₀ Γ₀.lam lhs ≡ Γ₀.lam rhs : Γ₀.pi T
```

A typing schema is the case `rhs = lhs`, where `conv` is the typing of `Γ₀.lam lhs`.

Schema terms are written once, as Lean functions that work at every context depth: each builder of the verifier (`native.rs:441-510` and the per-family builders) becomes a definition `{n : Nat} → Expr ζ 0 n → … → Expr ζ 0 n` over a record of heads, with `c n` a head weakened by `.wkClosed`, `c1 n k` a head already instantiated at `k` copies of level `1`, `app` application, `lit k` the weakened `P.lit k`, `prop` `.sort .zero`, `arrow d b` `.forallE d b.wk`, `konst d b` `.lam d b.wk`, and `lam`/`pi` over a placeholder the binder whose body is the builder applied to `.var (Fin.last n)` and the weakened outer arguments. For each builder prove its substitution lemma, `(f a₁ … aₘ).subst σ = f (a₁.subst σ) … (aₘ.subst σ)`, by unfolding and `Expr.subst`/`Expr.wk_subst`; this is the role of the `instFVars_*` lemmas in Metalean (FA/`Fuel.lean`, `Rec`). A schema of the family tables in section 4 is then the telescope of its context types and the three builders applied to the context variables, and its instance is:

```lean
/-- The instance of a rule at closed arguments: what `Rule.inst` gives at `Γ := .nil`. -/
def Inst (E : Env ζ) {k} (Γ₀ : Ctx ζ 0 0 k) (T lhs rhs : Expr ζ 0 k) : Prop :=
  ∀ σ₁ σ₂ : Subst ζ 0 k 0, E[.nil] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀ →
    E ⊢₀ lhs.subst σ₁ ≡ rhs.subst σ₂ : T.subst σ₁
```

With the substitution lemmas an instance reads as a statement about the builders at closed arguments, for example for the step of addition `∀ x x' y y', E ⊢₀ x ≡ x' : P.nat → E ⊢₀ y ≡ y' : P.nat → E ⊢₀ ap add [x, S y] ≡ S (ap add [x', y']) : P.nat`, and for a context with a dependent entry `(y : Nat) (hy : 1 ≤ y)` the hypothesis on the second argument is at the type instantiated by the first, `E ⊢₀ hy ≡ hy' : le (P.lit 1) y`. The family structures of section 4 have one field `Inst …` per schema. All proofs use instances only.

## 3. From closed checks to instances

**S1 (`pi_wkClosed_apps_congr`).** For `Δ : Ctx ζ ℓ 0 k`, `ret : Expr ζ ℓ k`, `E[Δ] ⊢ ok`, `E[Δ] ⊢ ret typ`, `E[Γ] ⊢ f₁ ≡ f₂ : (Δ.pi ret).wkClosed` and `E[Γ] ⊢ xs ⊣ Δ`: `E[Γ] ⊢ f₁.apps xs ≡ f₂.apps xs : ret.subst xs`. *Proof.* The proof of `pi_wkClosed_apps_aux` (ProjectionAndEtaRules:1810-1859) with `hf` a conversion: it is an induction on `Δ` whose step is one `Defeq.appDF`, which already takes a conversion of functions and of arguments; the argument conversion is the reflexive one from `hxs`.

**S2 (`rule_of_closed`).**

```lean
theorem rule_of_closed {k} {Γ₀ : Ctx ζ 0 0 k} {T lhs rhs : Expr ζ 0 k}
    (hE : EnvWF E) (h : ClosedCheck E Γ₀ T lhs rhs) : Rule E Γ₀ lhs rhs T
```

*Proof.* From `h.type` and `Ctx.pi_isType_inv Γ₀` at the empty context: `hΓ : E[Γ₀] ⊢ ok` and `E[Γ₀] ⊢ T typ`. Weaken `h.conv` by `Defeq.wkClosed` to `E[Γ₀] ⊢ (Γ₀.lam lhs).wkClosed ≡ (Γ₀.lam rhs).wkClosed : (Γ₀.pi T).wkClosed`. Apply S1 at `Γ := Γ₀`, `Δ := Γ₀`, `xs := fun v => .var v`, typed by `SubstWF.id`; the type is `T.subst Subst.id = T` (`Expr.subst_id`). The two sides are typed by `Defeq.left` and its symmetric form, so `Ctx.lam_wkClosed_apps_beta` reduces each: `((Γ₀.lam lhs).wkClosed).apps xs ≡ lhs : T` and the same for `rhs`. Symmetry and transitivity give `E[Γ₀] ⊢ lhs ≡ rhs : T`; with `hΓ` this is the rule.

**S3 (`inst_of_closed`).** `ClosedCheck E Γ₀ T lhs rhs → Inst E Γ₀ T lhs rhs`, by S2 and `Rule.inst` at `Γ := .nil`. A substitution equation for a telescope of `k` entries is built by `SubstEq.nil` and `k` uses of `SubstEq.extend`, one closed conversion per entry, each at its entry type instantiated by the earlier left components; this is Metalean's `rule_have` (Rule.lean:39-55).

No η and no extensionality of Π is used: S2 applies both closed lambdas to the same variables and β-reduces.

## 4. The evaluation theorems

### 4.1 Translation of Metalean's proofs

Metalean's proofs are stated with `FEq E a b t` over fast-checker terms and schemas `Schema.Spec`. Read them over closed expressions as follows. Nothing else occurs in the cited proofs.

| Metalean | Here |
| --- | --- |
| `FEq E a b t` | `E ⊢₀ a ≡ b : t`; the `NoProj` components are dropped |
| `FEq.trans`, `FEq.symm`, `FEq.conv`, `FEq.left` | transitivity, symmetry, `Defeq.defeqDF`, `Defeq.left` |
| `schema_inst h.f S as bs using e₁, …` and `schema_have` | the field `f` of the family, an `Inst`, applied to the substitution equation built from `e₁, …` (S3) |
| `Schema.Spec.closed` | an `Inst` of an empty telescope |
| `nat p`, `zero p`, `succ p e`, `.natLit p k` | `P.nat`, `P.zero`, `.app P.succ e`, `P.lit k` |
| `FEq.natLit hF hn a` | `P.lit_ty a` |
| `FEq.zeroLit`, `FEq.succLit` | reflexivity: `P.lit 0` is `P.zero` and `P.lit (a + 1)` is `.app P.succ (P.lit a)` syntactically |
| `bool b`, `boolLit b v` | `Bl.bool`, `Bl.lit v` |
| `op₂ pos a b`, `.const c #[]` applied, saturated `.ind`/`.ctor` nodes of helpers | `ap` of the helper's head to the parameters, indices and fields in order |
| `FEq.natOp`, `FEq.boolOp` for an earlier operation | that operation's `NatEq`, `BoolEq` |
| `NatSpec`, `NatOpSpec.ofFEq`, `BoolOpSpec.ofFEq`, `constDef`, `Consts.resolve` | not needed: heads are given, the conclusion is `NatEq`/`BoolEq` itself |
| arithmetic facts about `Nat` (`Nat.div_eq_sub_div`, `Nat.mod_eq_sub_mod`, `Nat.gcd_rec`, …) | unchanged; they are facts of the metatheory |

One difference in terms, none in proofs: where Metalean's `Gcd` and `Bitwise` build the recursive call's proof from library lemmas (`Nat.mod_lt`, `Nat.zero_lt_of_ne_zero`, `Nat.bitwise_rec_lemma`, FA/`Gcd.lean:31-33`, `Bitwise.lean:34`), the kernel applies the private proof constant the definition itself applies (`Nat.gcd._unary._proof_1`, `Nat.bitwise._unary._proof_1`, `native.rs:1726-1731`, `:1822-1829`). The proofs use that term only through its typing schema (`recLemmaType`), so the head is a parameter. Likewise the boolean function of a bitwise operation is the argument of `Nat.bitwise` in the operation's value (`native.rs:2027-2040`) and enters only through `fType` and the four `fEval` instances.

### 4.2 Families

Each family is a structure of `Inst` fields over a record of heads. The fields are the kernel's schemas; the last column gives the Metalean structure whose fields they are, in the same order. I compared the two lists entry by entry for every row and the terms of each schema for the rows marked *terms*; for the others the worker's transcription of the builders is the comparison, and a mismatch shows as a proof step of the cited theorem that does not apply.

| Family | Heads | Kernel schemas (`native.rs`) | Metalean (FA) |
| --- | --- | --- | --- |
| `AddSch P add` | | `add` :581-596: base, step, `congruence add`, `succ` typed | `Add.Spec` (`Add.lean:34-38`) *terms* |
| `SubSch P sub pred` | `pred` | `sub` :598-621: pred base, pred step, `pred` typed, base, step, congruence | `Pred.Spec`, `Sub.Spec` *terms* |
| `MulSch P mul add`, `PowSch P pow mul` | | `power` :625-637 with unit `lit 0`, `lit 1`: base, step, congruence of the operation and of the step operation | `Mul.Spec`, `Pow.Spec` *terms* |
| `ShlSch P shl mul` | | `shift_left` :640-652: base, step `shl x (S y) ≡ shl (mul (lit 2) x) y`, congruence | `ShiftLeft.Spec` *terms* |
| `ShrSch P shr div` | | `shift_right` :655-668: base, step `shr x (S y) ≡ div (shr x y) (lit 2)`, congruence of both | `ShiftRight.Spec` *terms* |
| `BeqSch P Bl beq` | | `beq` :671-689: four equations, congruence at `Bl.bool` | `Beq.Spec` *terms* |
| `BleSch P Bl ble` | | `ble` :692-707: three equations, congruence | `Ble.Spec` *terms* |
| `DiteSch P Bl L` | `L`: `dite` (at level 1), `Decidable`, `Decidable.intro`, `False`, `Bool.Reflects`, `Decidable.reflects_decide` | `dite_schemas` :766-826: congruence, intro, reflects congruence, and for both literals the reduction and the reading of `Reflects` | `Decide.Structure` dite section (`Structure.lean:56-83`) *terms* |
| `DecSch P L rel d op` | `rel` the relation, `d` its instance, `op` its boolean | `decides` :829-853: relation typed, instance unfolds to `intro`, `reflects_decide` typed | `Structure.lean` Le section :138-150 and EqNat section :207-221 *terms* |
| `DecBoolSch P Bl L eq d` | `eq` (at level 1), `d` | `decides_bool` :869-895, four literal pairs | `Structure.lean:277-296` *terms* |
| `FuelSch P F` | `F`: `le`, `decLe`, `sub`, `lt_succ_self`, `div_rec_fuel_lemma` | `fuel_schemas` :926-957: three typings | `Fuel.Spec` (`Fuel.lean:86-89`) *terms* |
| `RecSch P L F R` | `R`: `go`, `entry`, and `division : Bool` selecting step `S`/identity and base `zero`/`x` | `fuel_entry_schemas` :1030-1058, `fuel_entry_branch_schemas` :1061-1086, `fuel_step_schemas` :1089-1116, `fuel_step_branch_schemas` :1119-1158: twelve | `Fuel.RecSpec` (`Fuel.lean:179-191`) *terms* |
| `ModSch P L F mod core` | `core` | `congruence mod`, `mod_unfold_schemas` :1196-1216, `mod_branch_schemas` :1219-1253: eight | `Mod.Spec` (`Mod.lean:114-122`) *terms* |
| `FixSch P Bl L F X` | `X`: `PSigma`, `PSigma.mk`, `PSigma.casesOn`, `fix.go`, `eager`, `fix._proof_1`, `Eq`, `instDecidableEqNat`, `instDecidableEqBool`, `beq` | `fix_recursion_schemas` :1470-1519 (five), `fix_measure_schemas` :1522-1557 (five), `fix_logic_schemas` :1560-1610 (eight), `fix_step_schemas` :1613-1660 (four) | `NatFix.Spec` (`NatFix.lean:288-310`), 22 fields, lists compared |
| `UnfoldSch P F X op g body` | `g` the functional, `body` the step | `unfolds_to_fix` :1671-1690: four | `NatFix.FixSpec` (`NatFix.lean:313-317`), lists compared |
| `EuclidSch P L F X mod prf` | `prf` the recursive call's proof | `euclid_schemas` :1758-1800: four | `Gcd.Spec` (`Gcd.lean:104-109`), lists compared |
| `BitsSch P Bl L F X mod div add decide prf fn tbl` | `fn` the boolean function, `tbl : Bool → Bool → Bool` | `bits_schemas` :1890-1933 (four), `bits_function_schemas` :1936-1976 (`fApp`, `decide` typed, `decide (y = z) ≡ beq y z`, congruence of `add`, `fn` typed, four table equations) | `Bitwise.Spec` (`Bitwise.lean:202-213`) with `Structure.lean:338-342`, lists compared |

`tbl` is the truth table of `table` (`native.rs:341-347`): `(· && ·)` for `.Land`, `(· || ·)` for `.Lor`, `(· != ·)` for `.Xor`.

### 4.3 The verified operations

```lean
inductive Verified (P : Peano E) (Bl : Option (Bools E)) : nbe.NatOp → Expr ζ 0 0 → Prop
  | add {h} : AddSch P h → Verified P Bl .Add h
  | sub {h pred} : SubSch P h pred → Verified P Bl .Sub h
  | mul {h add} : Verified P Bl .Add add → MulSch P h add → Verified P Bl .Mul h
  | pow {h mul} : Verified P Bl .Mul mul → PowSch P h mul → Verified P Bl .Pow h
  | shl {h mul} : Verified P Bl .Mul mul → ShlSch P h mul → Verified P Bl .ShiftLeft h
  | shr {h div} : Verified P Bl .Div div → ShrSch P h div → Verified P Bl .ShiftRight h
  | beq {h B} : Bl = some B → BeqSch P B h → Verified P Bl .Beq h
  | ble {h B} : Bl = some B → BleSch P B h → Verified P Bl .Ble h
  | div {h B L F go ble} : Bl = some B → Verified P Bl .Sub F.sub → Verified P Bl .Ble ble →
      FuelSch P F → DiteSch P B L → DecSch P L (le F) F.decLe ble →
      RecSch P L F ⟨go, h, true⟩ → Verified P Bl .Div h
  | mod {h B L F go core ble} : Bl = some B → Verified P Bl .Sub F.sub → Verified P Bl .Ble ble →
      FuelSch P F → DiteSch P B L → DecSch P L (le F) F.decLe ble →
      RecSch P L F ⟨go, core, false⟩ → ModSch P L F h core → Verified P Bl .Mod h
  | gcd {h B L F X mod prf g body} : Bl = some B → Verified P Bl .Mod mod → Verified P Bl .Beq X.beq →
      FuelSch P F → FixSch P B L F X → DecSch P L (eqNat X) X.decEqNat X.beq → DiteSch P B L →
      DecBoolSch P B L X.eq X.decEqBool → UnfoldSch P F X h g body → EuclidSch P L F X mod prf →
      body = euclidLam P L F X mod prf → Verified P Bl .Gcd h
  | bits {op h B L F X mod div add decide prf fn g body} : op = .Land ∨ op = .Lor ∨ op = .Xor →
      Bl = some B → Verified P Bl .Beq X.beq → Verified P Bl .Mod mod → Verified P Bl .Div div →
      Verified P Bl .Add add →
      FuelSch P F → FixSch P B L F X → DecSch P L (eqNat X) X.decEqNat X.beq → DiteSch P B L →
      DecBoolSch P B L X.eq X.decEqBool → UnfoldSch P F X h g body →
      BitsSch P B L F X mod div add decide prf fn (tbl op) →
      body = bitsLam P B L F X mod div add decide prf fn → Verified P Bl op h
```

The premises of each constructor are the schemas the verifier checks for that operation (`Verifier::op`, `native.rs:560-579`, with `fuel_recursion` :1163-1172, `modulo` :1256-1265, `fix_common` :1693-1704, `gcd` :1803-1811, `bitwise` :1979-2002) and the `Verified` premises are its `dependencies` (:117-127); the same head names the dependency in the schemas and in the authorization loop (`closure.get` on the same spelling, `:181-187` and `:564-569`, `:900-903`, `:962`, `:1279`, `:1806`, `:1987-1989`). `Verified` is indexed by the operation and its head only; it does not ask that the head be the denotation of a constant with a recognized display name.

**E (`verified_eq`).** `Verified P Bl op h → OpEq P Bl op h`. *Proof.* Induction on the derivation. In each case the conclusion is the cited theorem of section 1 under the translation of 4.1, with the dependencies' equations from the induction hypotheses:

- `add`, `sub`, `mul`, `pow`, `shl`, `shr`: `LiteralRec.natOp` on the second argument with the family's base and step, `succ_natLit` where the step wraps in `S`, and for `sub` `Pred.Spec.eval`. `shl` uses the induction hypothesis at the doubled first argument, which `natOp` provides by quantifying over it.
- `beq`, `ble`: the double induction of `Beq.Spec.eval`, `Ble.Spec.eval`, with `boolOp_congr`.
- `div`, `mod`: `DiteSch` and `DecSch` with `BoolEq` of `ble` give `Decide.Reduces` at `le (lit b) (lit a)` with the boolean `decide (b ≤ a)` (the Le section of `Decide/Structure.lean` after the schema list); `Fuel.RecSpec.eval` with `Div.computes`, or `Mod.computes` and `Mod.Spec.modEval`.
- `shr` after `div`; `gcd` and the three bitwise operations: the same reductions for `=` on `Nat` (with `BoolEq` of `beq`) and on the boolean literals, `NatFix`'s evaluation of `fix.go` by induction on the measure with `BodyEval`, and `Gcd.Spec.bodyEval` or `Bitwise.Spec.bodyEval` with the equations of `mod`, `div`, `add`. `Nat.land`, `Nat.lor`, `Nat.xor` are `Nat.bitwise` at their tables by definition, as in `verifyLand`, `verifyLor`, `verifyXor` (`Bitwise.lean:370-392`).

### 4.4 The field

**F (`nativeField_of_verified`).**

```lean
/-- What one authorized operation supplies: its own Peano system, the reading of its numerals and
boolean results in this table, and its verified head. -/
def OpReceipt (W : World) (E : Env ζ) {pre} (B : BindingTable E pre) (op : nbe.NatOp)
    (rc : RoleCoord (ζ := ζ)) : Prop :=
  ∃ (P : Peano E) (Bl : Option (Bools E)) (h : Expr ζ 0 0),
    litC E B `Nat.zero [] = some P.zero ∧ litC E B `Nat.succ [] = some P.succ ∧
    (∀ Bo, Bl = some Bo →
      (∀ b, W.ReservedSafe W.known.bool_true b → ∃ bocc brc, B.resolve b = some bocc ∧
        B.coord bocc = some brc ∧ denoteCoord E B brc [] = some Bo.tt) ∧
      (∀ b, W.ReservedSafe W.known.bool_false b → ∃ bocc brc, B.resolve b = some bocc ∧
        B.coord bocc = some brc ∧ denoteCoord E B brc [] = some Bo.ff)) ∧
    denoteCoord E B rc [] = some h ∧ Verified P Bl op h

theorem nativeField_of_verified {W : World} {pre} {B : BindingTable E pre}
    (ops : ∀ cname op occ rc, W.ClassIs cname .Definition → W.natOp cname = some op →
      W.authorized cname → B.resolve cname = some occ → B.coord occ = some rc →
      OpReceipt W E B op rc) :
    NativeField W E B
```

The Peano system is inside the implication: a world in which no operation is authorized, for instance a fresh one without `Nat.zero`, has a vacuous field and owes no `Peano`. The supplier builds `P` from the receipt of the operation at hand and from the reserved clauses taken as separate hypotheses, never from the `WorldAgreesC` whose `nativeSound` field is being filled.

*Proof.* Take the hypotheses of the field and the receipt from `ops`; E gives `OpEq`. `litN E B k = some (P.lit k)` for every `k` by induction from the two `litC` equations and the definition of `numeral`. For a numeric `op`, `NativeResult` gives `r = .nat (f x y)`; take `h' := h`, `a' := P.lit x`, `b' := P.lit y`, `T := P.nat`, `r' := P.lit (f x y)`; the bool clause is vacuous and the equation is `NatEq` at `x`, `y`. For `.Beq` and `.Ble`, `OpEq` gives `Bo` with `Bl = some Bo` and `BoolEq`; `NativeResult` gives a name `b` with `W.ReservedSafe` of `bool_true` or `bool_false` according to the test and `r` the constant `b`, so the receipt's third conjunct supplies its occurrence and `r' := Bo.lit (f x y)`, `T := Bo.bool`; the numeral clause is vacuous. This is the case analysis of `nativeSound_of_all_natOpEq` (NatOpEquations:1110ff) without its two congruence lemmas, which are not needed because the numerals of the field are the numerals of the equation.

**N (`hNatStep`).** The binder `hNatStep` is registered at eight paths of `audit/contracts/expected.tsv`: `Layered.Check.FlushBatchAdmit.snocAxiom` (035), `.snocDef` (040), `.snocOpaque` (036), `Layered.Check.M1EntryStep.declareConst` (014), `.declareQuotMember` (037), `.declareQuotType` (034), `Layered.Check.ReadStep.quotMember` (072), `.quotType` (064). It is consumed by `nativeSound_lift_step` (`layered/Layered/Check/InductiveBridge.lean:8640-8662`), whose conclusion is `NativeField W₁ L₁.E L₁.B` for the world, environment and table after the step, and in the `declareConst` arm by `worldAgreesC_retarget` (`EntryPointsSoundness.lean:9808-9814`, `NdjsonCouple.lean:252-259`), which builds the agreement of the target world over the same table. In both the binder serves only to fill the `nativeSound` field of the target. It has three shapes (EPS:7300, 7413, 7529, 7851, 8033, 8172).

1. In `snocDef` and the quotient-member constructors it is a disjunction whose second arm is, word for word, the body of `NativeField W₁ E₁ B₁`. `NativeField W₁ E₁ B₁ → hNatStep` by the right injection.
2. In `snocAxiom`, `snocOpaque` and the quotient-type constructors it asks that an authorized definition resolving in the new table resolve in the old one at the mapped coordinate. This is a fact about the step's table and not about arithmetic: the name has class `Definition` in the target world, the new row does not, so the name is old; the step's table extension gives the old resolution and the mapped coordinate. Its provider is the lemma that builds the step's table.
3. In `declareConst` it asks for the authorization and the result in the static world before the call, from those after it. `authorized` unfolds to `NativeMatch` at the input's terms, environment and context (`layered/Layered/Check/EngineWorld.lean:64-65`), so this is a transport of a verifier receipt backwards along a call that adds a row. Neither F nor a constructor of `NativeMatch` gives it; a proof would have to show that the returned `native.verify` is unchanged when the new row is removed.

The internal admission and retarget lemmas take the target's field from F at `(W₁, E₁, B₁)` and do not use the binder. The registered constructors and the versioned contracts keep their statements at their pins. Whether a registered path is edited is decided per path with the extraction worker, on this basis: shapes 1 and 2 can be supplied as stated by whoever builds the trace; shape 3 at `M1EntryStep.declareConst` (014) cannot be supplied from this milestone's theorems, so a from-new result through that constructor either carries the binder as a premise or the constructor takes the target's field in its place.

## 5. Composition with a returned run

The session theorem concludes, for every `p` with `ExecPinned b p` and `Live p` in its alphabet, the clauses of `KernelSound` at `p`. The host interface defines the initial machines `InitialMachine b s₀`, the runs `Run b s₀ xs s` of the linked kernel with its threaded host state, the projection `project` of one returned call to its event, and proves that a run from an initial machine projects to a pinned prefix, `returned_prefix_adequate : InitialMachine b s₀ → Run b s₀ xs s → ExecPinned b (xs.map project) ∧ HostRep b s (endState (xs.map project))`. The composition for the fresh session slice is the instance:

```lean
theorem run_sound (b : BuildIdentity) (A : Call → Prop)
    (sound : KernelSound b A) {s₀ xs s} (init : InitialMachine b s₀) (run : Run b s₀ xs s)
    (alpha : ∀ ev ∈ xs.map project, A ev.call) (live : Live (xs.map project)) :
    (∀ o ∈ observations (xs.map project), PhysicalAt (xs.map project) o) ∧
    ∀ J : Selection (xs.map project), ∃ D : WorldFamily (xs.map project) J, FamilyOK D
```

*Proof.* `sound.2 (xs.map project) alpha (returned_prefix_adequate init run).1 live`. The positional arm is the same with `PositionalInductiveOnlySound` and `FamilyOKCore false`.

`KernelSound b A` in this unconditional form is available for the session alphabet only: it is the pair of `M1Witnesses b` (native refinement, on the same run relation) and the per-prefix theorem of the session milestone with its suppliers, `ExtractionAndHostPremises b`, the worker and owner clauses in the form the host interface gives them, `NativeChecks` from the native refinement, and `BlockCalls` from the inductive milestone. For the module alphabet the same instance is taken of `ModuleReturns b` at `xs.map project`, and its conclusion is the module theorem's own, unchanged: the selection `J`, the plans and roots, and the external-source premises including `DependencyBytesBound` stay where the module interface puts them. No statement here removes or weakens one of them.

## 6. What the theory needs

1. From the native refinement, at each consumer world `(W, E, B)` and for every authorized operation name resolving in `B`: `OpReceipt W E B op rc`. Then F gives `NativeField`, which is `NativeAt` and the second arm of `hNatStep`.
2. From the native refinement, for each schema of a `Verified` constructor: `ClosedCheck` at the schema's telescope and builders. S3 turns it into the family's field.
3. From the host interface: `InitialMachine`, `Run`, `project`, `returned_prefix_adequate` with the redefined `ExecPinned`, and the law `poll_never` for the fixed and unlimited budgets, which the native refinement uses.

Risk: the term-level comparison of the fix, gcd and bitwise schemas (26 + 4 + 13 entries) is by list, not by term, so a deviation in one of them would surface as a failing step when the cited Metalean proof is transcribed. The remedy in that case is local: the instance that failed is restated as the kernel checks it and the one proof step is redone; no other family depends on the shape of another's schemas, only on its `NatEq` or `BoolEq`.
