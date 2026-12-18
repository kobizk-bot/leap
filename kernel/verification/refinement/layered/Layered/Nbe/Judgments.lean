import Layered.Nbe.Code
import LeapRefinement.Decode

/-!
# Layered Cache-Free Operational Relation `Derives`

Cache-free operational relation for the NbE evaluator with flat spines (`List CVal`),
`CHead.proj`, and bidirectional `checkValue`:
1. `Ctx` carries `(unsafe_ : Bool, partial_ : Bool)` (propagated by `Ctx.rescope`); `inferConst`
   and `headConst` (`.full`) gate on `Δ.unsafe_ = false → d.Safe` (`nbe.rs`).
2. `World.StringTypeSchema` requires `d.Safe` (`nbe/string_schema.rs`) and `World.ReservedSafe`
   checks `Nat` (`builtins.rs`) on `inferNat`, `vNat`, `NatCtor`.
3. `whnfRefl`, `convEta`, and `convEtaR` carry no forward-replay decline guards.

Additional shape properties:
- rescoped `.rescope` premises in `structEta`, `bodiesTyped`, `convEta`, `convEtaR`,
  `ctorProjChecked`, `ioOfFull`, `checkFamily`, `quotFamily`;
- `projType` checks owner `n` safety when `g = .full` (`Δ.unsafe_ = false → d.Safe`) matching
  `nbe.rs`, and `ctorProjChecked` rescopes both `vtype .full` and `projType .full`;
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

/-! ### 1. Physical Declaration World (`DeclInfo`, `World`) -/

/-- A physical declaration row as the evaluator rules read it. -/
structure DeclInfo where
  params : List Std.U32
  ty : Std.U32
  kind : env.Kind
  unsafe_ : Bool
  partial_ : Bool

/-- Neither unsafe nor partial. -/
def DeclInfo.Safe (d : DeclInfo) : Prop := d.unsafe_ = false ∧ d.partial_ = false

/-- Evaluation class of a declaration lookup (`nbe.rs:1018-1045`). -/
def classOf : Option DeclInfo → nbe.Class
  | some d => match d.kind with
    | .Definition .. => .Definition
    | .Inductive .. => .Inductive
    | .Constructor .. => .Constructor
    | .Recursor .. => .Recursor
    | .Quot k => if k = "lift" then .QuotLift else if k = "ind" then .QuotInd
        else if k = "ctor" then .QuotMk else .Opaque
    | _ => .Opaque
  | none => .Opaque

/-- Physical declaration world: frozen term/level tables, physical
row lookup `decl`, generation's `known` builtins, `natOp`, and native authorization gate. -/
structure World where
  node : Std.U32 → Option expr_ast.Node
  srcLevel : Std.U32 → Option level_ast.Univ
  level : Std.U32 → Option Lvl
  decl : Std.U32 → Option DeclInfo
  known : nbe.Known
  natOp : Std.U32 → Option native.Op
  authorized : Std.U32 → Prop

namespace World

/-- Syntactic universe-parameter scope check on the source level DAG (`verified_level_scope.rs:8-18`):
every `Param p` occurring in `W.srcLevel l` belongs to `ps`. -/
inductive LevelUsesOnly (W : World) : Std.U32 → List Std.U32 → Prop where
  | zero {l ps} : W.srcLevel l = some .Zero → LevelUsesOnly W l ps
  | param {l p ps} : W.srcLevel l = some (.Param p) → p ∈ ps → LevelUsesOnly W l ps
  | succ {l a ps} : W.srcLevel l = some (.Succ a) → LevelUsesOnly W a ps → LevelUsesOnly W l ps
  | max {l a b ps} : W.srcLevel l = some (.Max a b) → LevelUsesOnly W a ps →
      LevelUsesOnly W b ps → LevelUsesOnly W l ps
  | imax {l a b ps} : W.srcLevel l = some (.IMax a b) → LevelUsesOnly W a ps →
      LevelUsesOnly W b ps → LevelUsesOnly W l ps

def cls (W : World) (n : Std.U32) : nbe.Class := classOf (W.decl n)

/-- A recorded constant class fits the world: current class, or `.Opaque`. -/
def ClassFits (W : World) (n : Std.U32) (c : nbe.Class) : Prop := c = W.cls n ∨ c = .Opaque

/-- Reduction gate: current non-opaque class. -/
def ClassIs (W : World) (n : Std.U32) (c : nbe.Class) : Prop := W.cls n = c ∧ c ≠ .Opaque

/-- Constant term's universe arguments decoded via `W.level`. -/
def args (W : World) (us : expr_ast.universe_args.UniverseArgs) : Option (List Lvl) :=
  (Leap.EndStatement.UniverseArgs.toList us).mapM W.level

/-- A known constant that is declared in `W`. -/
def Known (W : World) (k : Option Std.U32) (n : Std.U32) : Prop :=
  k = some n ∧ (W.decl n).isSome

/-- Reserved-name safety (`builtins.rs:68-77`): `k` resolves to `n` and `W.decl n`
is a safe, non-partial row. -/
def ReservedSafe (W : World) (k : Option Std.U32) (n : Std.U32) : Prop :=
  k = some n ∧ ∃ d, W.decl n = some d ∧ d.Safe

/-- Constant `n` at universe arguments `us` as a bare neutral value with a fitting class. -/
def Named (W : World) (n : Std.U32) (us : List Lvl) (v : CVal) : Prop :=
  ∃ c, W.ClassFits n c ∧ v = .neutral (.const n us c) []

/-- The ten reserved-name slots read by `nbe/string_schema.rs:141-146`. -/
def stringSchemaNames (known : nbe.Known) : List (Option Std.U32) :=
  [known.string, known.string_of_list, known.char_, known.char_of_nat, known.list,
   known.list_nil, known.list_cons, known.nat, known.nat_zero, known.nat_succ]

/-- Helper predicates matching `nbe/string_schema.rs:149-208` for `World.StringTypeSchema`. -/
def SchemaTypeOne (W : World) (d : DeclInfo) : Prop :=
  d.params = [] ∧ ∃ l, W.node d.ty = some (.«Sort» l) ∧ W.level l = some Lvl.zero.succ

def SchemaDomain (W : World) (e : Std.U32) (u : Std.U32) : Prop :=
  ∃ l, W.node e = some (.«Sort» l) ∧ W.level l = some (Lvl.param u).succ

def SchemaListType (W : World) (listName : Std.U32) (e : Std.U32) (u : Std.U32) (idx : Nat) : Prop :=
  ∃ f a us l bi, W.node e = some (.App f a) ∧
    W.node f = some (.Const listName us) ∧ W.args us = some [l] ∧ l = Lvl.param u ∧
    W.node a = some (.Bound bi) ∧ bi.val = idx

/-- Physical string-expansion schema check (`nbe/string_schema.rs:13-36,108-208`), combining
safety (`d.Safe`) on all ten bindings with the exact seven syntactic type/shape checks of
`matches_schema`. -/
def StringTypeSchema (W : World) (e : Std.U32) : Prop :=
  (∃ s, W.node e = some (.Str s)) ∧
  ∃ nStr nOfList nChar nOfNat nList nNil nCons nNat nZero nSucc
    dStr dOfList dChar dOfNat dList dNil dCons dNat dZero dSucc,
    W.known.string = some nStr ∧ W.decl nStr = some dStr ∧ dStr.Safe ∧
    W.known.string_of_list = some nOfList ∧ W.decl nOfList = some dOfList ∧ dOfList.Safe ∧
    W.known.char_ = some nChar ∧ W.decl nChar = some dChar ∧ dChar.Safe ∧
    W.known.char_of_nat = some nOfNat ∧ W.decl nOfNat = some dOfNat ∧ dOfNat.Safe ∧
    W.known.list = some nList ∧ W.decl nList = some dList ∧ dList.Safe ∧
    W.known.list_nil = some nNil ∧ W.decl nNil = some dNil ∧ dNil.Safe ∧
    W.known.list_cons = some nCons ∧ W.decl nCons = some dCons ∧ dCons.Safe ∧
    W.known.nat = some nNat ∧ W.decl nNat = some dNat ∧ dNat.Safe ∧
    W.known.nat_zero = some nZero ∧ W.decl nZero = some dZero ∧ dZero.Safe ∧
    W.known.nat_succ = some nSucc ∧ W.decl nSucc = some dSucc ∧ dSucc.Safe ∧
    -- 1. `String : Type 0`
    W.SchemaTypeOne dStr ∧
    -- 2. `String.ofList : List.{0} Char → String`
    (dOfList.params = [] ∧
      ∃ a b f ch usList usCh usStr,
        W.node dOfList.ty = some (.Pi a b) ∧
        W.node a = some (.App f ch) ∧
        W.node f = some (.Const nList usList) ∧ W.args usList = some [Lvl.zero] ∧
        W.node ch = some (.Const nChar usCh) ∧ W.args usCh = some [] ∧
        W.node b = some (.Const nStr usStr) ∧ W.args usStr = some []) ∧
    -- 3. `Char : Type 0`
    W.SchemaTypeOne dChar ∧
    -- 4. `Char.ofNat : Nat → Char`
    (dOfNat.params = [] ∧
      ∃ a b usNat usCh,
        W.node dOfNat.ty = some (.Pi a b) ∧
        W.node a = some (.Const nNat usNat) ∧ W.args usNat = some [] ∧
        W.node b = some (.Const nChar usCh) ∧ W.args usCh = some []) ∧
    -- 5. `List.{u} : Type u → Type u`
    (∃ u, dList.params = [u] ∧
      ∃ a b, W.node dList.ty = some (.Pi a b) ∧ W.SchemaDomain a u ∧ W.SchemaDomain b u) ∧
    -- 6. `List.nil.{u} : (α : Type u) → List.{u} α`
    (∃ u, dNil.params = [u] ∧
      ∃ a b, W.node dNil.ty = some (.Pi a b) ∧ W.SchemaDomain a u ∧ W.SchemaListType nList b u 0) ∧
    -- 7. `List.cons.{u} : (α : Type u) → α → List.{u} α → List.{u} α`
    (∃ u, dCons.params = [u] ∧
      ∃ a1 b1 a2 b2 a3 b3,
        W.node dCons.ty = some (.Pi a1 b1) ∧ W.SchemaDomain a1 u ∧
        W.node b1 = some (.Pi a2 b2) ∧ W.node a2 = some (.Bound 0#u32) ∧
        W.node b2 = some (.Pi a3 b3) ∧ W.SchemaListType nList a3 u 1 ∧
        W.SchemaListType nList b3 u 2)

/-- `String.ofList` wrapper shape predicate. -/
def StringWrapper (W : World) (ol : Std.U32) : Prop :=
  W.known.string_of_list = some ol ∧
  ∃ d value hints dom body, W.decl ol = some d ∧ d.kind = .Definition value hints ∧ d.Safe ∧
    W.node value = some (.Lam dom body)

/-- Whether a string literal has no supported expansion in `W`. -/
def StringUnsupported (W : World) : Prop :=
  ∃ slot ∈ stringSchemaNames W.known, slot = none ∨ ∀ n, slot = some n → W.decl n = none

end World

/-! ### 2. Term Variable Occurrence, Agreement, and Helper Predicates -/

/-- Whether de Bruijn index `i` is absent from term `e`. -/
inductive Avoids (W : World) : Std.U32 → Nat → Prop where
  | bound {e j i} : W.node e = some (.Bound j) → j.val ≠ i → Avoids W e i
  | free {e fv i} : W.node e = some (.Free fv) → Avoids W e i
  | sort {e l i} : W.node e = some (.«Sort» l) → Avoids W e i
  | const {e c us i} : W.node e = some (.Const c us) → Avoids W e i
  | nat {e k i} : W.node e = some (.Nat k) → Avoids W e i
  | str {e s i} : W.node e = some (.Str s) → Avoids W e i
  | app {e f a i} : W.node e = some (.App f a) → Avoids W f i → Avoids W a i → Avoids W e i
  | lam {e d b i} : W.node e = some (.Lam d b) → Avoids W d i → Avoids W b (i + 1) → Avoids W e i
  | pi {e d b i} : W.node e = some (.Pi d b) → Avoids W d i → Avoids W b (i + 1) → Avoids W e i
  | letE {e t v b i} : W.node e = some (.Let t v b) → Avoids W t i → Avoids W v i →
      Avoids W b (i + 1) → Avoids W e i
  | proj {e n f s i} : W.node e = some (.Proj n f s) → Avoids W s i → Avoids W e i

/-- Two captured environments agree on every de Bruijn index not avoided by `e` and on `subst`. -/
def Agree (W : World) (e : Std.U32) (σ σ' : CEnv) : Prop :=
  σ.subst = σ'.subst ∧ ∀ i, ¬ Avoids W e i → σ.cell i = σ'.cell i

/-- Whether a binder value `P` (`Pi` or `LamType`) avoids bound variable `0` in its body. -/
def PiAvoids (W : World) : CVal → Prop
  | .pi _ _ b => Avoids W b 0
  | .lamType _ _ b => Avoids W b 0
  | _ => False

/-- Term `e` is `k` nested lambdas around `b`. -/
inductive LamsTo (W : World) : Std.U32 → Nat → Std.U32 → Prop where
  | zero {e} : LamsTo W e 0 e
  | succ {e d b k r} : W.node e = some (.Lam d b) → LamsTo W b k r → LamsTo W e (k + 1) r

/-- Term `e` is `k` nested Π types around `b`. -/
inductive PisTo (W : World) : Std.U32 → Nat → Std.U32 → Prop where
  | zero {e} : PisTo W e 0 e
  | succ {e d b k r} : W.node e = some (.Pi d b) → PisTo W b k r → PisTo W e (k + 1) r

/-- Argument `i` of safe definition `n` is absent: its unfolding's lambda body and the rest of its
type after that argument never mention it (`nbe.rs`). -/
def AbsentArg (W : World) (n : Std.U32) (i : Nat) : Prop :=
  ∃ d value hints k body t dom rest, W.decl n = some d ∧ d.kind = .Definition value hints ∧
    d.Safe ∧ LamsTo W value k body ∧ i < k ∧ Avoids W body (k - 1 - i) ∧ PisTo W d.ty i t ∧
    W.node t = some (.Pi dom rest) ∧ Avoids W rest 0

/-- Same-closure fast path (`nbe.rs:4780-4800`). -/
def SameClosure (W : World) : CVal → CVal → Prop
  | .lam d σ₁ b, .lam d' σ₂ b' => d = d' ∧ b = b' ∧
      (∀ i, ¬ Avoids W d i → σ₁.cell i = σ₂.cell i) ∧
      (∀ i, ¬ Avoids W b (i + 1) → σ₁.cell i = σ₂.cell i) ∧ σ₁.subst = σ₂.subst
  | .pi d σ₁ b, .pi d' σ₂ b' => d = d' ∧ b = b' ∧
      (∀ i, ¬ Avoids W d i → σ₁.cell i = σ₂.cell i) ∧
      (∀ i, ¬ Avoids W b (i + 1) → σ₁.cell i = σ₂.cell i) ∧ σ₁.subst = σ₂.subst
  | _, _ => False

/-- Head equality up to fitting constant-class tags. -/
def SameHead (W : World) : CHead → CHead → Prop
  | .rigid k₁ ty₁, .rigid k₂ ty₂ => k₁ = k₂ ∧ ty₁ = ty₂
  | .loc id₁ i₁ ty₁ v₁, .loc id₂ i₂ ty₂ v₂ => id₁ = id₂ ∧ i₁ = i₂ ∧ ty₁ = ty₂ ∧ v₁ = v₂
  | .const n₁ us₁ c₁, .const n₂ us₂ c₂ =>
      n₁ = n₂ ∧ us₁ = us₂ ∧ W.ClassFits n₁ c₁ ∧ W.ClassFits n₁ c₂
  | .proj o₁ f₁ r₁, .proj o₂ f₂ r₂ => o₁ = o₂ ∧ f₁ = f₂ ∧ r₁ = r₂
  | _, _ => False

def IsPi : CVal → Prop | .pi .. | .lamType .. => True | _ => False
def IsLam : CVal → Prop | .lam .. => True | _ => False
def IsTypeV : CVal → Prop | .sort _ | .pi .. | .lamType .. => True | _ => False
def IsTypeOrLit : CVal → Prop | .sort _ | .pi .. | .lamType .. | .nat _ | .str _ => True | _ => False
def IsCtorV : CVal → Prop | .neutral (.const _ _ .Constructor) _ => True | _ => False

/-- Non-recursive 1-constructor 0-index structure (`nbe.rs:1363-1368`). -/
def NonrecStructure (W : World) (induct : Std.U32) : Prop :=
  ∃ d params ctors refl nst all res idx, W.decl induct = some d ∧
    d.kind = .Inductive params 0#usize ctors false refl nst all res idx ∧
    ctors.val.length = 1

/-- Owner's declared result level is positive at every assignment (`nbe.rs:4262`). -/
def NeverZeroOwner (W : World) (n : Std.U32) : Prop :=
  ∃ d np ni ctors rec refl nst all res idx u, W.decl n = some d ∧
    d.kind = .Inductive np ni ctors rec refl nst all res idx ∧
    W.level res = some u ∧ u.Positive

/-- Declared result level zero verdict (`Judgments.lean:720`). -/
def ProjectionOwnerSort (W : World) (n : Std.U32) (isProp : Bool) : Prop :=
  ∃ d np ni ctors rec refl nst all res idx u, W.decl n = some d ∧
    d.kind = .Inductive np ni ctors rec refl nst all res idx ∧
    W.level res = some u ∧ (u (fun _ => 1) = 0 ↔ isProp = true)

/-- Natural numeral constructor form (`Nat.zero` or `Nat.succ n`), with reserved-safe `Nat`
(`builtins.rs:68-77`). -/
def NatCtor (W : World) : Nat → CVal → Prop
  | 0, c => ∃ z, W.ReservedSafe W.known.nat_zero z ∧ W.Named z [] c
  | k + 1, c => ∃ s, W.ReservedSafe W.known.nat_succ s ∧
      ∃ cls, W.ClassFits s cls ∧ c = .neutral (.const s [] cls) [.nat k]

/-- Value recognized by `View.nat_zero` (`nbe.rs:1330-1340`): literal `0` or `Nat.zero`. -/
def NatZeroV (W : World) : CVal → Prop
  | .nat 0 => True
  | .neutral (.const z _ .Constructor) [] => W.known.nat_zero = some z
  | _ => False

/-- Value and predecessor recognized by `View.has_nat_predecessor` / `nat_predecessor`
(`nbe.rs:1342-1357`, `4774-4783`): positive literal `k + 1 ↦ k` or `Nat.succ a ↦ a`. -/
def NatPredV (W : World) : CVal → CVal → Prop
  | .nat (k + 1), r => r = .nat k
  | .neutral (.const s _ .Constructor) [a], r => W.known.nat_succ = some s ∧ r = a
  | _, _ => False

/-- Neutral application guard (`Judgments.lean:700`, updated for flat spines). -/
def NeutralApplication (W : World) (h : CHead) (args : List CVal) (a : CVal) : Prop :=
  ∀ n us k, h = .const n us .Constructor → args = [] →
    a = .nat k → W.ClassIs n .Constructor

/-- Stuck projection guard (`Judgments.lean:707`, updated for flat spines and `CHead.proj`):
projection does not reduce to a constructor field. -/
def ProjStuck (W : World) (s : CVal) (n : Std.U32) (i : Nat) : Prop :=
  match s with
  | .neutral (.const c _ .Constructor) args =>
      ∃ d, W.decl c = some d ∧
        ∀ n' p f, d.kind = .Constructor n' p f → n' ≠ n ∨ args.length ≠ p.val + f.val ∨ f.val ≤ i
  | .neutral _ _ => True
  | .str _ => True
  | _ => False

/-- Structure eta typing grade at pin `9f5a5d8b4d`: `.full` when the major head is a projection,
`.io` otherwise (`Judgments.lean:736`). -/
def etaHeadGrade : CHead → Grade
  | .proj .. => .full
  | _ => .io

def CVal.EtaGrade (major : CVal) (grade : Grade) : Prop :=
  ∃ head args, major = .neutral head args ∧ grade = etaHeadGrade head

def quotMajor : nbe.Class → Nat | .QuotLift => 5 | _ => 4

/-- Result of a native binary `Nat` operation (`nbe.rs:3311-3390`). -/
def NativeResult (W : World) (op : native.Op) (x y : Nat) (r : CVal) : Prop :=
  match op with
  | .Add => r = .nat (x + y)
  | .Sub => r = .nat (x - y)
  | .Mul => r = .nat (x * y)
  | .Pow => r = .nat (x ^ y)
  | .Div => r = .nat (x / y)
  | .Mod => r = .nat (x % y)
  | .Gcd => r = .nat (Nat.gcd x y)
  | .Land => r = .nat (x &&& y)
  | .Lor => r = .nat (x ||| y)
  | .Xor => r = .nat (x ^^^ y)
  | .ShiftLeft => r = .nat (x <<< y)
  | .ShiftRight => r = .nat (x >>> y)
  | .Beq =>
      if x == y then ∃ b, W.ReservedSafe W.known.bool_true b ∧ W.Named b [] r
      else ∃ b, W.ReservedSafe W.known.bool_false b ∧ W.Named b [] r
  | .Ble =>
      if x ≤ y then ∃ b, W.ReservedSafe W.known.bool_true b ∧ W.Named b [] r
      else ∃ b, W.ReservedSafe W.known.bool_false b ∧ W.Named b [] r

/-! ### 3. Checking Frame `Ctx` (with `unsafe_` and `partial_`) -/

/-- A materialized local: its `Free` index, closed type and optional value. `Ctx.locals` and
`Ghost.locals` key it by its store slot `lid`. -/
structure LocalCode where
  index : Nat
  ty : CVal
  value : Option Std.U32

def LocalCode.code (l : LocalCode) (lid : Nat) : CVal :=
  .neutral (.loc lid l.index l.ty l.value) []

/-- Checking frame `Ctx`. -/
structure Ctx where
  depth : Nat
  params : List Std.U32
  scope : Nat
  unsafe_ : Bool
  partial_ : Bool
  locals : Nat → Option LocalCode
  context : Nat

/-- Rescope a frame to another checking scope `(ps, sc, u, p)` (used by existing rescoped rules
`structEta`, `bodiesTyped`, `convEta`, `ctorProjChecked`, `ioOfFull`, `checkFamily`, `quotFamily`). -/
def Ctx.rescope (Δ : Ctx) (ps : List Std.U32) (sc : Nat) (u p : Bool) : Ctx :=
  { Δ with params := ps, scope := sc, unsafe_ := u, partial_ := p }

/-- Whether semantic level `u` mentions only universe parameters in `Δ.params`. -/
def Ctx.Allows (Δ : Ctx) (u : Lvl) : Prop := Lvl.AllowedIn Δ.params u

/-! ### 4. Judgment Forms (`Form`) and Cache-Free Relation `Derives` -/

/-- All judgment forms of the evaluator at pin `9f5a5d8b4d` (flat spines, `CHead.proj`, and
bidirectional `checkValue`). -/
inductive Form where
  | eval (σ : CEnv) (e : Std.U32) (v : CVal)
  | apply (f a r : CVal)
  | applySpine (f : CVal) (args : List CVal) (r : CVal)
  | project (s : CVal) (n : Std.U32) (i : Nat) (r : CVal)
  | strList (check : Bool) (chars : List Char) (r : CVal)
  | strCtor (s r : CVal)
  | stringType (g : Grade) (s τ : CVal)
  | asNat (v : CVal) (n : Nat)
  | whnf (v r : CVal)
  | step (v r : CVal)
  | iotaK (k : Bool) (induct : Std.U32) (np : Nat) (m m' : CVal)
  | iotaEta (induct : Std.U32) (m m' : CVal)
  | iotaLit (m m' : CVal)
  | iotaCheck (k marked : Bool) (n : Std.U32) (us : List Lvl) (pre : List CVal) (m : CVal)
  | quotCheck (n : Std.U32) (us : List Lvl) (pre : List CVal) (m : CVal)
  | kCtor (induct : Std.U32) (np : Nat) (m c : CVal)
  | structEta (induct : Std.U32) (m r : CVal)
  | etaProp (ty : CVal) (induct : Std.U32) (us : List Lvl) (targs : List CVal) (isProp : Bool)
  | etaFields (m : CVal) (induct : Std.U32) (f fields : Nat) (acc r : CVal)
  | proofOnly (induct : Std.U32) (us : List Lvl) (targs : List CVal)
  | fieldsProofs (T : CVal)
  | instMany (T : CVal) (args : List CVal) (R : CVal)
  | majorPremise (n : Std.U32) (us : List Lvl) (pre : List CVal) (D : CVal)
  | sameFamily (actual expected : CVal)
  | convArgs (xs ys : List CVal)
  | conv (x y : CVal)
  | bodiesTyped (d₁ : Std.U32) (σ₁ : CEnv) (b₁ : Std.U32)
      (d₂ : Std.U32) (σ₂ : CEnv) (b₂ : Std.U32) (k : Nat) (dx : CVal)
  | cong (x y : CVal)
  | congBody (x y : CVal)
  | congArgs (xs ys : List CVal)
  | spines (h : CHead) (xs ys : List CVal)
  | sigArg (n : Std.U32) (k : Nat)
  | teleArg (T : CVal) (j k : Nat)
  | etaConv (x y : CVal)
  | etaConvFields (x : CVal) (induct : Std.U32) (f : Nat) (args : List CVal)
  | etaConvUnder (x y t : CVal)
  | dom (v D : CVal)
  | constType (n : Std.U32) (us : List Lvl) (T : CVal)
  | headTy (g : Grade) (h : CHead) (τ : CVal)
  | infer (g : Grade) (σ : CEnv) (e : Std.U32) (τ : CVal)
  | vtype (g : Grade) (v τ : CVal)
  | inst (p a τ : CVal)
  | spine (g : Grade) (c T : CVal) (args : List CVal) (τ : CVal)
  | level (T : CVal) (u : Lvl)
  | isProp (T : CVal) (b : Bool)
  | propGuard (prop : Bool) (D : CVal)
  | projProp (g : Grade) (st : CVal) (prop : Bool)
  | projType (g : Grade) (s st : CVal) (n : Std.U32) (i : Nat) (τ : CVal)
  | projFields (s : CVal) (n : Std.U32) (prop : Bool) (f i : Nat) (T R : CVal)
  | checkValue (allSame : Bool) (σ : CEnv) (v t : Std.U32)

/-- Cache-free operational relation `Derives W Δ form`. -/
inductive Derives (W : World) : Ctx → Form → Prop
  /- Evaluation -/
  | bound {Δ σ e i v} : W.node e = some (.Bound i) → σ.cell i.val = some v →
      Derives W Δ (.eval σ e v)
  | free {Δ σ e i lid l} : W.node e = some (.Free i) → Δ.locals lid = some l → l.index = i.val →
      Derives W Δ (.eval σ e (l.code lid))
  | sort {Δ σ e j u v} : W.node e = some (.«Sort» j) → W.level j = some u →
      v = .sort (u.under σ) → Derives W Δ (.eval σ e v)
  | const {Δ σ e n us ls c v} : W.node e = some (.Const n us) → W.args us = some ls →
      W.ClassFits n c → v = .neutral (.const n (ls.map (·.under σ)) c) [] →
      Derives W Δ (.eval σ e v)
  | nat {Δ σ e k} : W.node e = some (.Nat k) →
      Derives W Δ (.eval σ e (.nat k.val))
  | str {Δ σ e s} : W.node e = some (.Str s) → Derives W Δ (.eval σ e (.str e))
  | lam {Δ σ σ' e d b} : W.node e = some (.Lam d b) → Agree W e σ σ' →
      σ'.Restricts σ → Derives W Δ (.eval σ e (.lam d σ' b))
  | pi {Δ σ σ' e d b} : W.node e = some (.Pi d b) → Agree W e σ σ' →
      σ'.Restricts σ → Derives W Δ (.eval σ e (.pi d σ' b))
  | app {Δ σ e f a F A R} : W.node e = some (.App f a) → Derives W Δ (.eval σ f F) →
      Derives W Δ (.eval σ a A) → Derives W Δ (.apply F A R) → Derives W Δ (.eval σ e R)
  | letE {Δ σ e t v b x r} : W.node e = some (.Let t v b) → Derives W Δ (.eval σ v x) →
      Derives W Δ (.eval (σ.push x) b r) → Derives W Δ (.eval σ e r)
  | proj {Δ σ e n i s S R} : W.node e = some (.Proj n i s) → Derives W Δ (.eval σ s S) →
      Derives W Δ (.project S n i.val R) → Derives W Δ (.eval σ e R)
  /- Application and flat spines -/
  | beta {Δ d σ b a r} : Derives W Δ (.eval (σ.push a) b r) →
      Derives W Δ (.apply (.lam d σ b) a r)
  | succLit {Δ n us k} : W.known.nat_succ = some n →
      Derives W Δ (.apply (.neutral (.const n us .Constructor) []) (.nat k) (.nat (k + 1)))
  | neutralApp {Δ h args a} : NeutralApplication W h args a →
      Derives W Δ (.apply (.neutral h args) a (.neutral h (args ++ [a])))
  | applySpineNil {Δ f} : Derives W Δ (.applySpine f [] f)
  | applySpineCons {Δ f a f' args r} : Derives W Δ (.apply f a f') →
      Derives W Δ (.applySpine f' args r) → Derives W Δ (.applySpine f (a :: args) r)
  /- Projection (flat spines + `CHead.proj`) -/
  | ctorProjNever {Δ c us args n i d p f r} : W.decl c = some d → d.kind = .Constructor n p f →
      args.length = p.val + f.val → args[p.val + i]? = some r → NeverZeroOwner W n →
      Derives W Δ (.project (.neutral (.const c us .Constructor) args) n i r)
  | ctorProjChecked {Δ c us args n i d p f r ps sc u pa A τ} :
      W.decl c = some d → d.kind = .Constructor n p f →
      args.length = p.val + f.val → args[p.val + i]? = some r →
      Derives W (Δ.rescope ps sc u pa) (.vtype .full (.neutral (.const c us .Constructor) args) A) →
      Derives W (Δ.rescope ps sc u pa) (.projType .full (.neutral (.const c us .Constructor) args) A n i τ) →
      Derives W Δ (.project (.neutral (.const c us .Constructor) args) n i r)
  | neutralProj {Δ s n i} : ProjStuck W s n i →
      Derives W Δ (.project s n i (.neutral (.proj n i s) []))
  | strProj {Δ e c c' n i r} : Derives W Δ (.strCtor (.str e) c) → Derives W Δ (.whnf c c') →
      Derives W Δ (.project c' n i r) → Derives W Δ (.project (.str e) n i r)
  /- Strings and numerals -/
  | strNil {Δ check ch ni co cn ol chC niC r T} : W.Known W.known.char_ ch →
      W.Known W.known.list_nil ni → W.known.list_cons = some co →
      W.known.char_of_nat = some cn → W.Known W.known.string_of_list ol →
      W.Named ch [] chC → W.Named ni [Lvl.zero] niC → Derives W Δ (.apply niC chC r) →
      (check = true → Derives W Δ (.vtype .full r T)) → Derives W Δ (.strList check [] r)
  | strCons {Δ check c cs ch co cn chC coC cnC L C1 Ch P r T} : Derives W Δ (.strList check cs L) →
      W.Known W.known.char_ ch → W.Known W.known.list_cons co → W.Known W.known.char_of_nat cn →
      W.Named ch [] chC → W.Named co [Lvl.zero] coC → W.Named cn [] cnC →
      Derives W Δ (.apply coC chC C1) → Derives W Δ (.apply cnC (.nat c.toNat) Ch) →
      Derives W Δ (.apply C1 Ch P) → Derives W Δ (.apply P L r) →
      (check = true → Derives W Δ (.vtype .full r T)) → Derives W Δ (.strList check (c :: cs) r)
  | strCtor {Δ e s L ol olC r} : W.node e = some (.Str s) →
      Derives W Δ (.strList false s.toList L) → W.StringWrapper ol →
      W.Named ol [] olC → Derives W Δ (.apply olC L r) → Derives W Δ (.strCtor (.str e) r)
  | stringIO {Δ e n τ} : W.Known W.known.string n → W.Named n [] τ →
      W.StringTypeSchema e → Derives W Δ (.stringType .io (.str e) τ)
  | stringFullSchema {Δ e n τ} : W.Known W.known.string n → W.Named n [] τ →
      W.StringTypeSchema e → Derives W Δ (.stringType .full (.str e) τ)
  | asNatLit {Δ v k} : Derives W Δ (.whnf v (.nat k)) → Derives W Δ (.asNat v k)
  | asNatZero {Δ v z us c} : Derives W Δ (.whnf v (.neutral (.const z us c) [])) →
      W.ReservedSafe W.known.nat_zero z → Derives W Δ (.asNat v 0)
  | asNatSucc {Δ v s us c a k} : Derives W Δ (.whnf v (.neutral (.const s us c) [a])) →
      W.ReservedSafe W.known.nat_succ s → Derives W Δ (.asNat a k) → Derives W Δ (.asNat v (k + 1))
  /- Weak head reduction -/
  | whnfRefl {Δ v} : Derives W Δ (.whnf v v)
  | whnfStep {Δ v v' r} : Derives W Δ (.step v v') → Derives W Δ (.whnf v' r) →
      Derives W Δ (.whnf v r)
  | stepLocal {Δ lid i ty value args h r} : Derives W Δ (.eval CEnv.empty value h) →
      Derives W Δ (.applySpine h args r) →
      Δ.locals lid = some ⟨i, ty, some value⟩ →
      Derives W Δ (.step (.neutral (.loc lid i ty (some value)) args) r)
  | stepProj {Δ owner field recv recv' g args r} :
      Derives W Δ (.whnf recv recv') → Derives W Δ (.project recv' owner field g) →
      Derives W Δ (.applySpine g args r) →
      Derives W Δ (.step (.neutral (.proj owner field recv) args) r)
  | stepNative {Δ n us a b op x y r} : W.ClassIs n .Definition → W.natOp n = some op →
      W.authorized n → Derives W Δ (.asNat a x) → Derives W Δ (.asNat b y) →
      NativeResult W op x y r →
      Derives W Δ (.step (.neutral (.const n us .Definition) [a, b]) r)
  | stepDelta {Δ n us args d value hints σ₀ h r} : W.decl n = some d →
      d.kind = .Definition value hints → d.Safe → d.params.length = us.length →
      σ₀.IsRoot d.params us →
      Derives W Δ (.eval σ₀ value h) →
      Derives W Δ (.applySpine h args r) →
      Derives W Δ (.step (.neutral (.const n us .Definition) args) r)
  | stepIota {Δ n us args d np ni nm nmin rules k induct m0 m1 m2 m3 c cus cargs rule cd
      cparent cparams fields σ₀ rhs r} :
      W.decl n = some d → d.kind = .Recursor np ni nm nmin rules k induct →
      d.params.length = us.length →
      args[np.val + nm.val + nmin.val + ni.val]? = some m0 →
      Derives W Δ (.iotaK k induct np.val m0 m1) → Derives W Δ (.iotaEta induct m1 m2) →
      Derives W Δ (.whnf m2 m3) → Derives W Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) cargs)) →
      rules.val.find? (·.ctor == c) = some rule →
      W.decl c = some cd → cd.kind = .Constructor cparent cparams fields → fields = rule.nfields →
      cargs.length = cparams.val + fields.val →
      Derives W Δ (.iotaCheck k (match m3 with | .str _ => true | _ => false) n us
        (args.take (np.val + nm.val + nmin.val + ni.val))
        (.neutral (.const c cus .Constructor) cargs)) →
      σ₀.IsRoot d.params us →
      Derives W Δ (.eval σ₀ rule.rhs rhs) →
      Derives W Δ (.applySpine rhs (args.take (np.val + nm.val + nmin.val) ++
        cargs.drop (cargs.length - rule.nfields.val) ++
        args.drop (np.val + nm.val + nmin.val + ni.val + 1)) r) →
      Derives W Δ (.step (.neutral (.const n us .Recursor) args) r)
  | stepQuot {Δ n us c args m0 mc mus x0 x1 rep f r1 r} : (c = .QuotLift ∨ c = .QuotInd) →
      W.ClassIs n c → args[quotMajor c]? = some m0 →
      Derives W Δ (.whnf m0 (.neutral (.const mc mus .QuotMk) [x0, x1, rep])) →
      Derives W Δ (.quotCheck n us (args.take (quotMajor c))
        (.neutral (.const mc mus .QuotMk) [x0, x1, rep])) →
      args[3]? = some f → Derives W Δ (.apply f rep r1) →
      Derives W Δ (.applySpine r1 (args.drop (quotMajor c + 1)) r) →
      W.ClassIs mc .QuotMk →
      Derives W Δ (.step (.neutral (.const n us c) args) r)
  /- Iota and quotient checks -/
  | iotaPlain {Δ induct np m} : Derives W Δ (.iotaK false induct np m m)
  | iotaKLike {Δ induct np m c} : Derives W Δ (.kCtor induct np m c) →
      Derives W Δ (.iotaK true induct np m c)
  | etaSame {Δ induct m} : Derives W Δ (.iotaEta induct m m)
  | etaExpand {Δ induct m r} : ¬ IsCtorV m → Derives W Δ (.structEta induct m r) →
      Derives W Δ (.iotaEta induct m r)
  | litSame {Δ m} : Derives W Δ (.iotaLit m m)
  | litNat {Δ k c} : NatCtor W k c → Derives W Δ (.iotaLit (.nat k) c)
  | litStr {Δ e c c'} : Derives W Δ (.strCtor (.str e) c) → Derives W Δ (.whnf c c') →
      Derives W Δ (.iotaLit (.str e) c')
  | checkK {Δ n us pre m} : Derives W Δ (.iotaCheck true false n us pre m)
  | checkPositive {Δ n us pre E S l c cus cargs cd cparent cparams fields cls iargs marked} :
      Derives W Δ (.majorPremise n us pre E) →
      Derives W Δ (.vtype .io E S) → Derives W Δ (.whnf S (.sort l)) → l.Positive →
      W.decl c = some cd → cd.kind = .Constructor cparent cparams fields →
      (cparams.val ≤ cargs.length ∧ (marked = true → cparams.val = 0)) →
      Derives W Δ (.whnf E (.neutral (.const cparent cus cls) iargs)) →
      cparams.val ≤ iargs.length →
      Derives W Δ (.convArgs (cargs.take cparams.val) (iargs.take cparams.val)) →
      Derives W Δ (.iotaCheck false marked n us pre (.neutral (.const c cus .Constructor) cargs))
  | checkFamily {Δ n us pre m E S l ps sc u pa A} : Derives W Δ (.majorPremise n us pre E) →
      Derives W Δ (.vtype .io E S) → Derives W Δ (.whnf S (.sort l)) →
      Derives W (Δ.rescope ps sc u pa) (.vtype .full m A) → Derives W Δ (.sameFamily A E) →
      Derives W Δ (.iotaCheck false false n us pre m)
  | quotPositive {Δ n l us pre mc mus x0 x1 rep a rel} : l.Positive →
      pre[0]? = some a → pre[1]? = some rel →
      Derives W Δ (.convArgs [x0, x1] [a, rel]) →
      Derives W Δ (.quotCheck n (l :: us) pre (.neutral (.const mc (l :: mus) .QuotMk) [x0, x1, rep]))
  | quotFamily {Δ n us pre m E ps sc u pa A} : Derives W Δ (.majorPremise n us pre E) →
      Derives W (Δ.rescope ps sc u pa) (.vtype .full m A) → Derives W Δ (.sameFamily A E) →
      Derives W Δ (.quotCheck n us pre m)
  | kCtor {Δ induct np m ty i ls ci targs id inp ini ctors rec refl nst all res idx ctor cc c ct dir} :
      Derives W Δ (.vtype .io m ty) → Derives W Δ (.whnf ty (.neutral (.const i ls ci) targs)) →
      i = induct → np ≤ targs.length → W.decl i = some id →
      id.kind = .Inductive inp ini ctors rec refl nst all res idx → ctors.val.head? = some ctor →
      W.Named ctor ls cc → Derives W Δ (.applySpine cc (targs.take np) c) →
      Derives W Δ (.vtype .io c ct) →
      (dir = true → Derives W Δ (.conv ct (.neutral (.const i ls ci) targs))) →
      (dir = false → Derives W Δ (.conv (.neutral (.const i ls ci) targs) ct)) →
      Derives W Δ (.kCtor induct np m c)
  | structEta {Δ induct m g ty ls ci targs isProp d params ni ctors rec refl nst all res idx
      ctor cd cparent cparams fields cc r0 r ps sc u pa} :
      NonrecStructure W induct → m.EtaGrade g →
      Derives W (Δ.rescope ps sc u pa) (.vtype g m ty) →
      Derives W Δ (.whnf ty (.neutral (.const induct ls ci) targs)) →
      Derives W Δ (.etaProp (.neutral (.const induct ls ci) targs) induct ls targs isProp) →
      W.decl induct = some d → d.kind = .Inductive params ni ctors rec refl nst all res idx →
      (isProp = true ∨ ∃ lv, W.level res = some lv ∧ (lv.under (CEnv.root d.params ls)).Positive) →
      ctors.val[0]? = some ctor → W.decl ctor = some cd →
      cd.kind = .Constructor cparent cparams fields → params.val ≤ targs.length →
      W.Named ctor ls cc → Derives W Δ (.applySpine cc (targs.take params.val) r0) →
      Derives W Δ (.etaFields m induct 0 fields.val r0 r) →
      Derives W Δ (.structEta induct m r)
  | etaNotProp {Δ ty induct us targs} : Derives W Δ (.isProp ty false) →
      Derives W Δ (.etaProp ty induct us targs false)
  | etaProofOnly {Δ ty induct us targs} : Derives W Δ (.isProp ty true) →
      Derives W Δ (.proofOnly induct us targs) → Derives W Δ (.etaProp ty induct us targs true)
  | etaFieldsDone {Δ m induct f acc} : Derives W Δ (.etaFields m induct f f acc acc)
  | etaFieldsNext {Δ m induct f fields acc p acc' r} : f < fields →
      Derives W Δ (.project m induct f p) → Derives W Δ (.apply acc p acc') →
      Derives W Δ (.etaFields m induct (f + 1) fields acc' r) →
      Derives W Δ (.etaFields m induct f fields acc r)
  | proofOnly {Δ induct us targs d params ni ctors rec refl nst all res idx ctor T0 T} :
      W.decl induct = some d → d.kind = .Inductive params ni ctors rec refl nst all res idx →
      ctors.val[0]? = some ctor → params.val ≤ targs.length →
      Derives W Δ (.constType ctor us T0) → Derives W Δ (.instMany T0 (targs.take params.val) T) →
      Derives W Δ (.fieldsProofs T) → Derives W Δ (.proofOnly induct us targs)
  | fieldsEnd {Δ T cn ls cls sp} :
      Derives W Δ (.whnf T (.neutral (.const cn ls cls) sp)) →
      (cls = .Inductive ∨ cls = .Opaque) →
      Derives W Δ (.fieldsProofs T)
  | fieldsStep {Δ T P D k B} : Derives W Δ (.whnf T P) → IsPi P → Derives W Δ (.dom P D) →
      Derives W Δ (.isProp D true) → P.Below k → D.Below k →
      Derives W Δ (.inst P (.rigidVar k D) B) → Derives W Δ (.fieldsProofs B) →
      Derives W Δ (.fieldsProofs T)
  | instManyNil {Δ T} : Derives W Δ (.instMany T [] T)
  | instManyCons {Δ T P a T' args R} : Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.inst P a T') → Derives W Δ (.instMany T' args R) →
      Derives W Δ (.instMany T (a :: args) R)
  | majorPremise {Δ n us pre T0 T P D} : Derives W Δ (.constType n us T0) →
      Derives W Δ (.instMany T0 pre T) → Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.dom P D) → Derives W Δ (.majorPremise n us pre D)
  | sameFamily {Δ actual expected i ls c1 c2 aargs eargs} :
      Derives W Δ (.whnf actual (.neutral (.const i ls c1) aargs)) →
      Derives W Δ (.whnf expected (.neutral (.const i ls c2) eargs)) →
      aargs.length = eargs.length →
      Derives W Δ (.convArgs aargs eargs) → Derives W Δ (.sameFamily actual expected)
  | convArgsNil {Δ} : Derives W Δ (.convArgs [] [])
  | convArgsCons {Δ x y xs ys dir} :
      (dir = true → Derives W Δ (.conv x y)) → (dir = false → Derives W Δ (.conv y x)) →
      Derives W Δ (.convArgs xs ys) → Derives W Δ (.convArgs (x :: xs) (y :: ys))
  /- Conversion -/
  | convRefl {Δ x} : Derives W Δ (.conv x x)
  | convCong {Δ x y} : Derives W Δ (.cong x y) → Derives W Δ (.conv x y)
  | convStepL {Δ x x' y dir} : Derives W Δ (.step x x') →
      (dir = true → Derives W Δ (.conv x' y)) → (dir = false → Derives W Δ (.conv y x')) →
      Derives W Δ (.conv x y)
  | convStepR {Δ x y y' dir} : Derives W Δ (.step y y') →
      (dir = true → Derives W Δ (.conv x y')) → (dir = false → Derives W Δ (.conv y' x)) →
      Derives W Δ (.conv x y)
  | convWhnfL {Δ x x' y dir} : Derives W Δ (.whnf x x') →
      (dir = true → Derives W Δ (.conv x' y)) → (dir = false → Derives W Δ (.conv y x')) →
      Derives W Δ (.conv x y)
  | convWhnfR {Δ x y y' dir} : Derives W Δ (.whnf y y') →
      (dir = true → Derives W Δ (.conv x y')) → (dir = false → Derives W Δ (.conv y' x)) →
      Derives W Δ (.conv x y)
  | convLam {Δ d₁ σ₁ b₁ d₂ σ₂ b₂ dx dy k bx by' dirD dirB} :
      Derives W Δ (.dom (.lam d₁ σ₁ b₁) dx) → Derives W Δ (.dom (.lam d₂ σ₂ b₂) dy) →
      (dirD = true → Derives W Δ (.conv dx dy)) → (dirD = false → Derives W Δ (.conv dy dx)) →
      σ₁.Below k → σ₂.Below k → dx.Below k → dy.Below k →
      Derives W Δ (.apply (.lam d₁ σ₁ b₁) (.rigidVar k dx) bx) →
      Derives W Δ (.apply (.lam d₂ σ₂ b₂) (.rigidVar k dx) by') →
      Derives W Δ (.bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx) →
      (dirB = true → Derives W Δ (.conv bx by')) → (dirB = false → Derives W Δ (.conv by' bx)) →
      Derives W Δ (.conv (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂))
  | convLamNested {Δ d₁ σ₁ b₁ d₂ σ₂ b₂ dx dy k bx by' dirD dirB} :
      Derives W Δ (.dom (.lam d₁ σ₁ b₁) dx) → Derives W Δ (.dom (.lam d₂ σ₂ b₂) dy) →
      (dirD = true → Derives W Δ (.conv dx dy)) → (dirD = false → Derives W Δ (.conv dy dx)) →
      σ₁.Below k → σ₂.Below k → dx.Below k → dy.Below k →
      Derives W Δ (.apply (.lam d₁ σ₁ b₁) (.rigidVar k dx) bx) →
      Derives W Δ (.apply (.lam d₂ σ₂ b₂) (.rigidVar k dx) by') →
      IsLam bx → IsLam by' →
      (dirB = true → Derives W Δ (.conv bx by')) → (dirB = false → Derives W Δ (.conv by' bx)) →
      Derives W Δ (.conv (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂))
  | bodiesTyped {Δ d₁ σ₁ b₁ d₂ σ₂ b₂ k dx ps₁ sc₁ u₁ p₁ t₁ ps₂ sc₂ u₂ p₂ t₂ dirT} :
      Derives W (Δ.rescope ps₁ sc₁ u₁ p₁) (.infer .full (σ₁.push (.rigidVar k dx)) b₁ t₁) →
      Derives W (Δ.rescope ps₂ sc₂ u₂ p₂) (.infer .full (σ₂.push (.rigidVar k dx)) b₂ t₂) →
      (dirT = true → Derives W Δ (.conv t₁ t₂)) → (dirT = false → Derives W Δ (.conv t₂ t₁)) →
      Derives W Δ (.bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx)
  | convPi {Δ x y dx dy k bx by' dirD dirB} : IsPi x → IsPi y →
      Derives W Δ (.dom x dx) → Derives W Δ (.dom y dy) →
      (dirD = true → Derives W Δ (.conv dx dy)) → (dirD = false → Derives W Δ (.conv dy dx)) →
      x.Below k → y.Below k → dx.Below k → dy.Below k →
      Derives W Δ (.inst x (.rigidVar k dx) bx) → Derives W Δ (.inst y (.rigidVar k dx) by') →
      (dirB = true → Derives W Δ (.conv bx by')) → (dirB = false → Derives W Δ (.conv by' bx)) →
      Derives W Δ (.conv x y)
  | convPiUnused {Δ x y dx dy bx by' dirD dirB} : IsPi x → IsPi y →
      PiAvoids W x → PiAvoids W y →
      Derives W Δ (.dom x dx) → Derives W Δ (.dom y dy) →
      (dirD = true → Derives W Δ (.conv dx dy)) → (dirD = false → Derives W Δ (.conv dy dx)) →
      Derives W Δ (.inst x .unused bx) → Derives W Δ (.inst y .unused by') →
      (dirB = true → Derives W Δ (.conv bx by')) → (dirB = false → Derives W Δ (.conv by' bx)) →
      Derives W Δ (.conv x y)
  | convNeutral {Δ hx hy xs ys} : SameHead W hx hy → Derives W Δ (.spines hx xs ys) →
      Derives W Δ (.conv (.neutral hx xs) (.neutral hy ys))
  | convProj {Δ n i sx sy xs ys dir} :
      (dir = true → Derives W Δ (.conv sx sy)) → (dir = false → Derives W Δ (.conv sy sx)) →
      Derives W Δ (.spines (.proj n i sx) xs ys) →
      Derives W Δ (.conv (.neutral (.proj n i sx) xs) (.neutral (.proj n i sy) ys))
  | convStrEq {Δ e₁ e₂ s} : W.node e₁ = some (.Str s) → W.node e₂ = some (.Str s) →
      Derives W Δ (.conv (.str e₁) (.str e₂))
  | convNatZero {Δ x y} : NatZeroV W x → NatZeroV W y → Derives W Δ (.conv x y)
  | convNatPred {Δ x y px py dir} : NatPredV W x px → NatPredV W y py →
      (dir = true → Derives W Δ (.conv px py)) → (dir = false → Derives W Δ (.conv py px)) →
      Derives W Δ (.conv x y)
  | convProof {Δ x y tx ty dir} : ¬ IsTypeOrLit x → ¬ IsTypeOrLit y →
      Derives W Δ (.vtype .io x tx) → Derives W Δ (.isProp tx true) →
      Derives W Δ (.vtype .io y ty) →
      (dir = true → Derives W Δ (.conv tx ty)) → (dir = false → Derives W Δ (.conv ty tx)) →
      Derives W Δ (.conv x y)
  | convEta {Δ d σ b h args t P dl dt k bl bo ps sc u pa tl tb dirD dirT dirB} :
      Derives W Δ (.vtype .io (.neutral h args) t) → Derives W Δ (.whnf t P) → IsPi P →
      Derives W Δ (.dom (.lam d σ b) dl) → Derives W Δ (.dom P dt) →
      (dirD = true → Derives W Δ (.conv dl dt)) → (dirD = false → Derives W Δ (.conv dt dl)) →
      σ.Below k → (CVal.neutral h args).Below k → P.Below k → dl.Below k → dt.Below k →
      Derives W Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) →
      Derives W Δ (.apply (.neutral h args) (.rigidVar k dl) bo) →
      Derives W (Δ.rescope ps sc u pa) (.infer .full (σ.push (.rigidVar k dl)) b tl) →
      Derives W (Δ.rescope ps sc u pa) (.vtype .full bo tb) →
      (dirT = true → Derives W Δ (.conv tl tb)) → (dirT = false → Derives W Δ (.conv tb tl)) →
      (dirB = true → Derives W Δ (.conv bl bo)) → (dirB = false → Derives W Δ (.conv bo bl)) →
      Derives W Δ (.conv (.lam d σ b) (.neutral h args))
  | convEtaR {Δ d σ b h args t P dl dt k bl bo ps sc u pa tl tb dirD dirT dirB} :
      Derives W Δ (.vtype .io (.neutral h args) t) → Derives W Δ (.whnf t P) → IsPi P →
      Derives W Δ (.dom (.lam d σ b) dl) → Derives W Δ (.dom P dt) →
      (dirD = true → Derives W Δ (.conv dl dt)) → (dirD = false → Derives W Δ (.conv dt dl)) →
      σ.Below k → (CVal.neutral h args).Below k → P.Below k → dl.Below k → dt.Below k →
      Derives W Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) →
      Derives W Δ (.apply (.neutral h args) (.rigidVar k dl) bo) →
      Derives W (Δ.rescope ps sc u pa) (.infer .full (σ.push (.rigidVar k dl)) b tl) →
      Derives W (Δ.rescope ps sc u pa) (.vtype .full bo tb) →
      (dirT = true → Derives W Δ (.conv tl tb)) → (dirT = false → Derives W Δ (.conv tb tl)) →
      (dirB = true → Derives W Δ (.conv bl bo)) → (dirB = false → Derives W Δ (.conv bo bl)) →
      Derives W Δ (.conv (.neutral h args) (.lam d σ b))
  | convNatL {Δ k c h args} : NatCtor W k c → Derives W Δ (.conv c (.neutral h args)) →
      Derives W Δ (.conv (.nat k) (.neutral h args))
  | convNatR {Δ k c h args} : NatCtor W k c → Derives W Δ (.conv (.neutral h args) c) →
      Derives W Δ (.conv (.neutral h args) (.nat k))
  | convStrL {Δ e c c' h args} : Derives W Δ (.strCtor (.str e) c) → Derives W Δ (.whnf c c') →
      Derives W Δ (.conv c' (.neutral h args)) → Derives W Δ (.conv (.str e) (.neutral h args))
  | convStrR {Δ e c c' h args} : Derives W Δ (.strCtor (.str e) c) → Derives W Δ (.whnf c c') →
      Derives W Δ (.conv (.neutral h args) c') → Derives W Δ (.conv (.neutral h args) (.str e))
  | convStructEta {Δ x y} : Derives W Δ (.etaConv x y) → Derives W Δ (.conv x y)
  | convStructEtaR {Δ x y} : Derives W Δ (.etaConv y x) → Derives W Δ (.conv x y)
  | convUnit {Δ x y t i is targs d np ni ctors rec refl nst all res idx ctor cd cparent cparams ty dir} :
      ¬ IsTypeV x → ¬ IsTypeV y → Derives W Δ (.vtype .io x t) →
      Derives W Δ (.whnf t (.neutral (.const i is .Inductive) targs)) → NonrecStructure W i →
      W.decl i = some d → d.kind = .Inductive np ni ctors rec refl nst all res idx →
      targs.length = np.val → ctors.val[0]? = some ctor →
      W.decl ctor = some cd → cd.kind = .Constructor cparent cparams 0#usize →
      Derives W Δ (.vtype .io y ty) →
      (dir = true → Derives W Δ (.conv (.neutral (.const i is .Inductive) targs) ty)) →
      (dir = false → Derives W Δ (.conv ty (.neutral (.const i is .Inductive) targs))) →
      Derives W Δ (.conv x y)
  | etaConv {Δ x c cus yargs cd induct params fields tx ty dir} : ¬ IsTypeV x →
      W.decl c = some cd → cd.kind = .Constructor induct params fields →
      NonrecStructure W induct → yargs.length = params.val + fields.val →
      Derives W Δ (.vtype .io x tx) →
      Derives W Δ (.vtype .io (.neutral (.const c cus .Constructor) yargs) ty) →
      (dir = true → Derives W Δ (.conv tx ty)) → (dir = false → Derives W Δ (.conv ty tx)) →
      Derives W Δ (.etaConvFields x induct 0 (yargs.drop params.val)) →
      Derives W Δ (.etaConv x (.neutral (.const c cus .Constructor) yargs))
  | etaConvFieldsNil {Δ x induct f} : Derives W Δ (.etaConvFields x induct f [])
  | etaConvFieldsCons {Δ x induct f a rest p dir} :
      Derives W Δ (.project x induct f p) →
      (dir = true → Derives W Δ (.conv p a)) → (dir = false → Derives W Δ (.conv a p)) →
      Derives W Δ (.etaConvFields x induct (f + 1) rest) →
      Derives W Δ (.etaConvFields x induct f (a :: rest))
  | etaConvPartial {Δ x c cus yargs cd induct params fields tx ty dir} : ¬ IsTypeV x →
      W.decl c = some cd → cd.kind = .Constructor induct params fields →
      NonrecStructure W induct → yargs.length < params.val + fields.val →
      Derives W Δ (.vtype .io x tx) →
      Derives W Δ (.vtype .io (.neutral (.const c cus .Constructor) yargs) ty) →
      (dir = true → Derives W Δ (.conv tx ty)) → (dir = false → Derives W Δ (.conv ty tx)) →
      Derives W Δ (.etaConvUnder x (.neutral (.const c cus .Constructor) yargs) ty) →
      Derives W Δ (.etaConv x (.neutral (.const c cus .Constructor) yargs))
  | etaConvUnderStep {Δ x y t P D k x' y' t'} :
      Derives W Δ (.whnf t P) → IsPi P → Derives W Δ (.dom P D) →
      x.Below k → y.Below k → t.Below k → P.Below k → D.Below k →
      Derives W Δ (.apply x (.rigidVar k D) x') → Derives W Δ (.apply y (.rigidVar k D) y') →
      Derives W Δ (.inst P (.rigidVar k D) t') →
      Derives W Δ (.etaConvUnder x' y' t') →
      Derives W Δ (.etaConvUnder x y t)
  | etaConvUnderDone {Δ x c cus yargs cd induct params fields t} :
      W.decl c = some cd → cd.kind = .Constructor induct params fields →
      NonrecStructure W induct → yargs.length = params.val + fields.val →
      Derives W Δ (.etaConvFields x induct 0 (yargs.drop params.val)) →
      Derives W Δ (.etaConvUnder x (.neutral (.const c cus .Constructor) yargs) t)
  /- Spines and signatures (flat spines) -/
  | spinesNil {Δ h} : Derives W Δ (.spines h [] [])
  | spinesApp {Δ h xs ys a b dir} : Derives W Δ (.spines h xs ys) →
      (dir = true → Derives W Δ (.conv a b)) → (dir = false → Derives W Δ (.conv b a)) →
      Derives W Δ (.spines h (xs ++ [a]) (ys ++ [b]))
  | spinesProof {Δ n us c xs ys a b} : Derives W Δ (.spines (.const n us c) xs ys) →
      xs.length < 64 → Derives W Δ (.sigArg n xs.length) →
      Derives W Δ (.spines (.const n us c) (xs ++ [a]) (ys ++ [b]))
  | spinesAbsent {Δ n us c xs ys a b} : Derives W Δ (.spines (.const n us c) xs ys) →
      xs.length < 64 → AbsentArg W n xs.length →
      Derives W Δ (.spines (.const n us c) (xs ++ [a]) (ys ++ [b]))
  | sigArg {Δ n k d T} : W.decl n = some d → Derives W Δ (.constType n (paramLevels d.params) T) →
      Derives W Δ (.teleArg T 0 k) → Derives W Δ (.sigArg n k)
  | teleHere {Δ T k P D u} : Derives W Δ (.whnf T P) → IsPi P → Derives W Δ (.dom P D) →
      Derives W Δ (.level D u) → u = Lvl.zero → Derives W Δ (.teleArg T k k)
  | teleNext {Δ T j k P D lvl B} : j < k → Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.dom P D) → P.Below lvl → D.Below lvl →
      Derives W Δ (.inst P (.rigidVar lvl D) B) → Derives W Δ (.teleArg B (j + 1) k) →
      Derives W Δ (.teleArg T j k)
  /- Structural congruence -/
  | congRefl {Δ x} : Derives W Δ (.cong x x)
  | congClosure {Δ x y} : SameClosure W x y → Derives W Δ (.cong x y)
  | congConv {Δ x y dir} :
      (dir = true → Derives W Δ (.conv x y)) → (dir = false → Derives W Δ (.conv y x)) →
      Derives W Δ (.cong x y)
  | congOfBody {Δ x y} : Derives W Δ (.congBody x y) → Derives W Δ (.cong x y)
  | congNeutral {Δ hx xs hy ys} : SameHead W hx hy → Derives W Δ (.congArgs xs ys) →
      Derives W Δ (.cong (.neutral hx xs) (.neutral hy ys))
  | congPi {Δ d₁ σ₁ b₁ d₂ σ₂ b₂ dx dy k bx by' dirD dirB} :
      Derives W Δ (.dom (.pi d₁ σ₁ b₁) dx) → Derives W Δ (.dom (.pi d₂ σ₂ b₂) dy) →
      (dirD = true → Derives W Δ (.cong dx dy)) → (dirD = false → Derives W Δ (.cong dy dx)) →
      σ₁.Below k → σ₂.Below k → dx.Below k → dy.Below k →
      Derives W Δ (.inst (.pi d₁ σ₁ b₁) (.rigidVar k dx) bx) →
      Derives W Δ (.inst (.pi d₂ σ₂ b₂) (.rigidVar k dx) by') →
      (dirB = true → Derives W Δ (.cong bx by')) → (dirB = false → Derives W Δ (.cong by' bx)) →
      Derives W Δ (.cong (.pi d₁ σ₁ b₁) (.pi d₂ σ₂ b₂))
  | congArgsNil {Δ} : Derives W Δ (.congArgs [] [])
  | congArgsCons {Δ x y xs ys dir} :
      (dir = true → Derives W Δ (.cong x y)) → (dir = false → Derives W Δ (.cong y x)) →
      Derives W Δ (.congArgs xs ys) → Derives W Δ (.congArgs (x :: xs) (y :: ys))
  | congBodyRefl {Δ x} : Derives W Δ (.congBody x x)
  | congBodyClosure {Δ x y} : SameClosure W x y → Derives W Δ (.congBody x y)
  | congBodyNeutral {Δ hx xs hy ys} : SameHead W hx hy → Derives W Δ (.congArgs xs ys) →
      Derives W Δ (.congBody (.neutral hx xs) (.neutral hy ys))
  | congBodyProj {Δ n i rx ry xs ys dir} :
      (dir = true → Derives W Δ (.cong rx ry)) → (dir = false → Derives W Δ (.cong ry rx)) →
      Derives W Δ (.congArgs xs ys) →
      Derives W Δ (.congBody (.neutral (.proj n i rx) xs) (.neutral (.proj n i ry) ys))
  | congBodyLam {Δ d₁ σ₁ b₁ d₂ σ₂ b₂ dx dy k bx by' dirD dirB} :
      Derives W Δ (.dom (.lam d₁ σ₁ b₁) dx) → Derives W Δ (.dom (.lam d₂ σ₂ b₂) dy) →
      (dirD = true → Derives W Δ (.cong dx dy)) → (dirD = false → Derives W Δ (.cong dy dx)) →
      σ₁.Below k → σ₂.Below k → dx.Below k → dy.Below k →
      Derives W Δ (.apply (.lam d₁ σ₁ b₁) (.rigidVar k dx) bx) →
      Derives W Δ (.apply (.lam d₂ σ₂ b₂) (.rigidVar k dx) by') →
      (dirB = true → Derives W Δ (.congBody bx by')) → (dirB = false → Derives W Δ (.congBody by' bx)) →
      Derives W Δ (.congBody (.lam d₁ σ₁ b₁) (.lam d₂ σ₂ b₂))
  | congBodyPi {Δ d₁ σ₁ b₁ d₂ σ₂ b₂} : Derives W Δ (.cong (.pi d₁ σ₁ b₁) (.pi d₂ σ₂ b₂)) →
      Derives W Δ (.congBody (.pi d₁ σ₁ b₁) (.pi d₂ σ₂ b₂))
  /- Binder domains and constant types -/
  | domLam {Δ d σ b D} : Derives W Δ (.eval σ d D) → Derives W Δ (.dom (.lam d σ b) D)
  | domPi {Δ d σ b D} : Derives W Δ (.eval σ d D) → Derives W Δ (.dom (.pi d σ b) D)
  | domLamType {Δ D σ b} : Derives W Δ (.dom (.lamType D σ b) D)
  | constType {Δ n us d σ₀ T} : W.decl n = some d → d.params.length = us.length →
      σ₀.IsRoot d.params us →
      Derives W Δ (.eval σ₀ d.ty T) → Derives W Δ (.constType n us T)
  /- Head typing (`headConst` `.full` gated on `Δ.unsafe_ = false → d.Safe`; `headProj` for `CHead.proj`) -/
  | headRigid {Δ g k ty} : Derives W Δ (.headTy g (.rigid k ty) ty)
  | headLoc {Δ g lid i ty v} : Derives W Δ (.headTy g (.loc lid i ty v) ty)
  | headConst {Δ g n us c d T} : W.decl n = some d → d.params.length = us.length →
      (g = .full → (Δ.unsafe_ = false → d.Safe) ∧ ∀ u ∈ us, Δ.Allows u) →
      Derives W Δ (.constType n us T) → Derives W Δ (.headTy g (.const n us c) T)
  | headProj {Δ g owner field recv st τ} :
      Derives W Δ (.vtype g recv st) → Derives W Δ (.projType g recv st owner field τ) →
      Derives W Δ (.headTy g (.proj owner field recv) τ)
  /- Source inference (`inferConst` `.full` gated on `Δ.unsafe_ = false → d.Safe`; `inferNat` uses `ReservedSafe`) -/
  | inferBound {Δ g σ e i v τ} : W.node e = some (.Bound i) → σ.cell i.val = some v →
      Derives W Δ (.vtype .io v τ) → Derives W Δ (.infer g σ e τ)
  | inferFree {Δ g σ e i lid l} : W.node e = some (.Free i) → Δ.locals lid = some l →
      l.index = i.val → Derives W Δ (.infer g σ e l.ty)
  | inferSort {Δ g σ e j u} : W.node e = some (.«Sort» j) → W.level j = some u →
      (g = .full → Δ.Allows (u.under σ) ∧ (σ.noSubst = true → W.LevelUsesOnly j Δ.params)) →
      Derives W Δ (.infer g σ e (.sort (u.under σ).succ))
  | inferConst {Δ g σ e n us ls d T} : W.node e = some (.Const n us) → W.args us = some ls →
      W.decl n = some d → d.params.length = ls.length →
      (g = .full → (Δ.unsafe_ = false → d.Safe) ∧
        (∀ u ∈ ls.map (·.under σ), Δ.Allows u) ∧
        (σ.noSubst = true → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params)) →
      Derives W Δ (.constType n (ls.map (·.under σ)) T) →
      Derives W Δ (.infer g σ e T)
  | inferNat {Δ g σ e k n τ} : W.node e = some (.Nat k) →
      W.ReservedSafe W.known.nat n → W.Named n [] τ → Derives W Δ (.infer g σ e τ)
  | inferStr {Δ g σ e s τ} : W.node e = some (.Str s) →
      Derives W Δ (.stringType g (.str e) τ) → Derives W Δ (.infer g σ e τ)
  | appIOUses {Δ σ e f a T P A τ} : W.node e = some (.App f a) →
      Derives W Δ (.infer .io σ f T) → Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.eval σ a A) → Derives W Δ (.inst P A τ) → Derives W Δ (.infer .io σ e τ)
  | appIOAvoids {Δ σ e f a T P τ} : W.node e = some (.App f a) →
      Derives W Δ (.infer .io σ f T) → Derives W Δ (.whnf T P) → IsPi P → PiAvoids W P →
      Derives W Δ (.inst P .unused τ) → Derives W Δ (.infer .io σ e τ)
  | appFullUses {Δ σ e f a T P D ta dir A τ} : W.node e = some (.App f a) →
      Derives W Δ (.infer .full σ f T) → Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.dom P D) → Derives W Δ (.infer .full σ a ta) →
      (dir = true → Derives W Δ (.conv D ta)) → (dir = false → Derives W Δ (.conv ta D)) →
      Derives W Δ (.eval σ a A) → Derives W Δ (.inst P A τ) →
      Derives W Δ (.infer .full σ e τ)
  | appFullAvoids {Δ σ e f a T P D ta dir τ} : W.node e = some (.App f a) →
      Derives W Δ (.infer .full σ f T) → Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.dom P D) → Derives W Δ (.infer .full σ a ta) →
      (dir = true → Derives W Δ (.conv D ta)) → (dir = false → Derives W Δ (.conv ta D)) →
      PiAvoids W P → Derives W Δ (.inst P .unused τ) →
      Derives W Δ (.infer .full σ e τ)
  | appFullLamClosed {Δ σ e f dom body a dt u d k bt ta dir} :
      W.node e = some (.App f a) → W.node f = some (.Lam dom body) →
      Derives W Δ (.infer .full σ dom dt) → Derives W Δ (.whnf dt (.sort u)) →
      Derives W Δ (.eval σ dom d) → σ.Below k → d.Below k →
      Derives W Δ (.infer .full (σ.push (.rigidVar k d)) body bt) →
      Derives W Δ (.infer .full σ a ta) →
      (dir = true → Derives W Δ (.conv d ta)) → (dir = false → Derives W Δ (.conv ta d)) →
      bt.Below 0 →
      Derives W Δ (.infer .full σ e bt)
  | inferAgree {Δ g σ σ' e τ} : Agree W e σ' σ → σ'.Restricts σ →
      Derives W Δ (.infer g σ' e τ) → Derives W Δ (.infer g σ e τ)
  | lamIO {Δ σ σ' e dom body d} : W.node e = some (.Lam dom body) →
      Derives W Δ (.eval σ dom d) → Agree W e σ σ' → σ'.Restricts σ →
      Derives W Δ (.infer .io σ e (.lamType d σ' body))
  | lamFull {Δ σ σ' e dom body dt u d k bt} : W.node e = some (.Lam dom body) →
      Derives W Δ (.infer .full σ dom dt) → Derives W Δ (.whnf dt (.sort u)) →
      Derives W Δ (.eval σ dom d) → σ.Below k → d.Below k →
      Derives W Δ (.infer .full (σ.push (.rigidVar k d)) body bt) →
      Agree W e σ σ' → σ'.Restricts σ →
      Derives W Δ (.infer .full σ e (.lamType d σ' body))
  | inferPi {Δ g σ e dom body dt u₁ d k bt u₂} : W.node e = some (.Pi dom body) →
      Derives W Δ (.infer g σ dom dt) → Derives W Δ (.whnf dt (.sort u₁)) →
      Derives W Δ (.eval σ dom d) → σ.Below k → d.Below k →
      Derives W Δ (.infer g (σ.push (.rigidVar k d)) body bt) → Derives W Δ (.whnf bt (.sort u₂)) →
      Derives W Δ (.infer g σ e (.sort (u₁.imax u₂)))
  | letIO {Δ σ e t v b x τ} : W.node e = some (.Let t v b) → Derives W Δ (.eval σ v x) →
      Derives W Δ (.infer .io (σ.push x) b τ) → Derives W Δ (.infer .io σ e τ)
  | letFull {Δ σ e t v b tt u vt tv dir x τ} : W.node e = some (.Let t v b) →
      Derives W Δ (.infer .full σ t tt) → Derives W Δ (.whnf tt (.sort u)) →
      Derives W Δ (.infer .full σ v vt) → Derives W Δ (.eval σ t tv) →
      (dir = true → Derives W Δ (.conv tv vt)) → (dir = false → Derives W Δ (.conv vt tv)) →
      Derives W Δ (.eval σ v x) → Derives W Δ (.infer .full (σ.push x) b τ) →
      Derives W Δ (.infer .full σ e τ)
  | inferProj {Δ g σ e n i s st sv τ} : W.node e = some (.Proj n i s) →
      Derives W Δ (.infer g σ s st) → Derives W Δ (.eval σ s sv) →
      Derives W Δ (.projType g sv st n i.val τ) → Derives W Δ (.infer g σ e τ)
  | ioOfFull {Δ σ e τ ps sc u pa} : Derives W (Δ.rescope ps sc u pa) (.infer .full σ e τ) →
      Derives W Δ (.infer .io σ e τ)
  /- Value typing -/
  | vSortIO {Δ u} : Derives W Δ (.vtype .io (.sort u) (.sort u.succ))
  | vSortFull {Δ u} : Δ.Allows u → Derives W Δ (.vtype .full (.sort u) (.sort u.succ))
  | vNat {Δ g k n τ} : W.ReservedSafe W.known.nat n → W.Named n [] τ →
      Derives W Δ (.vtype g (.nat k) τ)
  | vStr {Δ g e τ} : Derives W Δ (.stringType g (.str e) τ) → Derives W Δ (.vtype g (.str e) τ)
  | vLamIO {Δ d σ b D} : Derives W Δ (.dom (.lam d σ b) D) →
      Derives W Δ (.vtype .io (.lam d σ b) (.lamType D σ b))
  | vLamFull {Δ d σ b dt u D k bt} : Derives W Δ (.infer .full σ d dt) →
      Derives W Δ (.whnf dt (.sort u)) → Derives W Δ (.dom (.lam d σ b) D) →
      σ.Below k → D.Below k → Derives W Δ (.infer .full (σ.push (.rigidVar k D)) b bt) →
      Derives W Δ (.vtype .full (.lam d σ b) (.lamType D σ b))
  | vPiIO {Δ v u} : IsPi v → Derives W Δ (.level v u) → Derives W Δ (.vtype .io v (.sort u))
  | vPiFull {Δ d σ b dt u₁ D k bt u₂} : Derives W Δ (.infer .full σ d dt) →
      Derives W Δ (.whnf dt (.sort u₁)) → Derives W Δ (.dom (.pi d σ b) D) →
      σ.Below k → D.Below k → Derives W Δ (.infer .full (σ.push (.rigidVar k D)) b bt) →
      Derives W Δ (.whnf bt (.sort u₂)) → Derives W Δ (.vtype .full (.pi d σ b) (.sort (u₁.imax u₂)))
  | vLamTypeFull {Δ d σ b dt u₁ k B bt u₂} : Derives W Δ (.vtype .full d dt) →
      Derives W Δ (.whnf dt (.sort u₁)) → d.Below k → σ.Below k →
      Derives W Δ (.inst (.lamType d σ b) (.rigidVar k d) B) →
      Derives W Δ (.vtype .full B bt) → Derives W Δ (.whnf bt (.sort u₂)) →
      Derives W Δ (.vtype .full (.lamType d σ b) (.sort (u₁.imax u₂)))
  | vNeutral {Δ g h args T τ} : Derives W Δ (.headTy g h T) →
      Derives W Δ (.spine g h.bare T args τ) → Derives W Δ (.vtype g (.neutral h args) τ)
  | vtypeVariant {Δ g c c' τ} : TagVariant W.ClassFits c c' → Derives W Δ (.vtype g c' τ) →
      Derives W Δ (.vtype g c τ)
  | vtypeIOOfFull {Δ v τ ps sc u pa} : Derives W (Δ.rescope ps sc u pa) (.vtype .full v τ) →
      Derives W Δ (.vtype .io v τ)
  | spineNil {Δ g c T} : Derives W Δ (.spine g c T [] T)
  | spineAppIO {Δ c T P a T' args τ} : Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.inst P a T') → Derives W Δ (.spine .io (c.snocApp a) T' args τ) →
      Derives W Δ (.spine .io c T (a :: args) τ)
  | spineAppFull {Δ c T P D a ta dir T' args τ} : Derives W Δ (.whnf T P) → IsPi P →
      Derives W Δ (.dom P D) → Derives W Δ (.vtype .full a ta) →
      (dir = true → Derives W Δ (.conv D ta)) → (dir = false → Derives W Δ (.conv ta D)) →
      Derives W Δ (.inst P a T') → Derives W Δ (.spine .full (c.snocApp a) T' args τ) →
      Derives W Δ (.spine .full c T (a :: args) τ)
  /- Instantiation -/
  | instPi {Δ d σ b a τ} : Derives W Δ (.eval (σ.push a) b τ) →
      Derives W Δ (.inst (.pi d σ b) a τ)
  | instLamType {Δ d σ b a τ} :
      Derives W Δ (.infer .io (σ.push a) b τ) →
      Derives W Δ (.inst (.lamType d σ b) a τ)
  /- Universe levels and proposition test -/
  | levelSort {Δ T u} : Derives W Δ (.whnf T (.sort u)) → Derives W Δ (.level T u.succ)
  | levelPi {Δ T P D u₁ k B u₂} : Derives W Δ (.whnf T P) → IsPi P → Derives W Δ (.dom P D) →
      Derives W Δ (.level D u₁) → P.Below k → D.Below k →
      Derives W Δ (.inst P (.rigidVar k D) B) → Derives W Δ (.level B u₂) →
      Derives W Δ (.level T (u₁.imax u₂))
  | levelNeutral {Δ T h args S u} : Derives W Δ (.whnf T (.neutral h args)) →
      Derives W Δ (.vtype .io (.neutral h args) S) → Derives W Δ (.whnf S (.sort u)) →
      Derives W Δ (.level T u)
  | propSort {Δ T u} : Derives W Δ (.whnf T (.sort u)) → Derives W Δ (.isProp T false)
  | propPi {Δ T P D k B b} : Derives W Δ (.whnf T P) → IsPi P → Derives W Δ (.dom P D) →
      P.Below k → D.Below k → Derives W Δ (.inst P (.rigidVar k D) B) →
      Derives W Δ (.isProp B b) → Derives W Δ (.isProp T b)
  | propYes {Δ T h args S l} : Derives W Δ (.whnf T (.neutral h args)) →
      Derives W Δ (.vtype .io (.neutral h args) S) → Derives W Δ (.whnf S (.sort l)) →
      l = Lvl.zero → Derives W Δ (.isProp T true)
  | propNo {Δ T h args S l} : Derives W Δ (.whnf T (.neutral h args)) →
      Derives W Δ (.vtype .io (.neutral h args) S) → Derives W Δ (.whnf S (.sort l)) →
      l ≠ Lvl.zero → Derives W Δ (.isProp T false)
  /- Projection typing (`nbe.rs:4236-4295`; owner `n` safety gated on `g = .full → Δ.unsafe_ = false → d.Safe`) -/
  | propGuardSkip {Δ D} : Derives W Δ (.propGuard false D)
  | propGuardCheck {Δ D} : Derives W Δ (.isProp D true) → Derives W Δ (.propGuard true D)
  | projPropIO {Δ st} : Derives W Δ (.projProp .io st false)
  | projPropDeclared {Δ n us cs args} : ProjectionOwnerSort W n true →
      Derives W Δ (.projProp .full (.neutral (.const n us cs) args) true)
  | projPropCheck {Δ n us cs args b} : ProjectionOwnerSort W n false →
      Derives W Δ (.isProp (.neutral (.const n us cs) args) b) →
      Derives W Δ (.projProp .full (.neutral (.const n us cs) args) b)
  | projType {Δ g s st n i τ ls cs sargs d params indices ctors rec refl nst all res idx
      ctor prop T0 T1 T2 P} :
      Derives W Δ (.whnf st (.neutral (.const n ls cs) sargs)) →
      W.decl n = some d → (g = .full → Δ.unsafe_ = false → d.Safe) →
      d.kind = .Inductive params indices ctors rec refl nst all res idx →
      ctors.val = [ctor] → indices = 0#usize ∧ sargs.length = params.val →
      Derives W Δ (.projProp g (.neutral (.const n ls cs) sargs) prop) →
      Derives W Δ (.constType ctor ls T0) → Derives W Δ (.instMany T0 (sargs.take params.val) T1) →
      Derives W Δ (.projFields s n prop 0 i T1 T2) → Derives W Δ (.whnf T2 P) → IsPi P →
      Derives W Δ (.dom P τ) → Derives W Δ (.propGuard prop τ) →
      Derives W Δ (.projType g s st n i τ)
  | projFieldsDone {Δ s n prop i T} : Derives W Δ (.projFields s n prop i i T T)
  | projFieldsUses {Δ s n prop f i T P D fv T' R} : f < i → Derives W Δ (.whnf T P) → IsPi P →
      (prop = true → Derives W Δ (.dom P D)) →
      (prop = true → Derives W Δ (.propGuard prop D)) →
      Derives W Δ (.project s n f fv) → Derives W Δ (.inst P fv T') →
      Derives W Δ (.projFields s n prop (f + 1) i T' R) →
      Derives W Δ (.projFields s n prop f i T R)
  | projFieldsAvoids {Δ s n prop f i T P T' R} : f < i → Derives W Δ (.whnf T P) → IsPi P →
      PiAvoids W P → Derives W Δ (.inst P .unused T') →
      Derives W Δ (.projFields s n prop (f + 1) i T' R) →
      Derives W Δ (.projFields s n prop f i T R)
  /- Bidirectional `check_value` (new at pin `9f5a5d8b4d`, `nbe.rs:5619-5672`) -/
  | checkValueBase {Δ allSame σ v t vt tv dir} :
      Derives W Δ (.infer .full σ v vt) → Derives W Δ (.eval σ t tv) →
      (dir = true → Derives W Δ (.conv vt tv)) → (dir = false → Derives W Δ (.conv tv vt)) →
      Derives W Δ (.checkValue allSame σ v t)
  | checkValueLamSame {Δ σ v t a body tb dv k} :
      W.node v = some (.Lam a body) → W.node t = some (.Pi a tb) →
      Derives W Δ (.eval σ a dv) → σ.Below k → dv.Below k →
      Derives W Δ (.checkValue true (σ.push (.rigidVar k dv)) body tb) →
      Derives W Δ (.checkValue true σ v t)
  | checkValueLamDiff {Δ allSame σ v t a body b tb dt u dv bv dir k} :
      W.node v = some (.Lam a body) → W.node t = some (.Pi b tb) →
      (allSame = false ∨ a ≠ b) →
      Derives W Δ (.infer .full σ a dt) → Derives W Δ (.whnf dt (.sort u)) →
      Derives W Δ (.eval σ a dv) → Derives W Δ (.eval σ b bv) →
      (dir = true → Derives W Δ (.conv dv bv)) → (dir = false → Derives W Δ (.conv bv dv)) →
      σ.Below k → dv.Below k →
      Derives W Δ (.checkValue false (σ.push (.rigidVar k dv)) body tb) →
      Derives W Δ (.checkValue allSame σ v t)

abbrev EvalD (W : World) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (v : CVal) : Prop :=
  Derives W Δ (.eval σ e v)

abbrev WhnfD (W : World) (Δ : Ctx) (v r : CVal) : Prop :=
  Derives W Δ (.whnf v r)

abbrev ConvD (W : World) (Δ : Ctx) (x y : CVal) : Prop :=
  Derives W Δ (.conv x y)

/-- Pointwise monotonic extension of a frame's opened-local map (`P1`: supports lazy
`make_local` allocation in `EnginePost`). -/
def LocalsExtends (L₁ L₂ : Nat → Option LocalCode) : Prop :=
  ∀ i l, L₁ i = some l → L₂ i = some l

/-- `Derives` is monotone in `Δ.locals`: adding newly opened locals preserves every derivation. -/
theorem Derives.mono_locals {W : World} {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    ∀ {L' : Nat → Option LocalCode}, LocalsExtends Δ.locals L' →
      Derives W { Δ with locals := L' } f := by
  induction h with
  | bound h1 h2 => intro _ _; exact .bound h1 h2
  | free h1 h2 h3 => intro _ hE; exact .free h1 (hE _ _ h2) h3
  | sort h1 h2 h3 => intro _ _; exact .sort h1 h2 h3
  | const h1 h2 h3 h4 => intro _ _; exact .const h1 h2 h3 h4
  | nat h1 => intro _ _; exact .nat h1
  | str h1 => intro _ _; exact .str h1
  | lam h1 h2 h3 => intro _ _; exact .lam h1 h2 h3
  | pi h1 h2 h3 => intro _ _; exact .pi h1 h2 h3
  | app h1 _ _ _ ih1 ih2 ih3 => intro _ hE; exact .app h1 (ih1 hE) (ih2 hE) (ih3 hE)
  | letE h1 _ _ ih1 ih2 => intro _ hE; exact .letE h1 (ih1 hE) (ih2 hE)
  | proj h1 _ _ ih1 ih2 => intro _ hE; exact .proj h1 (ih1 hE) (ih2 hE)
  | beta _ ih => intro _ hE; exact .beta (ih hE)
  | succLit h1 => intro _ _; exact .succLit h1
  | neutralApp h1 => intro _ _; exact .neutralApp h1
  | applySpineNil => intro _ _; exact .applySpineNil
  | applySpineCons _ _ ih1 ih2 => intro _ hE; exact .applySpineCons (ih1 hE) (ih2 hE)
  | ctorProjNever h1 h2 h3 h4 h5 => intro _ _; exact .ctorProjNever h1 h2 h3 h4 h5
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 => intro _ hE; exact .ctorProjChecked h1 h2 h3 h4 (ih1 hE) (ih2 hE)
  | neutralProj h1 => intro _ _; exact .neutralProj h1
  | strProj _ _ _ ih1 ih2 ih3 => intro _ hE; exact .strProj (ih1 hE) (ih2 hE) (ih3 hE)
  | strNil h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 =>
    intro _ hE; exact .strNil h1 h2 h3 h4 h5 h6 h7 (ih1 hE) (fun hc => ih2 hc hE)
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro _ hE; exact .strCons (ih1 hE) h2 h3 h4 h5 h6 h7 (ih2 hE) (ih3 hE) (ih4 hE) (ih5 hE) (fun hc => ih6 hc hE)
  | strCtor h1 _ h3 h4 _ ih1 ih2 => intro _ hE; exact .strCtor h1 (ih1 hE) h3 h4 (ih2 hE)
  | stringIO h1 h2 h3 => intro _ _; exact .stringIO h1 h2 h3
  | stringFullSchema h1 h2 h3 => intro _ _; exact .stringFullSchema h1 h2 h3
  | asNatLit _ ih => intro _ hE; exact .asNatLit (ih hE)
  | asNatZero _ h2 ih => intro _ hE; exact .asNatZero (ih hE) h2
  | asNatSucc _ h2 _ ih1 ih2 => intro _ hE; exact .asNatSucc (ih1 hE) h2 (ih2 hE)
  | whnfRefl => intro _ _; exact .whnfRefl
  | whnfStep _ _ ih1 ih2 => intro _ hE; exact .whnfStep (ih1 hE) (ih2 hE)
  | stepLocal _ _ h3 ih1 ih2 => intro _ hE; exact .stepLocal (ih1 hE) (ih2 hE) (hE _ _ h3)
  | stepProj _ _ _ ih1 ih2 ih3 => intro _ hE; exact .stepProj (ih1 hE) (ih2 hE) (ih3 hE)
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 => intro _ hE; exact .stepNative h1 h2 h3 (ih1 hE) (ih2 hE) h6
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 => intro _ hE; exact .stepDelta h1 h2 h3 h4 h5 (ih1 hE) (ih2 hE)
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro _ hE; exact .stepIota h1 h2 h3 h4 (ih1 hE) (ih2 hE) (ih3 hE) (ih4 hE) h9 h10 h11 h12 h13 (ih5 hE) h15 (ih6 hE) (ih7 hE)
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    intro _ hE; exact .stepQuot h1 h2 h3 (ih1 hE) (ih2 hE) h6 (ih3 hE) (ih4 hE) h9
  | iotaPlain => intro _ _; exact .iotaPlain
  | iotaKLike _ ih => intro _ hE; exact .iotaKLike (ih hE)
  | etaSame => intro _ _; exact .etaSame
  | etaExpand h1 _ ih => intro _ hE; exact .etaExpand h1 (ih hE)
  | litSame => intro _ _; exact .litSame
  | litNat h1 => intro _ _; exact .litNat h1
  | litStr _ _ ih1 ih2 => intro _ hE; exact .litStr (ih1 hE) (ih2 hE)
  | checkK => intro _ _; exact .checkK
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hE; exact .checkPositive (ih1 hE) (ih2 hE) (ih3 hE) h4 h5 h6 h7 (ih4 hE) h9 (ih5 hE)
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hE; exact .checkFamily (ih1 hE) (ih2 hE) (ih3 hE) (ih4 hE) (ih5 hE)
  | quotPositive h1 h2 h3 _ ih => intro _ hE; exact .quotPositive h1 h2 h3 (ih hE)
  | quotFamily _ _ _ ih1 ih2 ih3 => intro _ hE; exact .quotFamily (ih1 hE) (ih2 hE) (ih3 hE)
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro _ hE; exact .kCtor (ih1 hE) (ih2 hE) h3 h4 h5 h6 h7 h8 (ih3 hE) (ih4 hE) (fun hd => ih5 hd hE) (fun hd => ih6 hd hE)
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hE; exact .structEta h1 h2 (ih1 hE) (ih2 hE) (ih3 hE) h6 h7 h8 h9 h10 h11 h12 h13 (ih4 hE) (ih5 hE)
  | etaNotProp _ ih => intro _ hE; exact .etaNotProp (ih hE)
  | etaProofOnly _ _ ih1 ih2 => intro _ hE; exact .etaProofOnly (ih1 hE) (ih2 hE)
  | etaFieldsDone => intro _ _; exact .etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 => intro _ hE; exact .etaFieldsNext h1 (ih1 hE) (ih2 hE) (ih3 hE)
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 => intro _ hE; exact .proofOnly h1 h2 h3 h4 (ih1 hE) (ih2 hE) (ih3 hE)
  | fieldsEnd _ h2 ih => intro _ hE; exact .fieldsEnd (ih hE) h2
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hE; exact .fieldsStep (ih1 hE) h2 (ih2 hE) (ih3 hE) h5 h6 (ih4 hE) (ih5 hE)
  | instManyNil => intro _ _; exact .instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 => intro _ hE; exact .instManyCons (ih1 hE) h2 (ih2 hE) (ih3 hE)
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 => intro _ hE; exact .majorPremise (ih1 hE) (ih2 hE) (ih3 hE) h4 (ih4 hE)
  | sameFamily _ _ h3 _ ih1 ih2 ih3 => intro _ hE; exact .sameFamily (ih1 hE) (ih2 hE) h3 (ih3 hE)
  | convArgsNil => intro _ _; exact .convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 =>
    intro _ hE; exact .convArgsCons (fun hd => ih1 hd hE) (fun hd => ih2 hd hE) (ih3 hE)
  | convRefl => intro _ _; exact .convRefl
  | convCong _ ih => intro _ hE; exact .convCong (ih hE)
  | convStepL _ _ _ ih1 ih2 ih3 => intro _ hE; exact .convStepL (ih1 hE) (fun hd => ih2 hd hE) (fun hd => ih3 hd hE)
  | convStepR _ _ _ ih1 ih2 ih3 => intro _ hE; exact .convStepR (ih1 hE) (fun hd => ih2 hd hE) (fun hd => ih3 hd hE)
  | convWhnfL _ _ _ ih1 ih2 ih3 => intro _ hE; exact .convWhnfL (ih1 hE) (fun hd => ih2 hd hE) (fun hd => ih3 hd hE)
  | convWhnfR _ _ _ ih1 ih2 ih3 => intro _ hE; exact .convWhnfR (ih1 hE) (fun hd => ih2 hd hE) (fun hd => ih3 hd hE)
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    intro _ hE; exact .convLam (ih1 hE) (ih2 hE) (fun hd => ih3 hd hE) (fun hd => ih4 hd hE) h5 h6 h7 h8
      (ih5 hE) (ih6 hE) (ih7 hE) (fun hd => ih8 hd hE) (fun hd => ih9 hd hE)
  | convLamNested _ _ _ _ h5 h6 h7 h8 _ _ h11 h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hE; exact .convLamNested (ih1 hE) (ih2 hE) (fun hd => ih3 hd hE) (fun hd => ih4 hd hE) h5 h6 h7 h8
      (ih5 hE) (ih6 hE) h11 h12 (fun hd => ih7 hd hE) (fun hd => ih8 hd hE)
  | bodiesTyped _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro _ hE; exact .bodiesTyped (ih1 hE) (ih2 hE) (fun hd => ih3 hd hE) (fun hd => ih4 hd hE)
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hE; exact .convPi h1 h2 (ih1 hE) (ih2 hE) (fun hd => ih3 hd hE) (fun hd => ih4 hd hE) h7 h8 h9 h10
      (ih5 hE) (ih6 hE) (fun hd => ih7 hd hE) (fun hd => ih8 hd hE)
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hE; exact .convPiUnused h1 h2 h3 h4 (ih1 hE) (ih2 hE) (fun hd => ih3 hd hE) (fun hd => ih4 hd hE)
      (ih5 hE) (ih6 hE) (fun hd => ih7 hd hE) (fun hd => ih8 hd hE)
  | convNeutral h1 _ ih => intro _ hE; exact .convNeutral h1 (ih hE)
  | convProj _ _ _ ih1 ih2 ih3 =>
    intro _ hE; exact .convProj (fun hd => ih1 hd hE) (fun hd => ih2 hd hE) (ih3 hE)
  | convStrEq h1 h2 => intro _ _; exact .convStrEq h1 h2
  | convNatZero h1 h2 => intro _ _; exact .convNatZero h1 h2
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    intro _ hE; exact .convNatPred h1 h2 (fun hd => ih1 hd hE) (fun hd => ih2 hd hE)
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hE; exact .convProof h1 h2 (ih1 hE) (ih2 hE) (ih3 hE) (fun hd => ih4 hd hE) (fun hd => ih5 hd hE)
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    intro _ hE; exact .convEta (ih1 hE) (ih2 hE) h3 (ih3 hE) (ih4 hE) (fun hd => ih5 hd hE) (fun hd => ih6 hd hE)
      h8 h9 h10 h11 h12 (ih7 hE) (ih8 hE) (ih9 hE) (ih10 hE)
      (fun hd => ih11 hd hE) (fun hd => ih12 hd hE) (fun hd => ih13 hd hE) (fun hd => ih14 hd hE)
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    intro _ hE; exact .convEtaR (ih1 hE) (ih2 hE) h3 (ih3 hE) (ih4 hE) (fun hd => ih5 hd hE) (fun hd => ih6 hd hE)
      h8 h9 h10 h11 h12 (ih7 hE) (ih8 hE) (ih9 hE) (ih10 hE)
      (fun hd => ih11 hd hE) (fun hd => ih12 hd hE) (fun hd => ih13 hd hE) (fun hd => ih14 hd hE)
  | convNatL h1 _ ih => intro _ hE; exact .convNatL h1 (ih hE)
  | convNatR h1 _ ih => intro _ hE; exact .convNatR h1 (ih hE)
  | convStrL _ _ _ ih1 ih2 ih3 => intro _ hE; exact .convStrL (ih1 hE) (ih2 hE) (ih3 hE)
  | convStrR _ _ _ ih1 ih2 ih3 => intro _ hE; exact .convStrR (ih1 hE) (ih2 hE) (ih3 hE)
  | convStructEta _ ih => intro _ hE; exact .convStructEta (ih hE)
  | convStructEtaR _ ih => intro _ hE; exact .convStructEtaR (ih hE)
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hE; exact .convUnit h1 h2 (ih1 hE) (ih2 hE) h5 h6 h7 h8 h9 h10 h11 (ih3 hE) (fun hd => ih4 hd hE) (fun hd => ih5 hd hE)
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hE; exact .etaConv h1 h2 h3 h4 h5 (ih1 hE) (ih2 hE) (fun hd => ih3 hd hE) (fun hd => ih4 hd hE) (ih5 hE)
  | etaConvFieldsNil => intro _ _; exact .etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro _ hE; exact .etaConvFieldsCons (ih1 hE) (fun hd => ih2 hd hE) (fun hd => ih3 hd hE) (ih4 hE)
  | etaConvPartial h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hE
    exact .etaConvPartial h1 h2 h3 h4 h5 (ih1 hE) (ih2 hE) (fun hd => ih3 hd hE) (fun hd => ih4 hd hE) (ih5 hE)
  | etaConvUnderStep _ h2 _ h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro _ hE
    exact .etaConvUnderStep (ih1 hE) h2 (ih2 hE) h4 h5 h6 h7 h8 (ih3 hE) (ih4 hE) (ih5 hE) (ih6 hE)
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 => intro _ hE; exact .etaConvUnderDone h1 h2 h3 h4 (ih1 hE)
  | spinesNil => intro _ _; exact .spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 => intro _ hE; exact .spinesApp (ih1 hE) (fun hd => ih2 hd hE) (fun hd => ih3 hd hE)
  | spinesProof _ h2 _ ih1 ih2 => intro _ hE; exact .spinesProof (ih1 hE) h2 (ih2 hE)
  | spinesAbsent _ h2 h3 ih => intro _ hE; exact .spinesAbsent (ih hE) h2 h3
  | sigArg h1 _ _ ih1 ih2 => intro _ hE; exact .sigArg h1 (ih1 hE) (ih2 hE)
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 => intro _ hE; exact .teleHere (ih1 hE) h2 (ih2 hE) (ih3 hE) h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    intro _ hE; exact .teleNext h1 (ih1 hE) h3 (ih2 hE) h5 h6 (ih3 hE) (ih4 hE)
  | congRefl => intro _ _; exact .congRefl
  | congClosure h1 => intro _ _; exact .congClosure h1
  | congConv _ _ ih1 ih2 => intro _ hE; exact .congConv (fun hd => ih1 hd hE) (fun hd => ih2 hd hE)
  | congOfBody _ ih => intro _ hE; exact .congOfBody (ih hE)
  | congNeutral h1 _ ih => intro _ hE; exact .congNeutral h1 (ih hE)
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hE; exact .congPi (ih1 hE) (ih2 hE) (fun hd => ih3 hd hE) (fun hd => ih4 hd hE) h5 h6 h7 h8
      (ih5 hE) (ih6 hE) (fun hd => ih7 hd hE) (fun hd => ih8 hd hE)
  | congArgsNil => intro _ _; exact .congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 => intro _ hE; exact .congArgsCons (fun hd => ih1 hd hE) (fun hd => ih2 hd hE) (ih3 hE)
  | congBodyRefl => intro _ _; exact .congBodyRefl
  | congBodyClosure h1 => intro _ _; exact .congBodyClosure h1
  | congBodyNeutral h1 _ ih => intro _ hE; exact .congBodyNeutral h1 (ih hE)
  | congBodyProj _ _ _ ih1 ih2 ih3 =>
    intro _ hE; exact .congBodyProj (fun hd => ih1 hd hE) (fun hd => ih2 hd hE) (ih3 hE)
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hE; exact .congBodyLam (ih1 hE) (ih2 hE) (fun hd => ih3 hd hE) (fun hd => ih4 hd hE) h5 h6 h7 h8
      (ih5 hE) (ih6 hE) (fun hd => ih7 hd hE) (fun hd => ih8 hd hE)
  | congBodyPi _ ih => intro _ hE; exact .congBodyPi (ih hE)
  | domLam _ ih => intro _ hE; exact .domLam (ih hE)
  | domPi _ ih => intro _ hE; exact .domPi (ih hE)
  | domLamType => intro _ _; exact .domLamType
  | constType h1 h2 h3 _ ih => intro _ hE; exact .constType h1 h2 h3 (ih hE)
  | headRigid => intro _ _; exact .headRigid
  | headLoc => intro _ _; exact .headLoc
  | headConst h1 h2 h3 _ ih => intro _ hE; exact .headConst h1 h2 h3 (ih hE)
  | headProj _ _ ih1 ih2 => intro _ hE; exact .headProj (ih1 hE) (ih2 hE)
  | inferBound h1 h2 _ ih => intro _ hE; exact .inferBound h1 h2 (ih hE)
  | inferFree h1 h2 h3 => intro _ hE; exact .inferFree h1 (hE _ _ h2) h3
  | inferSort h1 h2 h3 => intro _ _; exact .inferSort h1 h2 h3
  | inferConst h1 h2 h3 h4 h5 _ ih => intro _ hE; exact .inferConst h1 h2 h3 h4 h5 (ih hE)
  | inferNat h1 h2 h3 => intro _ _; exact .inferNat h1 h2 h3
  | inferStr h1 _ ih => intro _ hE; exact .inferStr h1 (ih hE)
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 => intro _ hE; exact .appIOUses h1 (ih1 hE) (ih2 hE) h4 (ih3 hE) (ih4 hE)
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 => intro _ hE; exact .appIOAvoids h1 (ih1 hE) (ih2 hE) h4 h5 (ih3 hE)
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hE; exact .appFullUses h1 (ih1 hE) (ih2 hE) h4 (ih3 hE) (ih4 hE) (fun hd => ih5 hd hE) (fun hd => ih6 hd hE) (ih7 hE) (ih8 hE)
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro _ hE; exact .appFullAvoids h1 (ih1 hE) (ih2 hE) h4 (ih3 hE) (ih4 hE) (fun hd => ih5 hd hE) (fun hd => ih6 hd hE) h9 (ih7 hE)
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro _ hE; exact .appFullLamClosed h1 h2 (ih1 hE) (ih2 hE) (ih3 hE) h6 h7 (ih4 hE) (ih5 hE) (fun hd => ih6 hd hE) (fun hd => ih7 hd hE) h12
  | inferAgree h1 h2 _ ih => intro _ hE; exact .inferAgree h1 h2 (ih hE)
  | lamIO h1 _ h3 h4 ih => intro _ hE; exact .lamIO h1 (ih hE) h3 h4
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    intro _ hE; exact .lamFull h1 (ih1 hE) (ih2 hE) (ih3 hE) h5 h6 (ih4 hE) h8 h9
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hE; exact .inferPi h1 (ih1 hE) (ih2 hE) (ih3 hE) h5 h6 (ih4 hE) (ih5 hE)
  | letIO h1 _ _ ih1 ih2 => intro _ hE; exact .letIO h1 (ih1 hE) (ih2 hE)
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hE; exact .letFull h1 (ih1 hE) (ih2 hE) (ih3 hE) (ih4 hE) (fun hd => ih5 hd hE) (fun hd => ih6 hd hE) (ih7 hE) (ih8 hE)
  | inferProj h1 _ _ _ ih1 ih2 ih3 => intro _ hE; exact .inferProj h1 (ih1 hE) (ih2 hE) (ih3 hE)
  | ioOfFull _ ih => intro _ hE; exact .ioOfFull (ih hE)
  | vSortIO => intro _ _; exact .vSortIO
  | vSortFull h1 => intro _ _; exact .vSortFull h1
  | vNat h1 h2 => intro _ _; exact .vNat h1 h2
  | vStr _ ih => intro _ hE; exact .vStr (ih hE)
  | vLamIO _ ih => intro _ hE; exact .vLamIO (ih hE)
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 => intro _ hE; exact .vLamFull (ih1 hE) (ih2 hE) (ih3 hE) h4 h5 (ih4 hE)
  | vPiIO h1 _ ih => intro _ hE; exact .vPiIO h1 (ih hE)
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 => intro _ hE; exact .vPiFull (ih1 hE) (ih2 hE) (ih3 hE) h4 h5 (ih4 hE) (ih5 hE)
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 => intro _ hE; exact .vLamTypeFull (ih1 hE) (ih2 hE) h3 h4 (ih3 hE) (ih4 hE) (ih5 hE)
  | vNeutral _ _ ih1 ih2 => intro _ hE; exact .vNeutral (ih1 hE) (ih2 hE)
  | vtypeVariant h1 _ ih => intro _ hE; exact .vtypeVariant h1 (ih hE)
  | vtypeIOOfFull _ ih => intro _ hE; exact .vtypeIOOfFull (ih hE)
  | spineNil => intro _ _; exact .spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 => intro _ hE; exact .spineAppIO (ih1 hE) h2 (ih2 hE) (ih3 hE)
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro _ hE; exact .spineAppFull (ih1 hE) h2 (ih2 hE) (ih3 hE) (fun hd => ih4 hd hE) (fun hd => ih5 hd hE) (ih6 hE) (ih7 hE)
  | instPi _ ih => intro _ hE; exact .instPi (ih hE)
  | instLamType _ ih => intro _ hE; exact .instLamType (ih hE)
  | levelSort _ ih => intro _ hE; exact .levelSort (ih hE)
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro _ hE; exact .levelPi (ih1 hE) h2 (ih2 hE) (ih3 hE) h5 h6 (ih4 hE) (ih5 hE)
  | levelNeutral _ _ _ ih1 ih2 ih3 => intro _ hE; exact .levelNeutral (ih1 hE) (ih2 hE) (ih3 hE)
  | propSort _ ih => intro _ hE; exact .propSort (ih hE)
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 => intro _ hE; exact .propPi (ih1 hE) h2 (ih2 hE) h4 h5 (ih3 hE) (ih4 hE)
  | propYes _ _ _ h4 ih1 ih2 ih3 => intro _ hE; exact .propYes (ih1 hE) (ih2 hE) (ih3 hE) h4
  | propNo _ _ _ h4 ih1 ih2 ih3 => intro _ hE; exact .propNo (ih1 hE) (ih2 hE) (ih3 hE) h4
  | propGuardSkip => intro _ _; exact .propGuardSkip
  | propGuardCheck _ ih => intro _ hE; exact .propGuardCheck (ih hE)
  | projPropIO => intro _ _; exact .projPropIO
  | projPropDeclared h1 => intro _ _; exact .projPropDeclared h1
  | projPropCheck h1 _ ih => intro _ hE; exact .projPropCheck h1 (ih hE)
  | projType _ h2 hs h3 h4 h5 _ _ _ _ _ h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    intro _ hE; exact .projType (ih1 hE) h2 hs h3 h4 h5 (ih2 hE) (ih3 hE) (ih4 hE) (ih5 hE) (ih6 hE) h11 (ih7 hE) (ih8 hE)
  | projFieldsDone => intro _ _; exact .projFieldsDone
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro _ hE; exact .projFieldsUses h1 (ih1 hE) h3 (fun hp => ih2 hp hE) (fun hp => ih3 hp hE) (ih4 hE) (ih5 hE) (ih6 hE)
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 => intro _ hE; exact .projFieldsAvoids h1 (ih1 hE) h3 h4 (ih2 hE) (ih3 hE)
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    intro _ hE; exact .checkValueBase (ih1 hE) (ih2 hE) (fun hd => ih3 hd hE) (fun hd => ih4 hd hE)
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 => intro _ hE; exact .checkValueLamSame h1 h2 (ih1 hE) h4 h5 (ih2 hE)
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro _ hE; exact .checkValueLamDiff h1 h2 h3 (ih1 hE) (ih2 hE) (ih3 hE) (ih4 hE) (fun hd => ih5 hd hE) (fun hd => ih6 hd hE) h10 h11 (ih7 hE)

/-- Every universe level appearing in `e` is semantically constant (`Lvl.AllowedIn []`) and
syntactically closed (`W.LevelUsesOnly j []`, matching `!meta.polymorphic`). -/
inductive TermMonomorphic (W : World) : Std.U32 → Prop where
  | bound {e i} : W.node e = some (.Bound i) → TermMonomorphic W e
  | sort {e j u} : W.node e = some (.«Sort» j) → W.level j = some u →
      Lvl.AllowedIn List.nil u → W.LevelUsesOnly j List.nil → TermMonomorphic W e
  | const {e n us ls} : W.node e = some (.Const n us) → W.args us = some ls →
      (∀ u ∈ ls, Lvl.AllowedIn List.nil u) →
      (∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j List.nil) →
      TermMonomorphic W e
  | nat {e k} : W.node e = some (.Nat k) → TermMonomorphic W e
  | str {e s} : W.node e = some (.Str s) → TermMonomorphic W e
  | app {e f a} : W.node e = some (.App f a) → TermMonomorphic W f → TermMonomorphic W a →
      TermMonomorphic W e
  | lam {e d b} : W.node e = some (.Lam d b) → TermMonomorphic W d → TermMonomorphic W b →
      TermMonomorphic W e
  | pi {e d b} : W.node e = some (.Pi d b) → TermMonomorphic W d → TermMonomorphic W b →
      TermMonomorphic W e
  | letE {e t v b} : W.node e = some (.Let t v b) → TermMonomorphic W t →
      TermMonomorphic W v → TermMonomorphic W b → TermMonomorphic W e
  | proj {e n i s} : W.node e = some (.Proj n i s) → TermMonomorphic W s → TermMonomorphic W e

end Layered.Nbe
