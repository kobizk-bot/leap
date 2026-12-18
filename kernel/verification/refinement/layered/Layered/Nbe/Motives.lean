import Layered.Nbe.CTermNames
import LeapRefinement.EndStatement.Syntax
import Metalean.Typing.Defs
import Metalean.Checker.Value.Val
import Layered.Nbe.CellViews
import SessionTheory.Rows
import SessionTheory.CtxEquiv

/-!
# Layered Soundness Motives for `Derives`

Defines the agreeing-world static-footprint soundness motives for `Layered.Nbe.Derives`,
targeting `Metalean.Typing.Defs` (`Defeq`, `CtxWF`, `EnvWF`) and `Metalean.Checker.Value`
(`applySpine`, `EnvTyped`, `canonicalProjTerm`, `GenericProjOK`).

Every motive satisfies five invariants:
1. **Universal agreeing-world quantifier (`WorldAgreesC`)**: every motive quantifies over
   every well-formed `LogicalWorld` `L` that resolves safe non-partial rows of `CFootprint`
   to readings of `W`'s rows, allows out-of-footprint and unsafe/partial rows to stay unbound,
   binds each of the 120 fixed spellings iff `g`'s row is safe and non-partial (unbound
   otherwise), and agrees with `W` on frozen term/level arenas.
2. **Footprint / read-set / closed-output conjuncts**: `CFootprint`, `Form.inputNames`,
   `Form.outputNames`, standalone `FootprintClosedProp` and `ScopeIndependentInferProp`, plus
   output-footprint closure in every value-producing motive.
3. **Depth `d`, combined rigid/local assignment `ρ : VarMap L.ζ L.ps.length n`, structural
   `Below d`, and frame invariance**: `RigidDomBelow`, `extendRigid`, `restrictRigid`, `RepC`,
   `RepCFrameProp`, and `RepCWkProp`.
4. **Scope, stamps, and open checker locals (`Δ.params`, `Δ.unsafe_`, `Δ.partial_`, `Δ.locals`)**:
   - `MotiveInferFull` (and `MotiveVTypeFull`, `MotiveCheckValue`) carries both:
     (a) the unconditional `.full` clause (`Δ.unsafe_ = false → L.ps = Δ.params → L.unsafe_ = false`,
         assuming NO typing or `ExprDenotes` on `e`, and NOT assuming `e`'s constants are safe
         in `L`), and
     (b) the conditional `.io` clause on already-typed inputs in ANY agreeing `L` (so rescoped
         premises in `ioOfFull`, `structEta`, `bodiesTyped`, `convEta`, `ctorProjChecked`,
         `checkFamily`, `quotFamily` never need `ps = Δ.params`).
   - `MotiveEval`, `MotiveApply`, `MotiveWhnf`, `MotiveStep`, `MotiveConv`, `MotiveVTypeIO`
     explicitly state which inputs are assumed typed in `L`.
   - `LocalsPartialOK` / `LocalsOK` embed open checker locals (`Δ.locals`, both value-less
     binder locals mapped to `.var x` and let-bound locals mapped to their expression reading
     `v'.subst sub`, with conversion-tolerant typing `L.E[Γ] ⊢ e : T` for `RepC W L Γ ρ l.ty T`),
     covering closed declaration checking (`NoLocals Δ`), `inductive.rs` / `quotient.rs` telescopes,
     and `parse/query.rs` let-bound locals.
5. **Exact `Metalean` / `Metalean.Checker.Value` targets**: `L.E[Γ] ⊢ e : T`,
   `L.E[Γ] ⊢ e₁ ≡ e₂ : T`, `L.E[Γ] ⊢ ok`, `Metalean.Checker.Value.EnvTyped`,
   `Metalean.Checker.Value.applySpine`, `ExprDenotes`, `denoteCoord`, `litN`, `litS`,
   `canonicalProjTerm`, `StageOwnerOK`, `GenericProjOK`.

All 177 rules of `Layered.Nbe.Derives` are proved sound against these motives in
`Layered.Nbe.Sound.DerivesSound` (`derives_sound`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes fixedSpellings)
open Leap.SessionTheory (CtxEquiv SubstEquiv)

namespace Layered.Nbe

/-! ### 1. Logical World, Generation Context, and Static Footprint (`CFootprint`) -/

/-- A well-formed logical world `L`: logical environment `E`
with `EnvWF E`, full head rules (`K = .all`), `PUnit` seed prefix `pre`, binding table `B`,
frozen term/source-level arenas, ambient duplicate-free universe parameters `ps`, and job
safety flags `(unsafe_, partial_)`. -/
structure LogicalWorld where
  ζ : Sigs
  E : Env ζ
  hE : EnvWF E
  pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as
  B : BindingTable E pre
  nodes : Nat → Option expr_ast.Node
  srcLevels : Nat → Option level_ast.Univ
  ps : List Std.U32
  hnodup : ps.Nodup
  unsafe_ : Bool
  partial_ : Bool

/-- Captured synthetic context generation `g` mapping the 120 fixed spellings of
`Leap.EndStatement.fixedSpellings` to physical declaration name IDs (`synthetic.rs:76-101`). -/
structure GenContextC where
  resolve : Lean.Name → Option Std.U32
  domainOnly : ∀ sp, sp ∉ fixedSpellings → resolve sp = none
  injective : ∀ sp₁ sp₂ n, resolve sp₁ = some n → resolve sp₂ = some n → sp₁ = sp₂

/-- Name `n` is the physical target of at least one fixed spelling in generation `g`. -/
def GenContextC.Resolved (g : GenContextC) (n : Std.U32) : Prop :=
  ∃ sp ∈ fixedSpellings, g.resolve sp = some n

/-- The 14 `W.known` builtin slots match `g`'s fixed-spelling resolution. -/
structure GenKnownMatch (W : World) (g : GenContextC) : Prop where
  nat : W.known.nat = g.resolve `Nat
  nat_zero : W.known.nat_zero = g.resolve `Nat.zero
  nat_succ : W.known.nat_succ = g.resolve `Nat.succ
  string : W.known.string = g.resolve `String
  string_of_list : W.known.string_of_list = g.resolve `String.ofList
  char_ : W.known.char_ = g.resolve `Char
  char_of_nat : W.known.char_of_nat = g.resolve `Char.ofNat
  list : W.known.list = g.resolve `List
  list_nil : W.known.list_nil = g.resolve `List.nil
  list_cons : W.known.list_cons = g.resolve `List.cons
  bool_true : W.known.bool_true = g.resolve `Bool.true
  bool_false : W.known.bool_false = g.resolve `Bool.false
  eager_reduce : W.known.eager_reduce = g.resolve `eagerReduce
  and_ : W.known.and = g.resolve `And

mutual
  /-- Declaration names reachable from a `CHead`. -/
  inductive CHeadNames (node : Std.U32 → Option expr_ast.Node) : CHead → Std.U32 → Prop where
    | rigid {lvl ty c} : CValNames node ty c → CHeadNames node (.rigid lvl ty) c
    | locTy {id idx ty val c} : CValNames node ty c → CHeadNames node (.loc id idx ty val) c
    | locVal {id idx ty e c} : CTermNames node e c → CHeadNames node (.loc id idx ty (some e)) c
    | const {n us cls} : CHeadNames node (.const n us cls) n
    | projOwner {owner field recv} : CHeadNames node (.proj owner field recv) owner
    | projRecv {owner field recv c} : CValNames node recv c →
        CHeadNames node (.proj owner field recv) c

  /-- Declaration names reachable from a `CVal` (`sort`, `nat`, `str`, `unused`, and levels
  contribute no names). -/
  inductive CValNames (node : Std.U32 → Option expr_ast.Node) : CVal → Std.U32 → Prop where
    | neuHead {h sp c} : CHeadNames node h c → CValNames node (.neutral h sp) c
    | neuSpine {h sp a c} : a ∈ sp → CValNames node a c → CValNames node (.neutral h sp) c
    | lamDom {d σ b c} : CTermNames node d c → CValNames node (.lam d σ b) c
    | lamBody {d σ b c} : CTermNames node b c → CValNames node (.lam d σ b) c
    | lamEnv {d σ b c} : CEnvNames node σ c → CValNames node (.lam d σ b) c
    | piDom {d σ b c} : CTermNames node d c → CValNames node (.pi d σ b) c
    | piBody {d σ b c} : CTermNames node b c → CValNames node (.pi d σ b) c
    | piEnv {d σ b c} : CEnvNames node σ c → CValNames node (.pi d σ b) c
    | lamTypeDom {d σ b c} : CValNames node d c → CValNames node (.lamType d σ b) c
    | lamTypeBody {d σ b c} : CTermNames node b c → CValNames node (.lamType d σ b) c
    | lamTypeEnv {d σ b c} : CEnvNames node σ c → CValNames node (.lamType d σ b) c

  /-- Declaration names reachable from a `CEnv` (universe substitutions contribute no names). -/
  inductive CEnvNames (node : Std.U32 → Option expr_ast.Node) : CEnv → Std.U32 → Prop where
    | cell {s cs a c} : some a ∈ cs → CValNames node a c → CEnvNames node (.mk s cs) c
end

/-- Declaration names reachable from a list of `CVal`s. -/
def CValListNames (node : Std.U32 → Option expr_ast.Node) (vs : List CVal) (c : Std.U32) : Prop :=
  ∃ v ∈ vs, CValNames node v c

/-- Declaration names reachable from the local-context entries of `Δ`. -/
def CCtxNames (node : Std.U32 → Option expr_ast.Node) (Δ : Ctx) (c : Std.U32) : Prop :=
  ∃ i l, Δ.locals i = some l ∧
    (CValNames node l.ty c ∨ ∃ e, l.value = some e ∧ CTermNames node e c)

/-- Static footprint `foot(K)`: least set containing the
input key names `K` and `g`'s resolved fixed spellings, closed under `CRowEdge`. -/
inductive CFootprint (W : World) (g : GenContextC) (K : Std.U32 → Prop) : Std.U32 → Prop where
  | ofKey {n} : K n → CFootprint W g K n
  | ofSpelling {n} : g.Resolved n → CFootprint W g K n
  | step {n m} : CFootprint W g K n → CRowEdge W n m → CFootprint W g K m

/-- Input declaration names of every `Form` (including `CCtxNames W.node Δ`). -/
def Form.inputNames (W : World) (Δ : Ctx) (f : Form) (c : Std.U32) : Prop :=
  CCtxNames W.node Δ c ∨
  match f with
  | .eval σ e _ => CEnvNames W.node σ c ∨ CTermNames W.node e c
  | .apply fn a _ => CValNames W.node fn c ∨ CValNames W.node a c
  | .applySpine fn args _ => CValNames W.node fn c ∨ CValListNames W.node args c
  | .project s n _ _ => CValNames W.node s c ∨ c = n
  | .strList _ _ _ => False
  | .strCtor s _ => CValNames W.node s c
  | .stringType _ s _ => CValNames W.node s c
  | .asNat v _ => CValNames W.node v c
  | .whnf v _ => CValNames W.node v c
  | .step v _ => CValNames W.node v c
  | .iotaK _ induct _ m _ => c = induct ∨ CValNames W.node m c
  | .iotaEta induct m _ => c = induct ∨ CValNames W.node m c
  | .iotaLit m _ => CValNames W.node m c
  | .iotaCheck _ _ n _ pre m => c = n ∨ CValListNames W.node pre c ∨ CValNames W.node m c
  | .quotCheck n _ pre m => c = n ∨ CValListNames W.node pre c ∨ CValNames W.node m c
  | .kCtor induct _ m _ => c = induct ∨ CValNames W.node m c
  | .structEta induct m _ => c = induct ∨ CValNames W.node m c
  | .etaProp ty induct _ targs _ =>
      CValNames W.node ty c ∨ c = induct ∨ CValListNames W.node targs c
  | .etaFields m induct _ _ acc _ =>
      CValNames W.node m c ∨ c = induct ∨ CValNames W.node acc c
  | .proofOnly induct _ targs => c = induct ∨ CValListNames W.node targs c
  | .fieldsProofs T => CValNames W.node T c
  | .instMany T args _ => CValNames W.node T c ∨ CValListNames W.node args c
  | .majorPremise n _ pre _ => c = n ∨ CValListNames W.node pre c
  | .sameFamily actual expected => CValNames W.node actual c ∨ CValNames W.node expected c
  | .convArgs xs ys => CValListNames W.node xs c ∨ CValListNames W.node ys c
  | .conv x y => CValNames W.node x c ∨ CValNames W.node y c
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ _ dx =>
      CTermNames W.node d₁ c ∨ CEnvNames W.node σ₁ c ∨ CTermNames W.node b₁ c ∨
      CTermNames W.node d₂ c ∨ CEnvNames W.node σ₂ c ∨ CTermNames W.node b₂ c ∨
      CValNames W.node dx c
  | .cong x y => CValNames W.node x c ∨ CValNames W.node y c
  | .congBody x y => CValNames W.node x c ∨ CValNames W.node y c
  | .congArgs xs ys => CValListNames W.node xs c ∨ CValListNames W.node ys c
  | .spines h xs ys => CHeadNames W.node h c ∨ CValListNames W.node xs c ∨ CValListNames W.node ys c
  | .sigArg n _ => c = n
  | .teleArg T _ _ => CValNames W.node T c
  | .etaConv x y => CValNames W.node x c ∨ CValNames W.node y c
  | .etaConvFields x induct _ args =>
      CValNames W.node x c ∨ c = induct ∨ CValListNames W.node args c
  | .etaConvUnder x y t => CValNames W.node x c ∨ CValNames W.node y c ∨ CValNames W.node t c
  | .dom v _ => CValNames W.node v c
  | .constType n _ _ => c = n
  | .headTy _ h _ => CHeadNames W.node h c
  | .infer _ σ e _ => CEnvNames W.node σ c ∨ CTermNames W.node e c
  | .vtype _ v _ => CValNames W.node v c
  | .inst p a _ => CValNames W.node p c ∨ CValNames W.node a c
  | .spine _ k T args _ =>
      CValNames W.node k c ∨ CValNames W.node T c ∨ CValListNames W.node args c
  | .level T _ => CValNames W.node T c
  | .isProp T _ => CValNames W.node T c
  | .propGuard _ D => CValNames W.node D c
  | .projProp _ st _ => CValNames W.node st c
  | .projType _ s st n _ _ => CValNames W.node s c ∨ CValNames W.node st c ∨ c = n
  | .projFields s n _ _ _ T _ => CValNames W.node s c ∨ c = n ∨ CValNames W.node T c
  | .checkValue _ σ v t =>
      CEnvNames W.node σ c ∨ CTermNames W.node v c ∨ CTermNames W.node t c

/-- Output declaration names of every `Form` (empty for relation-only judgments). -/
def Form.outputNames (W : World) (f : Form) (c : Std.U32) : Prop :=
  match f with
  | .eval _ _ v => CValNames W.node v c
  | .apply _ _ r => CValNames W.node r c
  | .applySpine _ _ r => CValNames W.node r c
  | .project _ _ _ r => CValNames W.node r c
  | .strList _ _ r => CValNames W.node r c
  | .strCtor _ r => CValNames W.node r c
  | .stringType _ _ τ => CValNames W.node τ c
  | .whnf _ r => CValNames W.node r c
  | .step _ r => CValNames W.node r c
  | .iotaK _ _ _ _ m' => CValNames W.node m' c
  | .iotaEta _ _ m' => CValNames W.node m' c
  | .iotaLit _ m' => CValNames W.node m' c
  | .kCtor _ _ _ k => CValNames W.node k c
  | .structEta _ _ r => CValNames W.node r c
  | .etaFields _ _ _ _ _ r => CValNames W.node r c
  | .instMany _ _ R => CValNames W.node R c
  | .majorPremise _ _ _ D => CValNames W.node D c
  | .dom _ D => CValNames W.node D c
  | .constType _ _ T => CValNames W.node T c
  | .headTy _ _ τ => CValNames W.node τ c
  | .infer _ _ _ τ => CValNames W.node τ c
  | .vtype _ _ τ => CValNames W.node τ c
  | .inst _ _ τ => CValNames W.node τ c
  | .spine _ _ _ _ τ => CValNames W.node τ c
  | .projType _ _ _ _ _ τ => CValNames W.node τ c
  | .projFields _ _ _ _ _ _ R => CValNames W.node R c
  | .asNat .. | .iotaCheck .. | .quotCheck .. | .etaProp .. | .proofOnly .. | .fieldsProofs ..
  | .sameFamily .. | .convArgs .. | .conv .. | .bodiesTyped .. | .cong .. | .congBody ..
  | .congArgs .. | .spines .. | .sigArg .. | .teleArg .. | .etaConv .. | .etaConvFields ..
  | .etaConvUnder .. | .level .. | .isProp .. | .propGuard .. | .projProp .. | .checkValue .. => False

/-! ### 2. Semantic Level Reading, Environment Substitution, and `RepC` -/

/-- Left-to-right spine application `((h a₀) a₁) ...`, matching `CVal.neutral h args`
(in contrast to `Metalean.Checker.Value.applySpine`, which is snoc-order). -/
def applyArgs {ζ : Sigs} {ℓ n : Nat} (h : Expr ζ ℓ n) (args : List (Expr ζ ℓ n)) : Expr ζ ℓ n :=
  args.foldl Expr.app h

/-- Direct semantic evaluation of a frozen source universe AST node in `srcLevels`. -/
inductive RawUnivEval (srcLevels : Nat → Option level_ast.Univ) : Std.U32 → Lvl → Prop where
  | zero {l} : srcLevels l.val = some .Zero → RawUnivEval srcLevels l Lvl.zero
  | param {l p} : srcLevels l.val = some (.Param p) → RawUnivEval srcLevels l (Lvl.param p)
  | succ {l a u} : srcLevels l.val = some (.Succ a) → RawUnivEval srcLevels a u →
      RawUnivEval srcLevels l u.succ
  | max {l a b u v} : srcLevels l.val = some (.Max a b) →
      RawUnivEval srcLevels a u → RawUnivEval srcLevels b v →
      RawUnivEval srcLevels l (u.max v)
  | imax {l a b u v} : srcLevels l.val = some (.IMax a b) →
      RawUnivEval srcLevels a u → RawUnivEval srcLevels b v →
      RawUnivEval srcLevels l (u.imax v)

/-- Physical assignment `φ` matches logical valuation `ν` on the parameter list `ps`. -/
def AssignMatches (ps : List Std.U32) (φ : Assign) (ν : Param ps.length → Nat) : Prop :=
  ∀ i : Param ps.length, φ ps[i] = ν i

/-- Semantic level `u : Lvl` denotes `Metalean.Level ps.length` `lv` under `ps`:
every physical assignment matching `ν` on `ps` evaluates `u` to `lv.eval ν`. -/
def LvlDenotes (ps : List Std.U32) (u : Lvl) (lv : Level ps.length) : Prop :=
  ∀ (ν : Param ps.length → Nat) (φ : Assign), AssignMatches ps φ ν → u φ = lv.eval ν

/-- Environment universe substitution `s : Assign → Assign` denotes `ls : Param ps₀.length → Level ps.length`. -/
def SubstDenotesC (ps₀ ps : List Std.U32) (s : Assign → Assign)
    (ls : Param ps₀.length → Level ps.length) : Prop :=
  ∀ (ν : Param ps.length → Nat) (φ : Assign), AssignMatches ps φ ν →
    AssignMatches ps₀ (s φ) (fun i => (ls i).eval ν)

/-- Extend a partial rigid-variable assignment `β : Nat → Option (Var n)` under a fresh binder
at rigid level `k`: maps `k` to `Fin.last n` and weakens every `lvl ≠ k`. -/
def extendRigid {n : Nat} (β : Nat → Option (Var n)) (k : Nat) : Nat → Option (Var (n + 1)) :=
  fun lvl => if lvl = k then some (Fin.last n) else (β lvl).map Fin.castSucc

/-- Restrict a partial rigid-variable assignment to levels strictly below `k` (for binder entry
when `k < d`, without strengthening typing). -/
def restrictRigid {n : Nat} (β : Nat → Option (Var n)) (k : Nat) : Nat → Option (Var n) :=
  fun lvl => if lvl < k then β lvl else none

/-- Every rigid level assigned by `β` lies strictly below depth `d`. -/
def RigidDomBelow {n : Nat} (β : Nat → Option (Var n)) (d : Nat) : Prop :=
  ∀ lvl, β lvl ≠ none → lvl < d

/-- Combined partial variable assignment into a `Metalean` context `Γ : Ctx ζ ℓ 0 n`:
- `rigid`: bound rigid levels `k ↦ Var n` (from binder entry during NBE);
- `loc`: open checker local indices `i ↦ Expr ζ ℓ n` (from `Engine::locals` / `Free(i)`),
  mapping binder-only locals to `.var x` and let-bound locals to their substituted expression
  reading `v'.subst sub` (mirroring `LocalTele.letSubst`). -/
structure VarMap (ζ : Sigs) (ℓ n : Nat) where
  rigid : Nat → Option (Var n)
  loc : Nat → Option (Expr ζ ℓ n)

def VarMap.empty {ζ : Sigs} {ℓ n : Nat} : VarMap ζ ℓ n :=
  ⟨fun _ => none, fun _ => none⟩

def VarMap.ofRigid {ζ : Sigs} {ℓ n : Nat} (β : Nat → Option (Var n)) : VarMap ζ ℓ n :=
  ⟨β, fun _ => none⟩

def VarMap.wk {ζ : Sigs} {ℓ n : Nat} (ρ : VarMap ζ ℓ n) : VarMap ζ ℓ (n + 1) :=
  ⟨fun lvl => (ρ.rigid lvl).map Fin.castSucc, fun idx => (ρ.loc idx).map Expr.wk⟩

def VarMap.extendRigid {ζ : Sigs} {ℓ n : Nat} (ρ : VarMap ζ ℓ n) (k : Nat) : VarMap ζ ℓ (n + 1) :=
  ⟨Layered.Nbe.extendRigid ρ.rigid k, fun idx => (ρ.loc idx).map Expr.wk⟩

def VarMap.restrictRigid {ζ : Sigs} {ℓ n : Nat} (ρ : VarMap ζ ℓ n) (k : Nat) : VarMap ζ ℓ n :=
  ⟨Layered.Nbe.restrictRigid ρ.rigid k, ρ.loc⟩


def VarMap.extendLoc {ζ : Sigs} {ℓ n : Nat} (ρ : VarMap ζ ℓ n) (idx : Nat) (e : Expr ζ ℓ n) :
    VarMap ζ ℓ n :=
  ⟨ρ.rigid, fun j => if j = idx then some e else ρ.loc j⟩

/-- Soundness of a source free-variable map `φ : Std.U32 → Option (Var k)` against ambient
checker-local map `γ : Nat → Option (Expr ζ ℓ n)` and substitution `sub : Subst ζ ℓ k n`:
every `Free fv` mapped by `φ` denotes the same expression `sub v` that `γ` assigns to `fv.val`.
Holds vacuously when `φ = fun _ => none` (for closed declarations even in open local contexts). -/
def FreeMapSound {ζ : Sigs} {ℓ k n : Nat}
    (γ : Nat → Option (Expr ζ ℓ n)) (φ : Std.U32 → Option (Var k)) (sub : Subst ζ ℓ k n) : Prop :=
  ∀ (fv : Std.U32) (v : Var k), φ fv = some v → γ fv.val = some (sub v)

/-- Bidirectional agreement of `φ` with `γ` and `sub` (for unconditional `.full` checking in
an open local context): `FreeMapSound` plus completeness for every `fv` in `γ`. -/
def FreeMapAgrees {ζ : Sigs} {ℓ k n : Nat}
    (γ : Nat → Option (Expr ζ ℓ n)) (φ : Std.U32 → Option (Var k)) (sub : Subst ζ ℓ k n) : Prop :=
  FreeMapSound γ φ sub ∧
  ∀ (fv : Std.U32) (e : Expr ζ ℓ n), γ fv.val = some e → ∃ v : Var k, φ fv = some v ∧ sub v = e

/-- Public field `j` is syntactically mentioned by some later public field `k > j` in
`dec.srcFields (.inl sSort) c`. -/
def SrcFieldUsed {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (dec : IndBlockDecor E η) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (j : Nat) : Prop :=
  ∃ (k : Nat) (_hk : k < ι.allCtorArity (.inl sSort) c) (_hjk : j < k),
    ((dec.srcFields (.inl sSort) c).entry (p := ι.nparams + k) (by omega) (by omega)).mentions
      ⟨ι.nparams + j, by omega⟩ = true

/-- Telescope projection admissibility (`M6`): every earlier public field `j < field`
syntactically mentioned by a later field in `dec.srcFields (.inl sSort) c` admits
`GenericProjOK`. Automatic for all non-`Prop` structures via M3; established by `projType .full`
for `Prop` structures. Purely Metalean (independent of `W`, `Γ`, `β`). -/
def PropProjTelescopeOK {ζ : Sigs} (E : Env ζ) {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {ι : IndSig} (η : Head ζ (.inductive ι)) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (hi : IsEmpty (Fin (ι.nindices sSort))) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (dec : IndBlockDecor E η) (field : Nat) : Prop :=
  ∀ (j : Nat) (_hjf : j < field) (hjt : j < ι.allCtorArity (.inl sSort) c),
    SrcFieldUsed dec sSort c j →
    ∃ v_j : Level ℓ,
      Metalean.Checker.Value.GenericProjOK E η (Head.here.map pre.sigs) sSort c hi ls v_j
        (splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨j, hjt⟩))

/-- Companion to `ExprDenotes` requiring `PropProjTelescopeOK` on every `.Proj` subterm (`M6`),
independent of `Ξ`/`Γ` so it transports freely across weakening, substitution, and level
instantiation. -/
inductive ExprProjTeleOK {ζ : Sigs} (E : Env ζ) {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (nodes : Nat → Option expr_ast.Node) :
    {ℓ n : Nat} → Std.U32 → Expr ζ ℓ n → Prop where
  | bound {ℓ n e idx v} :
      nodes e.val = some (.Bound idx) → ExprProjTeleOK E B nodes e (.var (ℓ := ℓ) (n := n) v)
  | free {ℓ n e fv v} :
      nodes e.val = some (.Free fv) → ExprProjTeleOK E B nodes e (.var (ℓ := ℓ) (n := n) v)
  | sort {ℓ n e l u} :
      nodes e.val = some (.«Sort» l) →
      ExprProjTeleOK E B nodes e (.sort (ζ := ζ) (ℓ := ℓ) (n := n) u)
  | const {ℓ n e cname us t} :
      nodes e.val = some (.Const cname us) → ExprProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | natLit {ℓ n e k t} :
      nodes e.val = some (.Nat k) → ExprProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | strLit {ℓ n e s t} :
      nodes e.val = some (.Str s) → ExprProjTeleOK E B nodes e (t : Expr ζ ℓ n)
  | app {ℓ n e f a f' a'} :
      nodes e.val = some (.App f a) →
      ExprProjTeleOK E B nodes f f' →
      ExprProjTeleOK E B nodes a a' →
      ExprProjTeleOK E B nodes e (.app (ℓ := ℓ) (n := n) f' a')
  | lam {ℓ n e t b t' b'} :
      nodes e.val = some (.Lam t b) →
      ExprProjTeleOK E B nodes t t' →
      ExprProjTeleOK E B nodes b b' →
      ExprProjTeleOK E B nodes e (.lam (ℓ := ℓ) (n := n) t' b')
  | pi {ℓ n e t b t' b'} :
      nodes e.val = some (.Pi t b) →
      ExprProjTeleOK E B nodes t t' →
      ExprProjTeleOK E B nodes b b' →
      ExprProjTeleOK E B nodes e (.forallE (ℓ := ℓ) (n := n) t' b')
  | letE {ℓ n e t v b t' v' b'} :
      nodes e.val = some (.Let t v b) →
      ExprProjTeleOK E B nodes t t' →
      ExprProjTeleOK E B nodes v v' →
      ExprProjTeleOK E B nodes b b' →
      ExprProjTeleOK E B nodes e (.letE (ℓ := ℓ) (n := n) t' v' b')
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {ℓ n e owner idx s s' occ sSort c hi ls v
      ps_raw fieldIdx dec} :
      nodes e.val = some (.Proj owner idx s) →
      B.resolve owner = some occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some dec → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx.val < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨idx.val, hlt⟩) →
      ExprProjTeleOK E B nodes s s' →
      PropProjTelescopeOK E (pre := pre) η sSort c hi ls dec idx.val →
      ExprProjTeleOK E B nodes e
        (Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs)
          sSort c hi ls v ps_raw fieldIdx (ℓ := ℓ) (n := n) s')

/-- Peel `k` leading `Node.Pi` binders in `nodes` and return the body of the `k`-th binder. -/
inductive PiBodyAt (nodes : Nat → Option expr_ast.Node) : Std.U32 → Nat → Std.U32 → Prop where
  | zero {e d b} : nodes e.val = some (.Pi d b) → PiBodyAt nodes e 0 b
  | succ {e d b k r} : nodes e.val = some (.Pi d b) → PiBodyAt nodes b k r →
      PiBodyAt nodes e (k + 1) r

/-- Pure-`nodes` witness that AST node `e` begins with at least `k` nested `Node.Pi` binders. -/
inductive NodesHasPis (nodes : Nat → Option expr_ast.Node) : Nat → Std.U32 → Prop where
  | zero {e} : NodesHasPis nodes 0 e
  | succ {k e d b} : nodes e.val = some (.Pi d b) → NodesHasPis nodes k b →
      NodesHasPis nodes (k + 1) e

/-- Value `v` begins with at least `k` syntactic `Pi` binders (zero is vacuous; `k + 1` requires
`v = .pi _ _ b` with `NodesHasPis nodes k b`). -/
def ValHasPis (nodes : Nat → Option expr_ast.Node) : Nat → CVal → Prop
  | 0, _ => True
  | k + 1, .pi _ _ b => NodesHasPis nodes k b
  | _ + 1, _ => False

/-- Pure-`nodes` analogue of `Avoids` (world-independent). -/
inductive NodesAvoids (nodes : Nat → Option expr_ast.Node) : Std.U32 → Nat → Prop where
  | bound {e j i} : nodes e.val = some (.Bound j) → j.val ≠ i → NodesAvoids nodes e i
  | free {e x i} : nodes e.val = some (.Free x) → NodesAvoids nodes e i
  | sort {e l i} : nodes e.val = some (.«Sort» l) → NodesAvoids nodes e i
  | const {e n us i} : nodes e.val = some (.Const n us) → NodesAvoids nodes e i
  | nat {e k i} : nodes e.val = some (.Nat k) → NodesAvoids nodes e i
  | str {e s i} : nodes e.val = some (.Str s) → NodesAvoids nodes e i
  | app {e f a i} : nodes e.val = some (.App f a) →
      NodesAvoids nodes f i → NodesAvoids nodes a i → NodesAvoids nodes e i
  | lam {e d b i} : nodes e.val = some (.Lam d b) →
      NodesAvoids nodes d i → NodesAvoids nodes b (i + 1) → NodesAvoids nodes e i
  | pi {e d b i} : nodes e.val = some (.Pi d b) →
      NodesAvoids nodes d i → NodesAvoids nodes b (i + 1) → NodesAvoids nodes e i
  | letE {e t v b i} : nodes e.val = some (.Let t v b) →
      NodesAvoids nodes t i → NodesAvoids nodes v i → NodesAvoids nodes b (i + 1) →
      NodesAvoids nodes e i
  | proj {e n f s i} : nodes e.val = some (.Proj n f s) →
      NodesAvoids nodes s i → NodesAvoids nodes e i

mutual
  /-- Reading of a `CHead` into `Metalean.Expr L.ζ L.ps.length n` in `L.E[Γ]` under combined
  rigid/local assignment `ρ : VarMap L.ζ L.ps.length n`. Notice `CHead.const` ignores `cls`, so `TagVariant`
  preserves `CHeadRep`. -/
  inductive CHeadRep (W : World) (L : LogicalWorld) {n : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n) :
      CHead → Expr L.ζ L.ps.length n → Prop where
    | rigid {lvl ty x} :
        ρ.rigid lvl = some x →
        RepC W L Γ ρ ty (Γ.get x) →
        CHeadRep W L Γ ρ (.rigid lvl ty) (.var x)
    | loc {lid idx ty val e T} :
        ρ.loc idx = some e →
        RepC W L Γ ρ ty T →
        (L.E[Γ] ⊢ e : T) →
        CHeadRep W L Γ ρ (.loc lid idx ty val) e
    | const {cname us cls occ rc ls t} :
        L.B.resolve cname = some occ →
        L.B.coord occ = some rc →
        List.Forall₂ (LvlDenotes L.ps) us ls →
        denoteCoord L.E L.B rc ls = some t →
        CHeadRep W L Γ ρ (.const cname us cls) t.wkClosed
    | proj {ι : IndSig} {η : Head L.ζ (.inductive ι)}
        {owner field recv recv' occ sSort c hi ls v ps_raw fieldIdx dec} :
        L.B.resolve owner = some occ →
        L.B.coord occ = some (.ind η sSort) →
        L.B.indDecor η = some dec →
        (∀ c' : Fin (ι.nctors sSort), c' = c) →
        (hlt : field < ι.allCtorArity (.inl sSort) c) →
        fieldIdx = splitFields ((dec.ctorPerm (.inl sSort) c).toMeta ⟨field, hlt⟩) →
        RepC W L Γ ρ recv recv' →
        (L.E[Γ] ⊢ recv' : .ind η sSort ls ps_raw hi.elim) →
        StageOwnerOK .all η →
        Metalean.Checker.Value.GenericProjOK L.E η (Head.here.map L.pre.sigs) sSort c hi ls v fieldIdx →
        PropProjTelescopeOK L.E (pre := L.pre) η sSort c hi ls dec field →
        CHeadRep W L Γ ρ (.proj owner field recv)
          (Metalean.Checker.Value.canonicalProjTerm L.E η (Head.here.map L.pre.sigs)
            sSort c hi ls v ps_raw fieldIdx recv')

  /-- Reading of a `CVal` into `Metalean.Expr L.ζ L.ps.length n` in `L.E[Γ]` under combined
  rigid/local assignment `ρ : VarMap L.ζ L.ps.length n`, matching `Metalean.Checker.Value.Val.Rep`
  (`Val.lean:450-487`). Pruned cells of `σ` (`none`) are completed into a total
  `Metalean.Checker.Value.EnvTyped` substitution `sub`. -/
  inductive RepC (W : World) (L : LogicalWorld) {n : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n) :
      CVal → Expr L.ζ L.ps.length n → Prop where
    | sort {u lv} :
        LvlDenotes L.ps u lv →
        RepC W L Γ ρ (.sort u) (.sort lv)
    | nat {k t} :
        litN L.E L.B k = some t →
        RepC W L Γ ρ (.nat k) t.wkClosed
    | str {e s t} :
        W.node e = some (.Str s) →
        litS L.E L.B s = some t →
        RepC W L Γ ρ (.str e) t.wkClosed
    | neutral {h args h' args'} :
        CHeadRep W L Γ ρ h h' →
        (hlen : args.length = args'.length) →
        (∀ (i : Nat) (hi : i < args.length),
          RepC W L Γ ρ (args[i]'hi) (args'[i]'(hlen ▸ hi))) →
        RepC W L Γ ρ (.neutral h args) (applyArgs h' args')
    | lam {dom body σ ps₀ hnd₀ k m} {Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m}
        {φ : Std.U32 → Option (Var k)} {ls sub d b}
        (vals : Fin k → CVal) :
        SubstDenotesC ps₀ L.ps σ.subst ls →
        Metalean.Checker.Value.EnvTyped L.E Γ sub →
        FreeMapSound ρ.loc φ sub →
        (∀ j v, σ.cell j = some v → j < k) →
        (∀ i (hi : i < k), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
          σ.cell i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
          RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩)) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ dom d →
        ExprProjTeleOK L.E L.B L.nodes dom d →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ (Ξ.snocVar d)
          (Leap.EndStatement.liftFree φ) body b →
        ExprProjTeleOK L.E L.B L.nodes body b →
        RepC W L Γ ρ (.lam dom σ body) (.lam ((d{ls}).subst sub) ((b{ls}).subst sub.lift))
    | pi {dom body σ ps₀ hnd₀ k m} {Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m}
        {φ : Std.U32 → Option (Var k)} {ls sub d b}
        (vals : Fin k → CVal) :
        SubstDenotesC ps₀ L.ps σ.subst ls →
        Metalean.Checker.Value.EnvTyped L.E Γ sub →
        FreeMapSound ρ.loc φ sub →
        (∀ j v, σ.cell j = some v → j < k) →
        (∀ i (hi : i < k), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
          σ.cell i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), (¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
          RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩)) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ dom d →
        ExprProjTeleOK L.E L.B L.nodes dom d →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ (Ξ.snocVar d)
          (Leap.EndStatement.liftFree φ) body b →
        ExprProjTeleOK L.E L.B L.nodes body b →
        RepC W L Γ ρ (.pi dom σ body) (.forallE ((d{ls}).subst sub) ((b{ls}).subst sub.lift))
    | lamType {dom body σ ps₀ hnd₀ k m'} {Ξ' : Leap.EndStatement.LocalContext L.ζ ps₀.length (k + 1) m'}
        {φ : Std.U32 → Option (Var k)} {ls sub D b B}
        (vals : Fin k → CVal) :
        RepC W L Γ ρ dom D →
        SubstDenotesC ps₀ L.ps σ.subst ls →
        Metalean.Checker.Value.EnvTyped L.E Γ sub →
        FreeMapSound ρ.loc φ sub →
        (∀ j v, σ.cell j = some v → j < k) →
        (∀ i (hi : i < k), ¬ Avoids W body (i + 1) →
          σ.cell i = some (vals ⟨i, hi⟩)) →
        (∀ i (hi : i < k), ¬ Avoids W body (i + 1) →
          RepC W L Γ ρ (vals ⟨i, hi⟩) (sub ⟨k - 1 - i, by omega⟩)) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ'
          (Leap.EndStatement.liftFree φ) body b →
        ExprProjTeleOK L.E L.B L.nodes body b →
        (L.E[Γ.snoc D] ⊢ (b{ls}).subst sub.lift : B) →
        RepC W L Γ ρ (.lamType dom σ body) (.forallE D B)
end

/-- Partial semantic validity of materialized checker locals `Lmap` in `(Γ, ρ)`:
for every materialized local slot `lid ↦ l` whose `Free` index `l.index` is assigned an expression
`e` by `ρ.loc` (`.var x` for binder-only locals, or `v'.subst sub` for let-bound locals), its type
`l.ty` is closed (`Below 0`) and reads as some `T` typing `e` in `L.E[Γ]` (allowing conversion
between `Γ.get x` and `T` for non-normal or duplicate-`lid` types), and if `l` is a let-bound
local (`l.value = some eVal`), `eVal` has no loose bound variables and reads as a term `v'`
definitionally equal to `e` at some type `T_v`. Vacuously true when `ρ.loc = fun _ => none`. -/
def LocalsPartialOK (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Lmap : Nat → Option LocalCode) : Prop :=
  ∀ lid l e, Lmap lid = some l → ρ.loc l.index = some e →
    l.ty.Below 0 ∧
    (∃ T, RepC W L Γ ρ l.ty T ∧ (L.E[Γ] ⊢ e : T)) ∧
    ∀ eVal, l.value = some eVal →
      (∀ j, Avoids W eVal j) ∧
      ∃ (k m : Nat) (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k m)
        (φ : Std.U32 → Option (Var k)) (sub : Subst L.ζ L.ps.length k n)
        (v' : Expr L.ζ L.ps.length k) (T : Expr L.ζ L.ps.length n),
        Metalean.Checker.Value.EnvTyped L.E Γ sub ∧
        FreeMapSound ρ.loc φ sub ∧
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ eVal v' ∧
        ExprProjTeleOK L.E L.B L.nodes eVal v' ∧
        (L.E[Γ] ⊢ e ≡ v'.subst sub : T)

/-- Full semantic validity of materialized checker locals `Lmap` in `(Γ, ρ)`:
every materialized slot `lid ↦ l` is assigned an expression in `ρ.loc`, plus `LocalsPartialOK`. -/
def LocalsOK (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (Lmap : Nat → Option LocalCode) : Prop :=
  (∀ lid l, Lmap lid = some l → ∃ e, ρ.loc l.index = some e) ∧
  LocalsPartialOK W L Γ ρ Lmap

/-- Support-relative reading of a captured environment `σ : CEnv` into a total `EnvTyped`
substitution `sub : Subst L.ζ L.ps.length k n` with universe instantiation `ls` from `ps₀`. -/
def CEnvRepOn (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (σ : CEnv) (ps₀ : List Std.U32) (_hnd₀ : ps₀.Nodup) (k : Nat)
    (ls : Param ps₀.length → Level L.ps.length) (sub : Subst L.ζ L.ps.length k n)
    (support : Nat → Prop) : Prop :=
  SubstDenotesC ps₀ L.ps σ.subst ls ∧
  Metalean.Checker.Value.EnvTyped L.E Γ sub ∧
  (∀ j v, σ.cell j = some v → j < k) ∧
  ∀ i (hi : i < k), support i →
    ∃ v, σ.cell i = some v ∧ RepC W L Γ ρ v (sub ⟨k - 1 - i, by omega⟩)

mutual
  /-- Scopedness of a `CHead` in `(W, L, Γ, ρ)` WITHOUT assuming typing or constant resolution:
  - every `.rigid lvl ty` is assigned by `ρ.rigid` with `RepC W L Γ ρ ty (Γ.get x)`;
  - every `.loc lid idx ty val` is assigned an expression `e` by `ρ.loc` with `RepC W L Γ ρ ty T`
    and `L.E[Γ] ⊢ e : T`;
  - every `.const` has each universe level denotable in `L.ps` (ruling out non-monotone `Lvl`s),
    without assuming `L.B.resolve cname = some occ`;
  - every `.proj` has a `ValScoped` receiver (without assuming `owner` resolves or `GenericProjOK`). -/
  inductive HeadScoped (W : World) (L : LogicalWorld) {n : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n) :
      CHead → Prop where
    | rigid {lvl ty x} :
        ρ.rigid lvl = some x →
        RepC W L Γ ρ ty (Γ.get x) →
        HeadScoped W L Γ ρ (.rigid lvl ty)
    | loc {lid idx ty val e T} :
        ρ.loc idx = some e →
        RepC W L Γ ρ ty T →
        (L.E[Γ] ⊢ e : T) →
        HeadScoped W L Γ ρ (.loc lid idx ty val)
    | const {cname us cls} :
        (∀ u ∈ us, ∃ lv : Level L.ps.length, LvlDenotes L.ps u lv) →
        HeadScoped W L Γ ρ (.const cname us cls)
    | proj {owner field recv} :
        ValScoped W L Γ ρ recv →
        HeadScoped W L Γ ρ (.proj owner field recv)

  /-- Scopedness of a `CVal` in `(W, L, Γ, ρ)` WITHOUT assuming the value or its body syntax is
  typed:
  - every `.sort u` has `u` denotable as a `Metalean.Level L.ps.length`;
  - every `.neutral h args` has `HeadScoped h` and every argument `ValScoped`;
  - every closure `.lam`/`.pi`/`.lamType` has `σ.subst = id`, `FreeMapAgrees`, and `CEnvRepOn`
    (matching `MotiveInferFull`), without assuming its domain or body term is typed or denotes. -/
  inductive ValScoped (W : World) (L : LogicalWorld) {n : Nat}
      (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n) :
      CVal → Prop where
    | sort {u} :
        (∃ lv : Level L.ps.length, LvlDenotes L.ps u lv) →
        ValScoped W L Γ ρ (.sort u)
    | nat {k} : ValScoped W L Γ ρ (.nat k)
    | str {e} : ValScoped W L Γ ρ (.str e)
    | unused : ValScoped W L Γ ρ .unused
    | neutral {h args} :
        HeadScoped W L Γ ρ h →
        (∀ (i : Nat) (hi : i < args.length), ValScoped W L Γ ρ (args[i]'hi)) →
        ValScoped W L Γ ρ (.neutral h args)
    | lam {dom σ body k sub} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n}
        {φ : Std.U32 → Option (Var k)} :
        σ.noSubst = true →
        CtxEquiv L.E Ξ.toCtx Γ →
        SubstEquiv L.E Γ sub Ξ.letSubst →
        FreeMapAgrees ρ.loc φ sub →
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub
          (fun i => ¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
        ValScoped W L Γ ρ (.lam dom σ body)
    | pi {dom σ body k sub} {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n}
        {φ : Std.U32 → Option (Var k)} :
        σ.noSubst = true →
        CtxEquiv L.E Ξ.toCtx Γ →
        SubstEquiv L.E Γ sub Ξ.letSubst →
        FreeMapAgrees ρ.loc φ sub →
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub
          (fun i => ¬ Avoids W dom i ∨ ¬ Avoids W body (i + 1)) →
        ValScoped W L Γ ρ (.pi dom σ body)
    | lamType {dom σ body k m' sub D b B} {Ξ' : Leap.EndStatement.LocalContext L.ζ L.ps.length (k + 1) m'}
        {φ : Std.U32 → Option (Var k)} :
        ValScoped W L Γ ρ dom →
        RepC W L Γ ρ dom D →
        (∃ uD, L.E[Γ] ⊢ D : .sort uD) →
        σ.noSubst = true →
        FreeMapAgrees ρ.loc φ sub →
        CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub
          (fun i => ¬ Avoids W body (i + 1)) →
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ'
          (Leap.EndStatement.liftFree φ) body b →
        ExprProjTeleOK L.E L.B L.nodes body b →
        (L.E[Γ.snoc D] ⊢ b.subst sub.lift : B) →
        ValScoped W L Γ ρ (.lamType dom σ body)
end

/-! ### 3. World-Scoped Declaration Premise and Static Agreement (`WorldAgreesC`) -/

/-- Exact reading of a physical row `d : DeclInfo` in `L` at occurrence `occ`:
type, unfoldable safe non-partial definition body, and inductive/constructor/recursor/quotient
coordinate correspondence. Completely `L.ps`-invariant (`M4`). -/
def RowReadsAsC (L : LogicalWorld) (d : DeclInfo) (occ : Occurrence) : Prop :=
  ∃ (rc : RoleCoord (ζ := L.ζ)) (hnd : d.params.Nodup)
    (ty₀ : Expr L.ζ d.params.length 0) (u : Level d.params.length),
    L.B.coord occ = some rc ∧
    ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) d.ty ty₀ ∧
    ExprProjTeleOK L.E L.B L.nodes d.ty ty₀ ∧
    (L.E[.nil] ⊢ ty₀ : .sort u) ∧
    (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
      let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
      ∃ t : Expr L.ζ ℓ 0,
        denoteCoord L.E L.B rc ls = some t ∧ (L.E[.nil] ⊢ t : ty₀{lsFun})) ∧
    (∀ val hints, d.kind = .Definition val hints → d.Safe →
      ∃ v₀ : Expr L.ζ d.params.length 0,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) val v₀ ∧
        ExprProjTeleOK L.E L.B L.nodes val v₀ ∧
        (L.E[.nil] ⊢ v₀ : ty₀) ∧
        ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length)
          (t : Expr L.ζ ℓ 0),
          let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
          denoteCoord L.E L.B rc ls = some t → (L.E[.nil] ⊢ t ≡ v₀{lsFun} : ty₀{lsFun})) ∧
    (∀ np ni ctors rec refl nst all res idx,
      d.kind = .Inductive np ni ctors rec refl nst all res idx →
      ∃ (ι : IndSig) (η : Head L.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
        (dec : IndBlockDecor L.E η),
        rc = .ind η sSort ∧ L.B.indDecor η = some dec ∧
        np.val = ι.nparams ∧ ni.val = ι.nindices sSort ∧
        all.val.length = ι.nsorts ∧
        (∃ hct : ctors.val.length = ι.nctors sSort,
          ∀ (j : Nat) (hj : j < ctors.val.length),
            ∃ occC, L.B.resolve (ctors.val[j]'hj) = some occC ∧
              L.B.coord occC = some (.ctor η sSort ⟨j, hct ▸ hj⟩)) ∧
        (rec = false →
          ι.nnested = 0 ∧
          ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0) ∧
        (∀ (c : Fin (ι.nctors sSort)), Leap.SessionTheory.RowFieldExchange L.E η dec (.inl sSort) c) ∧
        ((L.E.get η).block.level ≠ .zero →
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
            (((L.E.get η).block.ctors s' c).ordinary f).level ≤ (L.E.get η).block.level) ∧
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c).nrecFields),
            ∃ u_r : Level ι.nlevels,
              (L.E[(L.E.get η).block.params ++ ((L.E.get η).block.ctors s' c).ordinaryTele] ⊢
                Metalean.Checker.Value.recFieldBaseType L.E η s' c r : .sort u_r) ∧
              u_r ≤ (L.E.get η).block.level)) ∧
        (∃ (u_res : Lvl) (hEq : ι.nlevels = d.params.length),
          RawUnivEval L.srcLevels res u_res ∧
          LvlDenotes d.params u_res (hEq ▸ (L.E.get η).block.level))) ∧
    (∀ ind np nf, d.kind = .Constructor ind np nf →
      ∃ (ι : IndSig) (η : Head L.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
        (c : Fin (ι.nctors sSort)) (occInd : Occurrence),
        rc = .ctor η sSort c ∧ L.B.resolve ind = some occInd ∧
        L.B.coord occInd = some (.ind η sSort) ∧
        np.val = ι.nparams ∧ nf.val = ι.allCtorArity (.inl sSort) c ∧
        ((L.E.get η).block.level = .zero →
          (∀ c' : Fin (ι.nctors sSort), c' = c) →
          (hi : IsEmpty (Fin (ι.nindices sSort))) →
          ∀ dec, L.B.indDecor η = some dec →
            ∃ (hEq : ι.nlevels = d.params.length),
              Leap.SessionTheory.WrittenCtorTele Layered.Session.index L.E η (Layered.Session.tableT L.B)
                (Layered.Session.nodesV L.nodes) d.ty sSort c hi dec (hEq ▸ ty₀))) ∧
    (∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind →
      ∃ (ι : IndSig) (η : Head L.ζ (.inductive ι)) (sSort : ι.SortIdx)
        (dec : IndBlockDecor L.E η) (occInd : Occurrence)
        (hpsLen : d.params.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)),
        rc = .recr η sSort ∧ L.B.indDecor η = some dec ∧
        L.B.resolve ind = some occInd ∧
        (match sSort with
         | .inl s => L.B.coord occInd = some (.ind η s)
         | .inr a =>
           let aux := (L.E.get η).block.auxSorts a
           L.B.coord occInd = some (.ind aux.head aux.sort)) ∧
        np.val = ι.nparams ∧ ni.val = ι.allNindices sSort ∧
        nm.val = ι.nsorts + ι.nnested ∧
        nmin.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
        (k = true →
          (∀ ν, (L.E.get η).block.level.eval ν = 0) ∧
          ι.nsorts = 1 ∧ ι.nnested = 0 ∧
          ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
            ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0) ∧
        let ls : Fin ι.nlevels → Level d.params.length := fun j =>
          if hop : dec.onlyProp then
            .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          else
            .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        let l : Level d.params.length :=
          if hop : dec.onlyProp then .zero
          else .param ⟨0, by simp [hop] at hpsLen; omega⟩
        ∀ r ∈ rules.val,
          ∃ (c : Fin (ι.allNctors sSort)) (occC : Occurrence)
            (rhs₀ : Expr L.ζ d.params.length 0),
            r.nfields.val = ι.allCtorArity sSort c ∧
            L.B.resolve r.ctor = some occC ∧
            (match sSort, c with
             | .inl s, c => L.B.coord occC = some (.ctor η s c)
             | .inr a, c =>
               let aux := (L.E.get η).block.auxSorts a
               let c_aux := c.cast aux.nctors_eq.symm
               L.B.coord occC = some (.ctor aux.head aux.sort c_aux) ∧
               ∀ dec_aux, L.B.indDecor aux.head = some dec_aux →
                 (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                   ((dec.ctorPerm (.inr a) c).toMeta j).val =
                     ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                       have hj := j.isLt; have h := aux.ctorArity_eq c
                       dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                       omega⟩).val) ∧
                 (dec.srcFields (.inr a) c =
                   (Metalean.Ctx.substN ((L.E.get η).block.auxParams η a Level.param .var)
                     (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                     ((dec_aux.srcFields (.inl aux.sort) c_aux){(L.E.get η).block.auxLevels a Level.param})).castEnd
                     (by
                       have h := aux.ctorArity_eq c
                       dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                       omega))) ∧
            ExprDenotes L.E .all L.B L.nodes L.srcLevels d.params hnd .nil (fun _ => none) r.rhs rhs₀ ∧
            ExprProjTeleOK L.E L.B L.nodes r.rhs rhs₀ ∧
            (L.E[.nil] ⊢ rhs₀ : Leap.EndStatement.publicRuleRedexPiType L.E η ls l dec sSort c) ∧
            (L.E[Leap.EndStatement.publicRuleRedexCtx L.E η ls l dec sSort c] ⊢
              rhs₀.wkClosed.apps (fun v => .var v) ≡
                Leap.EndStatement.publicRuleSaturatedRedex L.E η ls l dec sSort c :
              Leap.EndStatement.publicRuleRedexRet L.E η ls dec sSort c)) ∧
    (∀ q, d.kind = .Quot q →
      ∃ (η : Head L.ζ .quot),
        (q = "type" → rc = .quotTy η) ∧ (q = "ctor" → rc = .quotMk η) ∧
        (q = "lift" → rc = .quotLift η) ∧ (q = "ind" → rc = .quotInd η))

/-- World-scoped declaration premise: every physical row `L`
resolves reads as `W`'s row; nothing is claimed of unresolved rows. -/
def RowDeclSoundC (L : LogicalWorld) (W : World) : Prop :=
  ∀ (n : Std.U32) (d : DeclInfo) (occ : Occurrence),
    W.decl n = some d → L.B.resolve n = some occ → RowReadsAsC L d occ

/-- Static world agreement at key names `K`. Completely invariant under changing `L.ps`,
`L.unsafe_`, and `L.partial_` (`M4`). -/
structure WorldAgreesC (W : World) (g : GenContextC) (K : Std.U32 → Prop) (L : LogicalWorld) : Prop where
  declSound : RowDeclSoundC L W
  resolveSafe : ∀ n occ, L.B.resolve n = some occ → ∃ d, W.decl n = some d ∧ d.Safe
  resolvesSafeFoot : ∀ n d,
    CFootprint W g K n → W.decl n = some d → d.Safe →
    ∃ occ, L.B.resolve n = some occ
  spellingsAgree : ∀ sp ∈ fixedSpellings,
    match g.resolve sp with
    | none => L.B.support sp = none
    | some n =>
      match W.decl n with
      | some d =>
        if d.unsafe_ = false ∧ d.partial_ = false then
          ∃ occ, L.B.resolve n = some occ ∧ L.B.support sp = some occ
        else
          L.B.support sp = none
      | none => L.B.support sp = none
  knownMatch : GenKnownMatch W g
  nodesAgree : ∀ e nd, W.node e = some nd → L.nodes e.val = some nd
  nodesAgreeInv : ∀ e nd, L.nodes e.val = some nd → W.node e = some nd
  ctorCoordKind : ∀ n d occ {ι} (η : Head L.ζ (.inductive ι)) (sSort : Fin ι.nsorts)
    (c : Fin (ι.nctors sSort)),
    W.decl n = some d → L.B.resolve n = some occ → L.B.coord occ = some (.ctor η sSort c) →
    ∃ ind np nf, d.kind = .Constructor ind np nf
  srcLevelsAgree : ∀ l u, W.srcLevel l = some u → L.srcLevels l.val = some u
  levelsAgree : ∀ l u, W.level l = some u → RawUnivEval L.srcLevels l u
  /-- Reserved-name shape guarantee (`builtins.rs:68-77`, `M4`): closed at `ℓ = 0`, covering `Nat`,
  `Nat.zero`, `Nat.succ`, and `Bool`. -/
  reservedBuiltins :
    (∀ n d, g.resolve `Nat = some n → W.decl n = some d → d.Safe →
      ∃ natT : Expr L.ζ 0 0,
        litC L.E L.B `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr L.ζ 0 0,
          litN L.E L.B k = some t ∧ (L.E[.nil] ⊢ t : natT))) ∧
    (∀ n d, g.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
      ∃ t : Expr L.ζ 0 0, litC L.E L.B `Nat.zero List.nil = some t) ∧
    (∀ n d, g.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
      ∃ t : Expr L.ζ 0 0, litC L.E L.B `Nat.succ List.nil = some t) ∧
    (∀ n d, g.resolve `Bool = some n → W.decl n = some d → d.Safe →
      ∃ boolT bt bf : Expr L.ζ 0 0,
        litC L.E L.B `Bool List.nil = some boolT ∧
        litC L.E L.B `Bool.true List.nil = some bt ∧
        litC L.E L.B `Bool.false List.nil = some bf ∧
        (L.E[.nil] ⊢ bt : boolT) ∧ (L.E[.nil] ⊢ bf : boolT))
  /-- Native arithmetic soundness closed at `ℓ = 0, Γ = .nil` (`M4`), so `WorldAgreesC` is
  completely invariant under `L.ps`. -/
  nativeSound : ∀ cname op x y r occ rc,
    W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
    NativeResult W op x y r →
    L.B.resolve cname = some occ →
    L.B.coord occ = some rc →
    ∃ (h' a' b' T r' : Expr L.ζ 0 0),
      denoteCoord L.E L.B rc List.nil = some h' ∧
      litN L.E L.B x = some a' ∧
      litN L.E L.B y = some b' ∧
      (∀ z, r = .nat z → litN L.E L.B z = some r') ∧
      (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
        ∃ bocc brc, L.B.resolve bname = some bocc ∧ L.B.coord bocc = some brc ∧
          denoteCoord L.E L.B brc List.nil = some r') ∧
      (L.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)
  /-- The decorated projection-motive clause at every decorated head: for a `Prop`-level, index-free,
  single-constructor member, the projection motive of each written field is typed at its positional
  field's sort once every earlier written field that a later one mentions has `GenericProjOK`. -/
  propProjMotiveOK : ∀ {ι : IndSig} (η : Head L.ζ (.inductive ι)) (dec : IndBlockDecor L.E η),
    L.B.indDecor η = some dec → Leap.SessionTheory.PropProjMotiveOKForDecor L.E L.pre η dec

/-! ### 4. Pure `Derives` Meta-Statements & Frame-Invariance Statements (Unproved Until Confirmed) -/

/-- Closed-output footprint closure:
every declaration name occurring in any output of a `Derives` judgment lies in `CFootprint`
of its inputs (plus `g`'s resolved fixed spellings). Pure induction on `Derives`, independent
of logical worlds. -/
def FootprintClosedProp (W : World) (g : GenContextC) : Prop :=
  ∀ (Δ : Ctx) (f : Form),
    Derives W Δ f →
    ∀ c, f.outputNames W c → CFootprint W g (f.inputNames W Δ) c

/-- Term contains no `.Free` variable nodes. -/
inductive NoFree (node : Std.U32 → Option expr_ast.Node) : Std.U32 → Prop where
  | bound {e i} : node e = some (.Bound i) → NoFree node e
  | sort {e j} : node e = some (.«Sort» j) → NoFree node e
  | const {e n us} : node e = some (.Const n us) → NoFree node e
  | nat {e k} : node e = some (.Nat k) → NoFree node e
  | str {e s} : node e = some (.Str s) → NoFree node e
  | app {e f a} : node e = some (.App f a) → NoFree node f → NoFree node a → NoFree node e
  | lam {e d b} : node e = some (.Lam d b) → NoFree node d → NoFree node b → NoFree node e
  | pi {e d b} : node e = some (.Pi d b) → NoFree node d → NoFree node b → NoFree node e
  | letE {e t v b} : node e = some (.Let t v b) → NoFree node t → NoFree node v →
      NoFree node b → NoFree node e
  | proj {e n i s} : node e = some (.Proj n i s) → NoFree node s → NoFree node e

/-- Pure `ANY_SCOPE` scope-independence lemma on `Derives`:
a safe full inference of a closed, monomorphic, free-variable-free term transports to any
other checking scope `(ps, sc, u, p)`. (Note: verifying Rust's `infer_stamp` write/hit gates
is a store-contract obligation in `CacheOK`, outside this pure lemma.) -/
def ScopeIndependentInferProp (W : World) : Prop :=
  ∀ (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal)
    (ps : List Std.U32) (sc : Nat) (u p : Bool),
    Δ.unsafe_ = false →
    (∀ i, Avoids W e i) →
    NoFree W.node e →
    TermMonomorphic W e →
    Derives W Δ (.infer .full σ e τ) →
    Derives W (Δ.rescope ps sc u p) (.infer .full σ e τ)

/-- Frame invariance of `RepC`: reading a value `v` with
`v.Below d` depends on `ρ.rigid` only at levels `< d` (with `ρ.loc` fixed). In particular,
restricting `ρ.rigid` to `< k` when `v.Below k` preserves `RepC` without strengthening typing. -/
def RepCFrameProp (W : World) : Prop :=
  ∀ (L : LogicalWorld) (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
    (ρ₁ ρ₂ : VarMap L.ζ L.ps.length n) (v : CVal) (e : Expr L.ζ L.ps.length n),
    v.Below d →
    ρ₁.loc = ρ₂.loc →
    (∀ lvl < d, ρ₁.rigid lvl = ρ₂.rigid lvl) →
    RepC W L Γ ρ₁ v e →
    RepC W L Γ ρ₂ v e

/-- Context weakening of `RepC`: extending `Γ` to `Γ.snoc D` and lifting `ρ` preserves `RepC`. -/
def RepCWkProp (W : World) : Prop :=
  ∀ (L : LogicalWorld) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (D : Expr L.ζ L.ps.length n)
    (ρ : VarMap L.ζ L.ps.length n) (v : CVal) (e : Expr L.ζ L.ps.length n),
    RepC W L Γ ρ v e →
    RepC W L (Γ.snoc D) ρ.wk v e.wk

/-- Declaration-checking scope has no ambient free-variable locals (`Δ.locals = fun _ => none`). -/
def NoLocals (Δ : Ctx) : Prop := ∀ i, Δ.locals i = none

/-! ### 5. The Seven Core Judgment Motives -/

/-- **Core Motive 1 (`eval`):** conditional on typed source term `e` under `CEnvRepOn` of `σ`
in any agreeing logical world `L` (independent of `Δ.params` and `Δ.unsafe_`). -/
def MotiveEval (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (v : CVal) : Prop :=
  (∀ c, CValNames W.node v c → CFootprint W g (Form.inputNames W Δ (.eval σ e v)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.eval σ e v)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (ps₀ : List Std.U32) (hnd₀ : ps₀.Nodup) (k : Nat) {m : Nat}
       (Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m) (φ : Std.U32 → Option (Var k))
       (ls : Param ps₀.length → Level L.ps.length) (sub : Subst L.ζ L.ps.length k n)
       (e' : Expr L.ζ ps₀.length k),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       σ.Below d →
       FreeMapSound ρ.loc φ sub →
       CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W e i) →
       ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ e e' →
       ExprProjTeleOK L.E L.B L.nodes e e' →
       (∃ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T) →
       v.Below d ∧
       ∃ r : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ v r ∧
         ∀ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T → L.E[Γ] ⊢ (e'{ls}).subst sub ≡ r : T)

/-- **Core Motive 2 (`apply`):** conditional on typed application `.app f' a'` in any agreeing `L`. -/
def MotiveApply (W : World) (g : GenContextC) (Δ : Ctx) (f a r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.apply f a r)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.apply f a r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (f' a' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       f.Below d → a.Below d →
       RepC W L Γ ρ f f' →
       RepC W L Γ ρ a a' →
       (∃ T, L.E[Γ] ⊢ .app f' a' : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ .app f' a' : T → L.E[Γ] ⊢ .app f' a' ≡ r' : T)

/-- **Core Motive 3 (`whnf`):** conditional on typed input value `v` in any agreeing `L`. -/
def MotiveWhnf (W : World) (g : GenContextC) (Δ : Ctx) (v r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.whnf v r)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.whnf v r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (e : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       v.Below d →
       RepC W L Γ ρ v e →
       (∃ T, L.E[Γ] ⊢ e : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ r' : T)

/-- **Core Motive 4 (`step`):** single weak-head reduction step, conditional on typed input `v`
in any agreeing `L`. -/
def MotiveStep (W : World) (g : GenContextC) (Δ : Ctx) (v r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.step v r)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.step v r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (e : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       v.Below d →
       RepC W L Γ ρ v e →
       (∃ T, L.E[Γ] ⊢ e : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ r' : T)

/-- **Core Motive 5 (`conv`):** clean two-sided conversion (both operands typed in `L`, matching
`Metalean.Checker.Value.Soundness.FuelSound.conv`; `HalfTypedConstConv`/`NonUnfoldable` dropped
per D2 once `stringFull` checks arity 0 + safety). -/
def MotiveConv (W : World) (g : GenContextC) (Δ : Ctx) (x y : CVal) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.conv x y)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (e₁ e₂ T₁ T₂ : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      x.Below d → y.Below d →
      RepC W L Γ ρ x e₁ →
      RepC W L Γ ρ y e₂ →
      (L.E[Γ] ⊢ e₁ : T₁) →
      (L.E[Γ] ⊢ e₂ : T₂) →
      L.E[Γ] ⊢ e₁ ≡ e₂ : T₁

/-- **Auxiliary Motive (`infer .io`):** conditional on `e` already denoting a typed term in `L`
(regardless of `Δ.params` and `Δ.unsafe_`). -/
def MotiveInferIO (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.infer .io σ e τ)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.infer .io σ e τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (ps₀ : List Std.U32) (hnd₀ : ps₀.Nodup) (k : Nat) {m : Nat}
       (Ξ : Leap.EndStatement.LocalContext L.ζ ps₀.length k m) (φ : Std.U32 → Option (Var k))
       (ls : Param ps₀.length → Level L.ps.length) (sub : Subst L.ζ L.ps.length k n)
       (e' : Expr L.ζ ps₀.length k),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       σ.Below d →
       FreeMapSound ρ.loc φ sub →
       CEnvRepOn W L Γ ρ σ ps₀ hnd₀ k ls sub (fun i => ¬ Avoids W e i) →
       ExprDenotes L.E .all L.B L.nodes L.srcLevels ps₀ hnd₀ Ξ φ e e' →
       ExprProjTeleOK L.E L.B L.nodes e e' →
       (∃ T, L.E[Γ] ⊢ (e'{ls}).subst sub : T) →
       τ.Below d ∧
       ∃ T' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ τ T' ∧ L.E[Γ] ⊢ (e'{ls}).subst sub : T')

/-- **Core Motive 6 (`infer .full`):** conjunction of:
1. the conditional `.io` clause on already-typed inputs in ANY agreeing `L` (ignoring `Δ.params`
   and `Δ.unsafe_`, so rescoped `infer .full` premises in `ioOfFull`, `bodiesTyped`, `convEta`
   close on typed inputs without assuming `ps = L.ps`); and
2. the unconditional `.full` clause (`Δ.unsafe_ = false → L.ps = Δ.params → L.unsafe_ = false`,
   with `σ.subst = id`, `Ξ : LocalTele L.ζ L.ps.length k n` coupled to `(Γ, sub)` via `CtxEquiv`
   and `SubstEquiv`, `FreeMapAgrees ρ.loc φ sub`, and `LocalsOK W L Γ ρ Δ.locals`), producing
   `e'`, `T'`, `ExprDenotes`, `ExprProjTeleOK`, `RepC`, `e'.subst sub : T'`, and alternate-reading
   agreement. -/
def MotiveInferFull (W : World) (g : GenContextC) (Δ : Ctx) (σ : CEnv) (e : Std.U32) (τ : CVal) : Prop :=
  MotiveInferIO W g Δ σ e τ ∧
  (Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.infer .full σ e τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ (d : Nat) {n k : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n) (φ : Std.U32 → Option (Var k))
       (sub : Subst L.ζ L.ps.length k n),
       (L.E[Γ] ⊢ ok) →
       CtxEquiv L.E Ξ.toCtx Γ →
       SubstEquiv L.E Γ sub Ξ.letSubst →
       RigidDomBelow ρ.rigid d →
       LocalsOK W L Γ ρ Δ.locals →
       σ.Below d →
       σ.noSubst = true →
       FreeMapAgrees ρ.loc φ sub →
       CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub (fun i => ¬ Avoids W e i) →
       τ.Below d ∧
       ∃ (e' : Expr L.ζ L.ps.length k) (T' : Expr L.ζ L.ps.length n),
         ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e' ∧
         ExprProjTeleOK L.E L.B L.nodes e e' ∧
         RepC W L Γ ρ τ T' ∧
         (L.E[Γ] ⊢ e'.subst sub : T') ∧
         (∀ e₂ : Expr L.ζ L.ps.length k,
           ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ e e₂ →
           L.E[Γ] ⊢ e'.subst sub ≡ e₂.subst sub : T'))

/-- **Core Motive 7 (`vtype .io`):** conditional value typing on already-typed `v` in any
agreeing `L` (regardless of `Δ.params` and `Δ.unsafe_`). -/
def MotiveVTypeIO (W : World) (g : GenContextC) (Δ : Ctx) (v τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.vtype .io v τ)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.vtype .io v τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (e : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       v.Below d →
       RepC W L Γ ρ v e →
       (∃ T, L.E[Γ] ⊢ e : T) →
       τ.Below d ∧
       ∃ T' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ τ T' ∧ L.E[Γ] ⊢ e : T')

/-! ### 6. Auxiliary Motives Invoked by the Seven Core Judgments and Experiment Rules -/

/-- Auxiliary motive for `vtype .full`: conjunction of `MotiveVTypeIO` (for rescoped callers on
already-typed inputs) and unconditional `.full` value checking on any `ValScoped` input value
 (no typing or constant-resolution assumption on `v`). -/
def MotiveVTypeFull (W : World) (g : GenContextC) (Δ : Ctx) (v τ : CVal) : Prop :=
  MotiveVTypeIO W g Δ v τ ∧
  (Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.vtype .full v τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsOK W L Γ ρ Δ.locals →
       v.Below d →
       ValScoped W L Γ ρ v →
       τ.Below d ∧
       ∃ (e T' : Expr L.ζ L.ps.length n),
         RepC W L Γ ρ v e ∧ RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ e : T'))

/-- Auxiliary motive for `applySpine` (flat spine application in `stepDelta`/`stepIota`/`stepProj`). -/
def MotiveApplySpine (W : World) (g : GenContextC) (Δ : Ctx) (f : CVal) (args : List CVal) (r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.applySpine f args r)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.applySpine f args r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (f' : Expr L.ζ L.ps.length n) (args' : List (Expr L.ζ L.ps.length n)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       f.Below d → (∀ a ∈ args, a.Below d) →
       RepC W L Γ ρ f f' →
       List.Forall₂ (RepC W L Γ ρ) args args' →
       (∃ T, L.E[Γ] ⊢ applyArgs f' args' : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ applyArgs f' args' : T →
           L.E[Γ] ⊢ applyArgs f' args' ≡ r' : T)

/-- Auxiliary motive for `dom` (binder domain extraction). Also carries `MotiveEval` on the
syntactic domain when `v` is a `.lam` or `.pi` closure (used by `vLamFull`/`vPiFull` before
the body has been checked). -/
def MotiveDom (W : World) (g : GenContextC) (Δ : Ctx) (v D : CVal) : Prop :=
  (∀ c, CValNames W.node D c → CFootprint W g (Form.inputNames W Δ (.dom v D)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.dom v D)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (D₀ : Expr L.ζ L.ps.length n) (B₀ : Expr L.ζ L.ps.length (n + 1)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       v.Below d →
       (RepC W L Γ ρ v (.forallE D₀ B₀) ∨ RepC W L Γ ρ v (.lam D₀ B₀)) →
       (∃ u, L.E[Γ] ⊢ D₀ : .sort u) →
       D.Below d ∧
       ∃ D' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ D D' ∧
         ∀ u, L.E[Γ] ⊢ D₀ : .sort u → L.E[Γ] ⊢ D₀ ≡ D' : .sort u) ∧
  (∀ dom σ body, (v = .lam dom σ body ∨ v = .pi dom σ body) → MotiveEval W g Δ σ dom D)

/-- Auxiliary motive for `inst` (codomain instantiation of `.pi` or `.lamType`, including `.unused`
when `PiAvoids W p` — with companion relaxation for uninhabited skipped domains in `.pi`). -/
def MotiveInst (W : World) (g : GenContextC) (Δ : Ctx) (p a τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.inst p a τ)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.inst p a τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (D : Expr L.ζ L.ps.length n) (B : Expr L.ζ L.ps.length (n + 1))
       (u : Level L.ps.length),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       p.Below d → a.Below d →
       RepC W L Γ ρ p (.forallE D B) →
       (L.E[Γ] ⊢ .forallE D B : .sort u) →
       (∀ a' : Expr L.ζ L.ps.length n,
         (L.E[Γ] ⊢ a' : D) →
         (RepC W L Γ ρ a a' ∨ (a = .unused ∧ PiAvoids W p)) →
         τ.Below d ∧
         ∃ R : Expr L.ζ L.ps.length n,
           RepC W L Γ ρ τ R ∧
           ∀ u', L.E[Γ] ⊢ B.subst (Subst.id.extend a') : .sort u' →
             L.E[Γ] ⊢ B.subst (Subst.id.extend a') ≡ R : .sort u') ∧
       (∀ dom σ body, p = .pi dom σ body → PiAvoids W p →
         ∀ (B₀ : Expr L.ζ L.ps.length n) (u' : Level L.ps.length),
           B = B₀.wk → (L.E[Γ] ⊢ B₀ : .sort u') →
           τ.Below d ∧
           ∃ R : Expr L.ζ L.ps.length n,
             RepC W L Γ ρ τ R ∧
             L.E[Γ] ⊢ B₀ ≡ R : .sort u'))

/-- Auxiliary motive for `instMany` (iterated codomain instantiation). -/
def MotiveInstMany (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (args : List CVal) (R : CVal) : Prop :=
  (∀ c, CValNames W.node R c → CFootprint W g (Form.inputNames W Δ (.instMany T args R)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.instMany T args R)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (f' T' : Expr L.ζ L.ps.length n) (args' : List (Expr L.ζ L.ps.length n)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       T.Below d → (∀ a ∈ args, a.Below d) →
       RepC W L Γ ρ T T' →
       List.Forall₂ (RepC W L Γ ρ) args args' →
       (L.E[Γ] ⊢ f' : T') →
       (∃ U, L.E[Γ] ⊢ applyArgs f' args' : U) →
       R.Below d ∧
       ∃ R' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ R R' ∧ L.E[Γ] ⊢ applyArgs f' args' : R')

/-- Auxiliary motive for `isProp` (both `true` and `false` verdicts on typed types in `L`). -/
def MotiveIsProp (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (b : Bool) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.isProp T b)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (T' : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      T.Below d →
      RepC W L Γ ρ T T' →
      (∃ u, L.E[Γ] ⊢ T' : .sort u) →
      if b then (L.E[Γ] ⊢ T' : .sort .zero) else ¬ (L.E[Γ] ⊢ T' : .sort .zero)

/-- Auxiliary motive for `level` (sort level of a typed type `T` in `L`). -/
def MotiveLevel (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (u : Lvl) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.level T u)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (T' : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      T.Below d →
      RepC W L Γ ρ T T' →
      (∃ u₀, L.E[Γ] ⊢ T' : .sort u₀) →
      ∃ lv : Level L.ps.length, LvlDenotes L.ps u lv ∧ (L.E[Γ] ⊢ T' : .sort lv)

/-- Auxiliary motive for `constType`: type of a resolved constant at universe arguments `us`. -/
def MotiveConstType (W : World) (g : GenContextC) (Δ : Ctx) (cname : Std.U32) (us : List Lvl)
    (T : CVal) : Prop :=
  (∀ c, CValNames W.node T c → CFootprint W g (Form.inputNames W Δ (.constType cname us T)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.constType cname us T)) L →
     ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (occ : Occurrence) (rc : RoleCoord (ζ := L.ζ))
       (ls : List (Level L.ps.length)) (t : Expr L.ζ L.ps.length 0),
       (L.E[Γ] ⊢ ok) →
       LocalsPartialOK W L Γ ρ Δ.locals →
       L.B.resolve cname = some occ →
       L.B.coord occ = some rc →
       List.Forall₂ (LvlDenotes L.ps) us ls →
       denoteCoord L.E L.B rc ls = some t →
       T.Below 0 ∧
       ∃ T' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ T T' ∧ (L.E[Γ] ⊢ t.wkClosed : T'))

/-- Auxiliary motive for `headTy` (`.io` conditional; `.full` conditional + unconditional). -/
def MotiveHeadTy (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (h : CHead) (τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.headTy gr h τ)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.headTy gr h τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (h' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       h.Below d →
       CHeadRep W L Γ ρ h h' →
       (∃ T, L.E[Γ] ⊢ h' : T) →
       τ.Below d ∧
       ∃ T' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ h' : T')) ∧
  (gr = .full → Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.headTy gr h τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsOK W L Γ ρ Δ.locals →
       h.Below d →
       HeadScoped W L Γ ρ h →
       τ.Below d ∧
       ∃ (h' T' : Expr L.ζ L.ps.length n),
         CHeadRep W L Γ ρ h h' ∧ RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ h' : T'))

/-- Auxiliary motive for `spine` (flat neutral spine typing, `.io` and `.full`). -/
def MotiveSpine (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade)
    (base T : CVal) (args : List CVal) (τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.spine gr base T args τ)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.spine gr base T args τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (c' T' : Expr L.ζ L.ps.length n) (args' : List (Expr L.ζ L.ps.length n)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       T.Below d → (∀ a ∈ args, a.Below d) →
       RepC W L Γ ρ T T' →
       List.Forall₂ (RepC W L Γ ρ) args args' →
       (L.E[Γ] ⊢ c' : T') →
       (∃ U, L.E[Γ] ⊢ applyArgs c' args' : U) →
       τ.Below d ∧
       ∃ U' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ τ U' ∧ (L.E[Γ] ⊢ applyArgs c' args' : U')) ∧
  (gr = .full → Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.spine gr base T args τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (c' T' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsOK W L Γ ρ Δ.locals →
       T.Below d → (∀ a ∈ args, a.Below d) →
       (∀ a ∈ args, ValScoped W L Γ ρ a) →
       RepC W L Γ ρ T T' →
       (L.E[Γ] ⊢ c' : T') →
       τ.Below d ∧
       ∃ (args' : List (Expr L.ζ L.ps.length n)) (U' : Expr L.ζ L.ps.length n),
         List.Forall₂ (RepC W L Γ ρ) args args' ∧
         RepC W L Γ ρ τ U' ∧
         (L.E[Γ] ⊢ applyArgs c' args' : U'))

/-- Auxiliary motive for `project` (structure projection reduction). Requires the projection term
`canonicalProjTerm` for `(owner, field, s)` to be valid & typed in `L` (`CHeadRep (.proj ...)`),
so an untyped receiver with an unsafe owner cannot forge a reduction; also records `r.Below d`
whenever `s` is typed in `L` (used when `projFieldsUses` skips an avoided field). -/
def MotiveProject (W : World) (g : GenContextC) (Δ : Ctx)
    (s : CVal) (owner : Std.U32) (field : Nat) (r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.project s owner field r)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.project s owner field r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       s.Below d →
       (∀ s', RepC W L Γ ρ s s' → (∃ T, L.E[Γ] ⊢ s' : T) → r.Below d) ∧
       (∀ p' : Expr L.ζ L.ps.length n,
         CHeadRep W L Γ ρ (.proj owner field s) p' →
         (∃ U, L.E[Γ] ⊢ p' : U) →
         r.Below d ∧
         ∃ r' : Expr L.ζ L.ps.length n,
           RepC W L Γ ρ r r' ∧
           ∀ U, L.E[Γ] ⊢ p' : U → L.E[Γ] ⊢ p' ≡ r' : U))

/-- Auxiliary motive for `projType`: given a typed receiver `s : st`
in `L`, produces a valid `CHeadRep (.proj owner field s) p'` (forcing `owner` to resolve in `L`
from `st`'s typing!) and `RepC τ T'` with `L.E[Γ] ⊢ p' : T'`. -/
def MotiveProjType (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade)
    (s st : CVal) (owner : Std.U32) (field : Nat) (τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.projType gr s st owner field τ)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.projType gr s st owner field τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (s' st' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       s.Below d → st.Below d →
       RepC W L Γ ρ s s' →
       RepC W L Γ ρ st st' →
       (L.E[Γ] ⊢ s' : st') →
       (gr = .io → ∃ p' U, CHeadRep W L Γ ρ (.proj owner field s) p' ∧ L.E[Γ] ⊢ p' : U) →
       τ.Below d ∧
       ∃ (p' T' : Expr L.ζ L.ps.length n),
         CHeadRep W L Γ ρ (.proj owner field s) p' ∧
         RepC W L Γ ρ τ T' ∧
         (L.E[Γ] ⊢ p' : T'))

/-- Auxiliary motive for `spines` (spine conversion, including `spinesProof` via proof irrelevance). -/
def MotiveSpines (W : World) (g : GenContextC) (Δ : Ctx)
    (h : CHead) (xs ys : List CVal) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.spines h xs ys)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (h' : Expr L.ζ L.ps.length n) (xs' ys' : List (Expr L.ζ L.ps.length n))
      (T₁ T₂ : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      h.Below d → (∀ a ∈ xs, a.Below d) → (∀ b ∈ ys, b.Below d) →
      CHeadRep W L Γ ρ h h' →
      List.Forall₂ (RepC W L Γ ρ) xs xs' →
      List.Forall₂ (RepC W L Γ ρ) ys ys' →
      (L.E[Γ] ⊢ applyArgs h' xs' : T₁) →
      (L.E[Γ] ⊢ applyArgs h' ys' : T₂) →
      L.E[Γ] ⊢ applyArgs h' xs' ≡ applyArgs h' ys' : T₁

/-- Auxiliary motive for `structEta` (structure η-expansion of a typed value `m` in `L`). -/
def MotiveStructEta (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (m r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.structEta induct m r)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.structEta induct m r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (m' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       m.Below d →
       RepC W L Γ ρ m m' →
       (∃ T, L.E[Γ] ⊢ m' : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ m' : T → L.E[Γ] ⊢ m' ≡ r' : T)

/-- Auxiliary motive for `bodiesTyped` (rescoped lambda body type-equality check in `convLam`). -/
def MotiveBodiesTyped (W : World) (g : GenContextC) (Δ : Ctx)
    (d₁ : Std.U32) (σ₁ : CEnv) (b₁ d₂ : Std.U32) (σ₂ : CEnv) (b₂ : Std.U32)
    (k : Nat) (dx : CVal) : Prop :=
  ∀ (L : LogicalWorld),
    WorldAgreesC W g (Form.inputNames W Δ (.bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx)) L →
    ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (D₁ D₂ D' : Expr L.ζ L.ps.length n)
      (B₁ B₂ : Expr L.ζ L.ps.length (n + 1)) (T₁ T₂ : Expr L.ζ L.ps.length n)
      (uD : Level L.ps.length),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid k →
      LocalsPartialOK W L Γ ρ Δ.locals →
      σ₁.Below k → σ₂.Below k → dx.Below k →
      RepC W L Γ ρ (.lam d₁ σ₁ b₁) (.lam D₁ B₁) →
      RepC W L Γ ρ (.lam d₂ σ₂ b₂) (.lam D₂ B₂) →
      RepC W L Γ ρ dx D' →
      (L.E[Γ] ⊢ .lam D₁ B₁ : T₁) →
      (L.E[Γ] ⊢ .lam D₂ B₂ : T₂) →
      (L.E[Γ] ⊢ D₁ ≡ D₂ : .sort uD) →
      (L.E[Γ] ⊢ D₁ ≡ D' : .sort uD) →
      ∃ (uT : Level L.ps.length) (TB₁ TB₂ : Expr L.ζ L.ps.length (n + 1)),
        (L.E[Γ.snoc D'] ⊢ B₁ : TB₁) ∧
        (L.E[Γ.snoc D'] ⊢ B₂ : TB₂) ∧
        (L.E[Γ.snoc D'] ⊢ TB₁ ≡ TB₂ : .sort uT)

/-- Auxiliary motive for `stringType` (`.io` conditional; `.full` conditional + unconditional).
Both grades use the string schema. -/
def MotiveStringType (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (s τ : CVal) : Prop :=
  (∀ c, CValNames W.node τ c → CFootprint W g (Form.inputNames W Δ (.stringType gr s τ)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.stringType gr s τ)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (s' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       RepC W L Γ ρ s s' →
       (∃ T, L.E[Γ] ⊢ s' : T) →
       τ.Below 0 ∧
       ∃ T' : Expr L.ζ L.ps.length n, RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ s' : T')) ∧
  (gr = .full → Δ.unsafe_ = false →
   ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.stringType gr s τ)) L →
     L.ps = Δ.params → L.unsafe_ = false →
     ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       LocalsOK W L Γ ρ Δ.locals →
       τ.Below 0 ∧
       ∃ (s' T' : Expr L.ζ L.ps.length n),
         RepC W L Γ ρ s s' ∧ RepC W L Γ ρ τ T' ∧ (L.E[Γ] ⊢ s' : T'))

/-- Auxiliary motive for `checkValue` (bidirectional λ/Π checking at pin `9f5a5d8b4d`,
`nbe.rs:5619-5672`): given a verified target type `t' : .sort u` in `L`, checks `v` against `t`
and produces `v'` with `ExprDenotes`, `v'.subst sub : t'.subst sub`, and alternate-reading
agreement. -/
def MotiveCheckValue (W : World) (g : GenContextC) (Δ : Ctx)
    (allSame : Bool) (σ : CEnv) (v t : Std.U32) : Prop :=
  Δ.unsafe_ = false →
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.checkValue allSame σ v t)) L →
    L.ps = Δ.params → L.unsafe_ = false →
    ∀ (d : Nat) {n k mt : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length k n)
      (Ξ_t : Leap.EndStatement.LocalContext L.ζ L.ps.length k mt)
      (φ : Std.U32 → Option (Var k))
      (sub : Subst L.ζ L.ps.length k n) (t' : Expr L.ζ L.ps.length k) (u : Level L.ps.length),
      (L.E[Γ] ⊢ ok) →
      CtxEquiv L.E Ξ.toCtx Γ →
      SubstEquiv L.E Γ sub Ξ.letSubst →
      RigidDomBelow ρ.rigid d →
      LocalsOK W L Γ ρ Δ.locals →
      σ.Below d →
      σ.noSubst = true →
      FreeMapAgrees ρ.loc φ sub →
      CEnvRepOn W L Γ ρ σ L.ps L.hnodup k Level.param sub
        (fun i => ¬ Avoids W v i ∨ ¬ Avoids W t i) →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ_t φ t t' →
      ExprProjTeleOK L.E L.B L.nodes t t' →
      (L.E[Γ] ⊢ t'.subst sub : .sort u) →
      ∃ v' : Expr L.ζ L.ps.length k,
        ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v v' ∧
        ExprProjTeleOK L.E L.B L.nodes v v' ∧
        (L.E[Γ] ⊢ v'.subst sub : t'.subst sub) ∧
        (∀ v₂ : Expr L.ζ L.ps.length k,
          ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v v₂ →
          L.E[Γ] ⊢ v'.subst sub ≡ v₂.subst sub : t'.subst sub)

/-- Auxiliary motive for `sigArg`: the `k`-th telescope parameter of `cname`'s declared type is
a proposition (`Prop`, i.e., has type `.sort .zero`) under every well-typed `k`-argument prefix. -/
def MotiveSigArg (W : World) (g : GenContextC) (Δ : Ctx) (cname : Std.U32) (k : Nat) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.sigArg cname k)) L →
    ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n)
      (occ : Occurrence) (rc : RoleCoord (ζ := L.ζ))
      (ls : List (Level L.ps.length)) (t : Expr L.ζ L.ps.length 0)
      (pre : List (Expr L.ζ L.ps.length n)) (D : Expr L.ζ L.ps.length n)
      (B : Expr L.ζ L.ps.length (n + 1)),
      (L.E[Γ] ⊢ ok) →
      L.B.resolve cname = some occ →
      L.B.coord occ = some rc →
      denoteCoord L.E L.B rc ls = some t →
      pre.length = k →
      (L.E[Γ] ⊢ applyArgs t.wkClosed pre : .forallE D B) →
      L.E[Γ] ⊢ D : .sort .zero

/-- Auxiliary motive for `teleArg`: stepping `k - j` binders into a Π-type `T` reaches a domain
in `Prop` (`.sort .zero`), polymorphic in the target level instantiation `ls` and context `Γ₂` so
`sigArg` can transport a `d.params`-scoped declaration type to any caller `L`. -/
def MotiveTeleArg (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) (j k : Nat) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.teleArg T j k)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (T' : Expr L.ζ L.ps.length n) (uT : Level L.ps.length),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      T.Below d →
      RepC W L Γ ρ T T' →
      (L.E[Γ] ⊢ T' : .sort uT) →
      ∀ {ℓ₂ m : Nat} (ls : Param L.ps.length → Level ℓ₂)
        (Γ₂ : Metalean.Ctx L.ζ ℓ₂ 0 m) (σ : Subst L.ζ ℓ₂ n m)
        (f₂ : Expr L.ζ ℓ₂ m) (pre : List (Expr L.ζ ℓ₂ m))
        (D : Expr L.ζ ℓ₂ m) (B : Expr L.ζ ℓ₂ (m + 1)),
        (L.E[Γ₂] ⊢ ok) →
        (L.E[Γ₂] ⊢ σ ⊣ Γ{ls}) →
        (L.E[Γ₂] ⊢ f₂ : (T'{ls}).subst σ) →
        j + pre.length = k →
        (L.E[Γ₂] ⊢ applyArgs f₂ pre : .forallE D B) →
        L.E[Γ₂] ⊢ D : .sort .zero

/-- Auxiliary motive for `asNat`: a typed value `v` reduces in `L` to the named numeral `litN k`. -/
def MotiveAsNat (W : World) (g : GenContextC) (Δ : Ctx) (v : CVal) (k : Nat) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.asNat v k)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (e : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      v.Below d →
      RepC W L Γ ρ v e →
      (∃ T, L.E[Γ] ⊢ e : T) →
      ∃ t : Expr L.ζ L.ps.length 0,
        litN L.E L.B k = some t ∧
        ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ t.wkClosed : T

/-- Auxiliary motive for `strCtor`: a typed string literal reduces in `L` to its `String.ofList`
constructor application. -/
def MotiveStrCtor (W : World) (g : GenContextC) (Δ : Ctx) (s r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.strCtor s r)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.strCtor s r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (s' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       RepC W L Γ ρ s s' →
       (∃ T, L.E[Γ] ⊢ s' : T) →
       r.Below 0 ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ s' : T → L.E[Γ] ⊢ s' ≡ r' : T)

/-- Auxiliary motive for `strList`: character list `cs` builds `litL cs` (and checks it when
`check = true`). -/
def MotiveStrList (W : World) (g : GenContextC) (Δ : Ctx) (check : Bool) (cs : List Char)
    (r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.strList check cs r)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.strList check cs r)) L →
     ∀ {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       LocalsPartialOK W L Γ ρ Δ.locals →
       r.Below 0 ∧
       ((check = true → Δ.unsafe_ = false → L.ps = Δ.params → L.unsafe_ = false →
         LocalsOK W L Γ ρ Δ.locals →
         ∃ (t : Expr L.ζ L.ps.length 0) (T : Expr L.ζ L.ps.length n),
           litL L.E L.B cs = some t ∧ RepC W L Γ ρ r t.wkClosed ∧ (L.E[Γ] ⊢ t.wkClosed : T)) ∧
        (∀ t : Expr L.ζ L.ps.length 0, litL L.E L.B cs = some t → RepC W L Γ ρ r t.wkClosed)))

/-- Auxiliary motive for `cong` and `congBody`: structural congruence implies `MotiveConv`. -/
abbrev MotiveCong (W : World) (g : GenContextC) (Δ : Ctx) (x y : CVal) : Prop :=
  MotiveConv W g Δ x y

/-- Auxiliary motive for `convArgs` / `congArgs`: pairwise conversion on typed argument lists. -/
def MotiveConvArgs (W : World) (g : GenContextC) (Δ : Ctx) (xs ys : List CVal) : Prop :=
  xs.length = ys.length ∧
  ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
    MotiveConv W g Δ (xs[i]'hx) (ys[i]'hy)

/-- Auxiliary motive for `propGuard`. -/
def MotivePropGuard (W : World) (g : GenContextC) (Δ : Ctx) (prop : Bool) (D : CVal) : Prop :=
  prop = true → MotiveIsProp W g Δ D true

/-- Auxiliary motive for `projProp`: when `gr = .full`, `prop` correctly reports whether a typed
inductive family `st` lies in `Prop` (`prop = false → ¬ (st : .sort .zero)`). -/
def MotiveProjProp (W : World) (g : GenContextC) (Δ : Ctx) (gr : Grade) (st : CVal) (prop : Bool) : Prop :=
  gr = .full →
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.projProp gr st prop)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (st' : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      st.Below d →
      RepC W L Γ ρ st st' →
      (∃ u, L.E[Γ] ⊢ st' : .sort u) →
      prop = false → ¬ (L.E[Γ] ⊢ st' : .sort .zero)

/-- Auxiliary motive for `fieldsProofs`: every Π-binder domain in `T`'s syntactic Π-telescope is a
proposition (`D : .sort .zero`). Guarded by `ValHasPis L.nodes (args'.length + 1) T` so `fieldsEnd`
cannot be vacuously bypassed by `whnfRefl` on an unfolded definition alias. -/
def MotiveFieldsProofs (W : World) (g : GenContextC) (Δ : Ctx) (T : CVal) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.fieldsProofs T)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (f' T' : Expr L.ζ L.ps.length n) (args' : List (Expr L.ζ L.ps.length n))
      (D : Expr L.ζ L.ps.length n) (B : Expr L.ζ L.ps.length (n + 1)),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      T.Below d →
      ValHasPis L.nodes (args'.length + 1) T →
      RepC W L Γ ρ T T' →
      (L.E[Γ] ⊢ f' : T') →
      (L.E[Γ] ⊢ applyArgs f' args' : .forallE D B) →
      L.E[Γ] ⊢ D : .sort .zero

/-- Auxiliary motive for `proofOnly`: every field of the single constructor of `induct`
instantiated at `(us, targs.take params)` has its domain in `Prop` (`.sort .zero`), which
permits `GenericProjOK` on a `Prop`-valued structure. -/
def MotiveProofOnly (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (us : List Lvl) (targs : List CVal) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.proofOnly induct us targs)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (ctor : Std.U32) (occ : Occurrence) (rc : RoleCoord (ζ := L.ζ))
      (ls : List (Level L.ps.length)) (c0 : Expr L.ζ L.ps.length 0)
      (pargs' fargs' : List (Expr L.ζ L.ps.length n))
      (D : Expr L.ζ L.ps.length n) (B : Expr L.ζ L.ps.length (n + 1))
      (indD : DeclInfo) (np ni ctors rec refl nst all res idx),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      (∀ a ∈ targs, a.Below d) →
      W.decl induct = some indD →
      indD.kind = .Inductive np ni ctors rec refl nst all res idx →
      ctors.val[0]? = some ctor →
      (∃ cd, W.decl ctor = some cd ∧ NodesHasPis L.nodes (np.val + fargs'.length + 1) cd.ty) →
      L.B.resolve ctor = some occ →
      L.B.coord occ = some rc →
      List.Forall₂ (LvlDenotes L.ps) us ls →
      denoteCoord L.E L.B rc ls = some c0 →
      List.Forall₂ (RepC W L Γ ρ) (targs.take np.val) pargs' →
      (L.E[Γ] ⊢ applyArgs (applyArgs c0.wkClosed pargs') fargs' : .forallE D B) →
      L.E[Γ] ⊢ D : .sort .zero

/-- Auxiliary motive for `etaProp`: structure η side-condition (either `ty` is not in `Prop`, or
`ty` is in `Prop` and `MotiveProofOnly` holds for all constructor fields). -/
def MotiveEtaProp (W : World) (g : GenContextC) (Δ : Ctx)
    (ty : CVal) (induct : Std.U32) (us : List Lvl) (targs : List CVal) (isProp : Bool) : Prop :=
  (isProp = true → MotiveProofOnly W g Δ induct us targs) ∧
  (∀ (L : LogicalWorld),
     WorldAgreesC W g (Form.inputNames W Δ (.etaProp ty induct us targs isProp)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (ty' : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       ty.Below d → (∀ a ∈ targs, a.Below d) →
       RepC W L Γ ρ ty ty' →
       (∃ u, L.E[Γ] ⊢ ty' : .sort u) →
       (isProp = false → ¬ (L.E[Γ] ⊢ ty' : .sort .zero)) ∧
       (isProp = true → (L.E[Γ] ⊢ ty' : .sort .zero)))

/-- Auxiliary motive for `etaFields`: applies projections `f .. fields - 1` of `m` onto `acc`. -/
def MotiveEtaFields (W : World) (g : GenContextC) (Δ : Ctx)
    (m : CVal) (induct : Std.U32) (f fields : Nat) (acc r : CVal) : Prop :=
  (∀ c, CValNames W.node r c → CFootprint W g (Form.inputNames W Δ (.etaFields m induct f fields acc r)) c) ∧
  (∀ (L : LogicalWorld),
     WorldAgreesC W g (Form.inputNames W Δ (.etaFields m induct f fields acc r)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (acc' : Expr L.ζ L.ps.length n) (projs : List (Expr L.ζ L.ps.length n)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       m.Below d → acc.Below d →
       RepC W L Γ ρ acc acc' →
       projs.length = fields - f →
       (∀ j (hj : j < projs.length), CHeadRep W L Γ ρ (.proj induct (f + j) m) (projs[j]'hj)) →
       (∃ T, L.E[Γ] ⊢ applyArgs acc' projs : T) →
       r.Below d ∧
       ∃ r' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ r r' ∧
         ∀ T, L.E[Γ] ⊢ applyArgs acc' projs : T →
           L.E[Γ] ⊢ applyArgs acc' projs ≡ r' : T)

/-- Value `v` begins with at least `m` syntactic `Pi` binders whose outermost body sits at
`PiBodyAt nodes root pos b`. Used by `MotiveProjFields` on `Prop`-level structures. -/
def ValHasPisAt (nodes : Nat → Option expr_ast.Node) (root : Std.U32) :
    Nat → Nat → CVal → Prop
  | _, 0, _ => True
  | pos, m + 1, .pi _ _ b => NodesHasPis nodes m b ∧ PiBodyAt nodes root pos b
  | _, _ + 1, _ => False

/-- Step-permission oracle (CPS form) for `projFields s owner prop f (f + rem)` starting at
type `T'` with postcondition `Post`:
- when `rem = 0`, requires `Post T'`;
- when `pis = none` (non-`Prop` structure, where every field is unconditionally projectable),
  each step `T' ≡ .forallE D B` provides `(prop = true → D : Prop)` and `p'` with
  `CHeadRep (.proj owner f s) p'`, `p' : D`, and continuation at `B.subst (Subst.id.extend p')`;
- when `pis = some (root, base, m)` (`Prop`-level structure with `m` remaining syntactic `Pi`s
  from `root` starting at `base`), `m = 0` forbids `T' ≡ .forallE D B`, while `m + 1` handles both
  used fields (guarded by `prop = true → D : Prop`) and avoided fields (`NodesAvoids b 0`,
  continuing at `B₀` where `B = B₀.wk`). -/
def ProjFieldsPermAux (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (s : CVal) (owner : Std.U32) (prop : Bool)
    (Post : Expr L.ζ L.ps.length n → Prop) :
    Option (Std.U32 × Nat × Nat) → Nat → Nat → Expr L.ζ L.ps.length n → Prop
  | _, 0, _, T' => Post T'
  | some (_, _, 0), _ + 1, _, T' =>
      ∀ D B u, ¬ (L.E[Γ] ⊢ T' ≡ .forallE D B : .sort u)
  | some (root, base, m + 1), k + 1, f, T' =>
      ∀ D B, T' = .forallE D B →
        (m = 0 → ∃ uT, L.E[Γ] ⊢ T' : .sort uT) ∧
        (prop = true → ∃ uD, L.E[Γ] ⊢ D : .sort uD) ∧
        ((prop = true → L.E[Γ] ⊢ D : .sort .zero) →
          (∃ p', CHeadRep W L Γ ρ (.proj owner f s) p' ∧ (L.E[Γ] ⊢ p' : D) ∧
            ∀ fv', (L.E[Γ] ⊢ p' ≡ fv' : D) →
              ProjFieldsPermAux W L Γ ρ s owner prop Post (some (root, base, m)) k (f + 1)
                (B.subst (Subst.id.extend fv'))) ∨
          ((∀ b, PiBodyAt L.nodes root (base + f) b → NodesAvoids L.nodes b 0) ∧
            ∃ B₀, B = B₀.wk ∧ (m = 0 → ∃ uB, L.E[Γ] ⊢ B₀ : .sort uB) ∧
              ProjFieldsPermAux W L Γ ρ s owner prop Post (some (root, base, m)) k (f + 1) B₀)) ∧
        ((∃ b, PiBodyAt L.nodes root (base + f) b ∧ NodesAvoids L.nodes b 0) →
          ∃ B₀, B = B₀.wk ∧ (m = 0 → ∃ uB, L.E[Γ] ⊢ B₀ : .sort uB) ∧
            ProjFieldsPermAux W L Γ ρ s owner prop Post (some (root, base, m)) k (f + 1) B₀)
  | none, k + 1, f, T' =>
      ∀ D B u, (L.E[Γ] ⊢ T' ≡ .forallE D B : .sort u) →
        ∃ p', CHeadRep W L Γ ρ (.proj owner f s) p' ∧ (L.E[Γ] ⊢ p' : D) ∧
          ProjFieldsPermAux W L Γ ρ s owner prop Post none k (f + 1)
            (B.subst (Subst.id.extend p'))

def ProjFieldsPerm (W : World) (L : LogicalWorld) {n : Nat}
    (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
    (s : CVal) (owner : Std.U32) (prop : Bool)
    (Post : Expr L.ζ L.ps.length n → Prop) (pis : Option (Std.U32 × Nat × Nat))
    (f i : Nat) (T' : Expr L.ζ L.ps.length n) : Prop :=
  f ≤ i ∧ ProjFieldsPermAux W L Γ ρ s owner prop Post pis (i - f) f T'

/-- Auxiliary motive for `projFields`: advances the constructor field telescope from field `f` to
field `i`, projecting only used fields and skipping unused fields (`M3(b)`). -/
def MotiveProjFields (W : World) (g : GenContextC) (Δ : Ctx)
    (s : CVal) (owner : Std.U32) (prop : Bool) (f i : Nat) (T R : CVal) : Prop :=
  (∀ c, CValNames W.node R c → CFootprint W g (Form.inputNames W Δ (.projFields s owner prop f i T R)) c) ∧
  (∀ (L : LogicalWorld),
     WorldAgreesC W g (Form.inputNames W Δ (.projFields s owner prop f i T R)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (T' : Expr L.ζ L.ps.length n) (Post : Expr L.ζ L.ps.length n → Prop)
       (pis : Option (Std.U32 × Nat × Nat)),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       s.Below d → T.Below d →
       (∃ s' st', RepC W L Γ ρ s s' ∧ (L.E[Γ] ⊢ s' : st')) →
       (∀ A B u, (L.E[Γ] ⊢ A ≡ B : .sort u) → Post A → Post B) →
       (∀ root base m, pis = some (root, base, m) → ValHasPisAt L.nodes root (base + f) m T) →
       RepC W L Γ ρ T T' →
       ((pis = none ∨ ∃ root base, pis = some (root, base, 0)) → ∃ uT, L.E[Γ] ⊢ T' : .sort uT) →
       ProjFieldsPerm W L Γ ρ s owner prop Post pis f i T' →
       R.Below d ∧
       ∃ R' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ R R' ∧ Post R')

/-- Auxiliary motive for `etaConvFields` (`M1`): fieldwise projection conversion for `etaConv`. -/
def MotiveEtaConvFields (W : World) (g : GenContextC) (Δ : Ctx)
    (x : CVal) (induct : Std.U32) (f : Nat) (args : List CVal) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.etaConvFields x induct f args)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (projs args' : List (Expr L.ζ L.ps.length n)),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      x.Below d → (∀ a ∈ args, a.Below d) →
      (hpl : projs.length = args.length) →
      (hfa : List.Forall₂ (RepC W L Γ ρ) args args') →
      (∀ (j : Nat) (hj : j < args.length),
        CHeadRep W L Γ ρ (.proj induct (f + j) x) (projs[j]'(hpl.symm ▸ hj))) →
      (∀ (j : Nat) (hj : j < args.length),
        ∃ T₁ T₂, (L.E[Γ] ⊢ projs[j]'(hpl.symm ▸ hj) : T₁) ∧
          (L.E[Γ] ⊢ args'[j]'(hfa.length_eq ▸ hj) : T₂)) →
      ∀ (j : Nat) (hj : j < args.length) (T : Expr L.ζ L.ps.length n),
        (L.E[Γ] ⊢ projs[j]'(hpl.symm ▸ hj) : T) →
        L.E[Γ] ⊢ projs[j]'(hpl.symm ▸ hj) ≡ args'[j]'(hfa.length_eq ▸ hj) : T

/-- Auxiliary motive for `etaConvUnder`: `x` and `y` typed at the type `t` are convertible there. -/
def MotiveEtaConvUnder (W : World) (g : GenContextC) (Δ : Ctx) (x y t : CVal) : Prop :=
  ∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.etaConvUnder x y t)) L →
    ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
      (e₁ e₂ T : Expr L.ζ L.ps.length n),
      (L.E[Γ] ⊢ ok) →
      RigidDomBelow ρ.rigid d →
      LocalsPartialOK W L Γ ρ Δ.locals →
      x.Below d → y.Below d → t.Below d →
      RepC W L Γ ρ x e₁ → RepC W L Γ ρ y e₂ → RepC W L Γ ρ t T →
      (L.E[Γ] ⊢ e₁ : T) → (L.E[Γ] ⊢ e₂ : T) →
      L.E[Γ] ⊢ e₁ ≡ e₂ : T

/-- Auxiliary motive for `kCtor` (`M2`): K-like constructor replacement for a major premise
living in `Prop` (`.sort .zero`), justified by `Defeq.proofIrrel`. -/
def MotiveKCtor (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (np : Nat) (m k : CVal) : Prop :=
  (∀ c, CValNames W.node k c → CFootprint W g (Form.inputNames W Δ (.kCtor induct np m k)) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.kCtor induct np m k)) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (e : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       m.Below d →
       (∀ indD inp ini ctors rec refl nst all res idx,
         W.decl induct = some indD →
         indD.kind = .Inductive inp ini ctors rec refl nst all res idx →
         np = inp.val) →
       RepC W L Γ ρ m e →
       (∃ T, (L.E[Γ] ⊢ e : T) ∧ (L.E[Γ] ⊢ T : .sort .zero)) →
       k.Below d ∧
       ∃ k' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ k k' ∧
         ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ k' : T)

/-- Auxiliary motive for `iotaK` (`M2`): `MotiveKCtor` when `k = true`, `MotiveWhnf` otherwise. -/
def MotiveIotaK (W : World) (g : GenContextC) (Δ : Ctx)
    (k : Bool) (induct : Std.U32) (np : Nat) (m m' : CVal) : Prop :=
  if k then MotiveKCtor W g Δ induct np m m' else MotiveWhnf W g Δ m m'

/-- Auxiliary motive for `iotaEta`: same logical content as `MotiveWhnf`, keeping `induct` in
`Form.inputNames` so `etaExpand` preserves footprint and world agreement from `structEta`. -/
def MotiveIotaEta (W : World) (g : GenContextC) (Δ : Ctx)
    (induct : Std.U32) (m m' : CVal) : Prop :=
  (∀ c, CValNames W.node m' c → CFootprint W g (Form.inputNames W Δ (.iotaEta induct m m')) c) ∧
  (∀ (L : LogicalWorld), WorldAgreesC W g (Form.inputNames W Δ (.iotaEta induct m m')) L →
     ∀ (d : Nat) {n : Nat} (Γ : Metalean.Ctx L.ζ L.ps.length 0 n) (ρ : VarMap L.ζ L.ps.length n)
       (e : Expr L.ζ L.ps.length n),
       (L.E[Γ] ⊢ ok) →
       RigidDomBelow ρ.rigid d →
       LocalsPartialOK W L Γ ρ Δ.locals →
       m.Below d →
       RepC W L Γ ρ m e →
       (∃ T, L.E[Γ] ⊢ e : T) →
       m'.Below d ∧
       ∃ e' : Expr L.ζ L.ps.length n,
         RepC W L Γ ρ m' e' ∧
         ∀ T, L.E[Γ] ⊢ e : T → L.E[Γ] ⊢ e ≡ e' : T)

/-! ### 7. Unified Motive Table (`SoundnessMotive`) -/

/-- Unified soundness motive over every constructor of `Form`. The seven core judgments
(`eval`, `apply`, `whnf`, `step`, `conv`, `infer .full`, `vtype .io`) and all auxiliary
judgments invoked by the 11+ experiment rules carry their full agreeing-world `Metalean`
statements; the remaining internal iota/quot/etaConv helpers carry output-footprint closure
and conversion/reduction statements aligned with `MotiveWhnf`/`MotiveConv`. -/
def SoundnessMotive (W : World) (g : GenContextC) (Δ : Ctx) (f : Form) : Prop :=
  match f with
  -- The 7 core judgments:
  | .eval σ e v => MotiveEval W g Δ σ e v
  | .apply fn a r => MotiveApply W g Δ fn a r
  | .whnf v r => MotiveWhnf W g Δ v r
  | .step v r => MotiveStep W g Δ v r
  | .conv x y => MotiveConv W g Δ x y
  | .infer .full σ e τ => MotiveInferFull W g Δ σ e τ
  | .vtype .io v τ => MotiveVTypeIO W g Δ v τ
  -- Auxiliary judgments directly invoked by the 7 core judgments & experiment rules:
  | .infer .io σ e τ => MotiveInferIO W g Δ σ e τ
  | .vtype .full v τ => MotiveVTypeFull W g Δ v τ
  | .applySpine fn args r => MotiveApplySpine W g Δ fn args r
  | .dom v D => MotiveDom W g Δ v D
  | .inst p a τ => MotiveInst W g Δ p a τ
  | .instMany T args R => MotiveInstMany W g Δ T args R
  | .isProp T b => MotiveIsProp W g Δ T b
  | .level T u => MotiveLevel W g Δ T u
  | .constType n us T => MotiveConstType W g Δ n us T
  | .headTy gr h τ => MotiveHeadTy W g Δ gr h τ
  | .spine gr base T args τ => MotiveSpine W g Δ gr base T args τ
  | .project s n i r => MotiveProject W g Δ s n i r
  | .projType gr s st n i τ => MotiveProjType W g Δ gr s st n i τ
  | .spines h xs ys => MotiveSpines W g Δ h xs ys
  | .structEta induct m r => MotiveStructEta W g Δ induct m r
  | .bodiesTyped d₁ σ₁ b₁ d₂ σ₂ b₂ k dx => MotiveBodiesTyped W g Δ d₁ σ₁ b₁ d₂ σ₂ b₂ k dx
  | .stringType gr s τ => MotiveStringType W g Δ gr s τ
  | .checkValue allSame σ v t => MotiveCheckValue W g Δ allSame σ v t
  | .sigArg n k => MotiveSigArg W g Δ n k
  | .teleArg T j k => MotiveTeleArg W g Δ T j k
  | .asNat v k => MotiveAsNat W g Δ v k
  | .strCtor s r => MotiveStrCtor W g Δ s r
  | .strList check cs r => MotiveStrList W g Δ check cs r
  | .cong x y => MotiveCong W g Δ x y
  | .congBody x y => MotiveCong W g Δ x y
  | .convArgs xs ys => MotiveConvArgs W g Δ xs ys
  | .congArgs xs ys => MotiveConvArgs W g Δ xs ys
  | .propGuard prop D => MotivePropGuard W g Δ prop D
  | .projProp gr st prop => MotiveProjProp W g Δ gr st prop
  | .etaProp ty induct us targs isProp => MotiveEtaProp W g Δ ty induct us targs isProp
  | .fieldsProofs T => MotiveFieldsProofs W g Δ T
  | .proofOnly induct us targs => MotiveProofOnly W g Δ induct us targs
  | .etaFields m induct f fields acc r => MotiveEtaFields W g Δ m induct f fields acc r
  | .projFields s n prop f i T R => MotiveProjFields W g Δ s n prop f i T R
  -- Remaining internal iota/quot/etaConv helpers (M1/M2):
  | .iotaK k induct np m m' => MotiveIotaK W g Δ k induct np m m'
  | .iotaEta induct m m' => MotiveIotaEta W g Δ induct m m'
  | .iotaLit m m' => MotiveWhnf W g Δ m m'
  | .kCtor induct np m k => MotiveKCtor W g Δ induct np m k
  | .etaConv x y => MotiveConv W g Δ x y
  | .etaConvFields x induct f args => MotiveEtaConvFields W g Δ x induct f args
  | .etaConvUnder x y t => MotiveEtaConvUnder W g Δ x y t
  | .iotaCheck .. | .quotCheck .. | .majorPremise .. | .sameFamily .. =>
      ∀ c, f.outputNames W c → CFootprint W g (f.inputNames W Δ) c

end Layered.Nbe
