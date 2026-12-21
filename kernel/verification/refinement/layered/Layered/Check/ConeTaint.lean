import Layered.Check.QuoteInv

/-!
# Two-Colored Cone Taint Preservation for Operational Evaluation (`Derives`)

A safe inductive block can be checked while an earlier safe definition is still pending in the
worker pool (`e.checked = false`). That pending definition's body can mention an unsafe recursor
whose iota-reduction fires during `Checker::whnf`, even though the final certified reduct mentions
only safe declarations (`certify` runs `infer_sort(w, true)`).

This module proves that operational evaluation (`eval`, `apply`, `applySpine`, `project`,
`strList`, `strCtor`, `whnf`, `step`, `dom`, `inst` on `Pi`) preserves a two-colored invariant
`GoodVal`:
- every safe declaration mentioned stays in `K` (cone-reachable safe rows);
- unsafe, partial, and undeclared constants are allowed, and an unsafe recursor's rule RHS
  (`PhysRuleShape`, supplied by `Model.UnsafeRulesShaped`) can only introduce tainted induction
  hypotheses (`TaintedIHNode`) or tainted recursor neutrals whose read-back always retains an
  unsafe recursor head.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### Safe-cone predicates and physical unsafe-rule shapes -/

/-- Declaration `c` is present in `W` with both `unsafe_` and `partial_` clear. -/
def SafeDecl (W : World) (c : U32) : Prop :=
  ∃ d, W.decl c = some d ∧ d.Safe

/-- Constant `c` is allowed under safe-cone predicate `K`: whenever `c` is a safe declaration
of `W`, it satisfies `K`. Unsafe, partial, and undeclared constants are vacuously allowed. -/
def SafeAllowed (W : World) (K : U32 → Prop) (c : U32) : Prop :=
  SafeDecl W c → K c

/-- Constant heads occurring in a term DAG `e` (excluding `.Proj` owner annotations, which are
certified separately by `infer .full`). -/
inductive CTermConsts (node : U32 → Option expr_ast.Node) : U32 → U32 → Prop where
  | const {e c us} : node e = some (.Const c us) → CTermConsts node e c
  | appL {e f a c} : node e = some (.App f a) → CTermConsts node f c → CTermConsts node e c
  | appR {e f a c} : node e = some (.App f a) → CTermConsts node a c → CTermConsts node e c
  | lamDom {e d b c} : node e = some (.Lam d b) → CTermConsts node d c → CTermConsts node e c
  | lamBody {e d b c} : node e = some (.Lam d b) → CTermConsts node b c → CTermConsts node e c
  | piDom {e d b c} : node e = some (.Pi d b) → CTermConsts node d c → CTermConsts node e c
  | piBody {e d b c} : node e = some (.Pi d b) → CTermConsts node b c → CTermConsts node e c
  | letTy {e t v b c} : node e = some (.Let t v b) → CTermConsts node t c → CTermConsts node e c
  | letVal {e t v b c} : node e = some (.Let t v b) → CTermConsts node v c → CTermConsts node e c
  | letBody {e t v b c} : node e = some (.Let t v b) → CTermConsts node b c → CTermConsts node e c
  | projRecv {e o idx r c} : node e = some (.Proj o idx r) → CTermConsts node r c → CTermConsts node e c

/-- Every constant head reachable in a term is also recorded by `CTermNames`. -/
theorem cTermConsts_to_names {node : U32 → Option expr_ast.Node} {e c : U32}
    (h : CTermConsts node e c) : CTermNames node e c := by
  induction h with
  | const hn => exact .const hn
  | appL hn _ ih => exact .appL hn ih
  | appR hn _ ih => exact .appR hn ih
  | lamDom hn _ ih => exact .lamDom hn ih
  | lamBody hn _ ih => exact .lamBody hn ih
  | piDom hn _ ih => exact .piDom hn ih
  | piBody hn _ ih => exact .piBody hn ih
  | letTy hn _ ih => exact .letTy hn ih
  | letVal hn _ ih => exact .letVal hn ih
  | letBody hn _ ih => exact .letBody hn ih
  | projRecv hn _ ih => exact .projRecv hn ih

/-- Term DAG `e` contains no `.Let` nodes (true of every quoted term). -/
inductive NoLet (node : U32 → Option expr_ast.Node) : U32 → Prop where
  | bound {e i} : node e = some (.Bound i) → NoLet node e
  | free {e i} : node e = some (.Free i) → NoLet node e
  | sort {e u} : node e = some (.«Sort» u) → NoLet node e
  | const {e c us} : node e = some (.Const c us) → NoLet node e
  | nat {e k} : node e = some (.Nat k) → NoLet node e
  | str {e s} : node e = some (.Str s) → NoLet node e
  | app {e f a} : node e = some (.App f a) → (∀ d b, node f ≠ some (.Lam d b)) →
      NoLet node f → NoLet node a → NoLet node e
  | lam {e d b} : node e = some (.Lam d b) → NoLet node d → NoLet node b → NoLet node e
  | pi {e d b} : node e = some (.Pi d b) → NoLet node d → NoLet node b → NoLet node e
  | proj {e o idx r} : node e = some (.Proj o idx r) → NoLet node r → NoLet node e

/-- Constant `c` is allowed in an evaluation position: `SafeAllowed W K c`, and if `c` is the
reserved `Nat.succ` constructor, natural literals must be allowed (`AllowNat`). -/
def EvalAllowed (W : World) (K : U32 → Prop) (AllowNat : Prop) (c : U32) : Prop :=
  SafeAllowed W K c ∧ (W.known.nat_succ = some c → W.ClassIs c .Constructor → AllowNat)

/-- Term DAG `e` mentions only `EvalAllowed` constants (at `.Const` nodes), only `F`-allowed free
locals, `.Nat` only when `AllowNat` holds, and `.Str` only when `AllowStr` holds. -/
def ConstAllowed (W : World) (K : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop) (e : U32) : Prop :=
  (∀ c, CTermConsts W.node e c → EvalAllowed W K AllowNat c) ∧
  (∀ i, CTermFrees W.node e i → F i) ∧
  (TermHasLit W.node ⟨true, false⟩ e → AllowNat) ∧
  (CTermHasStr W.node e → AllowStr)

/-- Term DAG `e` mentions only `EvalAllowed` constants (including `.Proj` owners), only `F`-allowed
free locals, `.Nat` only when `AllowNat` holds, and `.Str` only when `AllowStr` holds. -/
def TermAllowed (W : World) (K : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop) (e : U32) : Prop :=
  (∀ c, CTermNames W.node e c → EvalAllowed W K AllowNat c) ∧
  (∀ i, CTermFrees W.node e i → F i) ∧
  (TermHasLit W.node ⟨true, false⟩ e → AllowNat) ∧
  (CTermHasStr W.node e → AllowStr)

/-- Full `TermAllowed` implies constant-only `ConstAllowed`. -/
theorem termAllowed_to_constAllowed {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e : U32} (h : TermAllowed W K AllowNat AllowStr F e) : ConstAllowed W K AllowNat AllowStr F e :=
  ⟨fun c hc => h.1 c (cTermConsts_to_names hc), h.2.1, h.2.2.1, h.2.2.2⟩

/-- Parameterized term allowance: `ConstAllowed` together with `EvalAllowed W K AllowNat c ∨ P_proj c` on
every name occurrence (including `.Proj` owners). Specializes to `ConstAllowed` at `P_proj := fun _ => True`
and to `TermAllowed` at `P_proj := EvalAllowed W K AllowNat`. -/
def Allowed (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop) (e : U32) : Prop :=
  ConstAllowed W K AllowNat AllowStr F e ∧ ∀ c, CTermNames W.node e c → EvalAllowed W K AllowNat c ∨ P_proj c

/-- Lift `ConstAllowed` to `Allowed` at `P_proj := fun _ => True`. -/
theorem Allowed.of_constAllowed {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop} {e : U32}
    (h : ConstAllowed W K AllowNat AllowStr F e) : Allowed W K (fun _ => True) AllowNat AllowStr F e :=
  ⟨h, fun _ _ => .inr trivial⟩

/-- Lift `TermAllowed` to `Allowed` for any projection-owner predicate `P_proj`. -/
theorem Allowed.of_termAllowed {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop} {e : U32}
    (h : TermAllowed W K AllowNat AllowStr F e) : Allowed W K P_proj AllowNat AllowStr F e :=
  ⟨termAllowed_to_constAllowed h, fun c hc => .inl (h.1 c hc)⟩

/-- Extract `TermAllowed` from `Allowed` at `P_proj := EvalAllowed W K AllowNat`. -/
theorem Allowed.to_termAllowed {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop} {e : U32}
    (h : Allowed W K (EvalAllowed W K AllowNat) AllowNat AllowStr F e) : TermAllowed W K AllowNat AllowStr F e :=
  ⟨fun c hc => (h.2 c hc).elim id id, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩

/-- Left-nested application spine `e = f a₁ ... aₙ` in a term-node table. -/
inductive PhysApps (node : U32 → Option expr_ast.Node) : U32 → List U32 → U32 → Prop where
  | nil {f} : PhysApps node f List.nil f
  | snoc {f args a e e'} : PhysApps node f args e → node e' = some (.App e a) →
      PhysApps node f (args ++ [a]) e'

/-- Invert a snoc-structured `PhysApps` spine into its prefix and final argument. -/
theorem physApps_snoc_inv {node : U32 → Option expr_ast.Node} {f : U32} {xs : List U32} {a e : U32}
    (hp : PhysApps node f (xs ++ [a]) e) :
    ∃ e', PhysApps node f xs e' ∧ node e = some (.App e' a) := by
  generalize harg : xs ++ [a] = all at hp
  cases hp with
  | nil => cases xs <;> simp at harg
  | @snoc args' _ _ _ hp' happ =>
    have hlen : xs.length = args'.length := by have := congrArg List.length harg; simp at this; exact this
    obtain ⟨rfl, h2⟩ := List.append_inj harg hlen
    cases (List.cons.inj h2).1
    exact ⟨_, hp', happ⟩

/-- Structural shape of a tainted IH term `e` with `xlen` outer lambdas wrapping
`target outerArgs idxArgs (fvar xargs)`. -/
def TaintedIHNode (W : World) (e : U32) (xlen : Nat) (outerArgs : List U32)
    (fvar : U32) (xargs : List U32) : Prop :=
  ∃ body hd target us idxArgs fieldArg td tnp tni tnm tnmin trules tk tind,
    LamsTo W e xlen body ∧
    PhysApps W.node hd (outerArgs ++ idxArgs ++ [fieldArg]) body ∧
    W.node hd = some (.Const target us) ∧
    ¬ SafeDecl W target ∧
    W.decl target = some td ∧
    td.kind = .Recursor tnp tni tnm tnmin trules tk tind ∧
    outerArgs.length = tnp.val + tnm.val + tnmin.val ∧
    idxArgs.length = tni.val ∧
    (∀ a ∈ outerArgs, ∃ j : U32, W.node a = some (.Bound j) ∧ xlen ≤ j.val) ∧
    PhysApps W.node fvar xargs fieldArg ∧
    (∃ fj : U32, W.node fvar = some (.Bound fj) ∧ xlen ≤ fj.val) ∧
    (∀ xa ∈ xargs, ∃ xj : U32, W.node xa = some (.Bound xj))

/-- Whether captured cell `i` is referenced as an outer/field/xarg variable inside a `TaintedIHNode`
with `xlen` lambdas. -/
def TaintedCellUsed (W : World) (xlen : Nat) (outerArgs : List U32) (fvar : U32)
    (xargs : List U32) (i : Nat) : Prop :=
  (∃ a ∈ outerArgs, ∃ j : U32, W.node a = some (.Bound j) ∧ xlen ≤ j.val ∧ j.val - xlen = i) ∨
  (∃ fj : U32, W.node fvar = some (.Bound fj) ∧ xlen ≤ fj.val ∧ fj.val - xlen = i) ∨
  (∃ xa ∈ xargs, ∃ xj : U32, W.node xa = some (.Bound xj) ∧ xlen ≤ xj.val ∧ xj.val - xlen = i)

/-- Physical shape of an induction hypothesis in an unsafe recursor rule RHS
(matching `Model.IHShaped`). -/
def PhysIHShape (W : World) (np nm nmin nfields : Nat) (e : U32) : Prop :=
  ∃ xlen outerArgs fvar xargs,
    TaintedIHNode W e xlen outerArgs fvar xargs ∧
    (∀ i, TaintedCellUsed W xlen outerArgs fvar xargs i → i < np + nm + nmin + nfields)

/-- Physical shape of an unsafe recursor rule RHS (matching `Model.RuleShaped`). -/
def PhysRuleShape (W : World) (np nm nmin nfields : Nat) (e : U32) : Prop :=
  ∃ (body mvar : U32) (fvars ihs : List U32) (mj : U32),
    LamsTo W e (np + nm + nmin + nfields) body ∧
    PhysApps W.node mvar (fvars ++ ihs) body ∧
    W.node mvar = some (.Bound mj) ∧
    mj.val < np + nm + nmin + nfields ∧
    (∀ fv ∈ fvars, ∃ fj : U32, W.node fv = some (.Bound fj) ∧ fj.val < np + nm + nmin + nfields) ∧
    (∀ ih ∈ ihs, PhysIHShape W np nm nmin nfields ih)

/-- Operational world closure invariant for two-colored cone taint (evaluation and quotation
without type inference). `recOwner` ranges over every recursor declared in `W` (when used before a
block's generated recursors are installed, this covers the predecessor recursors; callers after
recursor installation must cover the installed recursors as well). -/
structure ConeEvalWorld (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) : Prop where
  defVal : ∀ n d val hints, W.decl n = some d → d.Safe → K n →
      d.kind = .Definition val hints → Allowed W K P_proj AllowNat AllowStr (fun _ => False) val
  recSafeRhs : ∀ n d np ni nm nmin rules k ind r, W.decl n = some d → d.Safe → K n →
      d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val →
      Allowed W K P_proj AllowNat AllowStr (fun _ => False) r.rhs
  recOwner : ∀ n d np ni nm nmin rules k ind, W.decl n = some d →
      d.kind = .Recursor np ni nm nmin rules k ind → P_proj ind
  recUnsafeShape : ∀ n d np ni nm nmin rules k ind r, W.decl n = some d → ¬ d.Safe →
      d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val →
      PhysRuleShape W np.val nm.val nmin.val r.nfields.val r.rhs
  recKZero : ∀ n d np ni nm nmin rules ind r, W.decl n = some d →
      d.kind = .Recursor np ni nm nmin rules true ind → r ∈ rules.val →
      r.nfields.val = 0
  knownAllowed :
      (∀ n, W.known.nat = some n → SafeAllowed W K n) ∧
      (∀ n, W.known.nat_zero = some n → SafeAllowed W K n) ∧
      (∀ n, W.known.nat_succ = some n → SafeAllowed W K n) ∧
      (∀ n, W.known.bool_true = some n → SafeAllowed W K n) ∧
      (∀ n, W.known.bool_false = some n → SafeAllowed W K n)
  strAllowed : AllowStr →
      (∀ n, W.known.string = some n → SafeAllowed W K n) ∧
      (∀ n, W.known.string_of_list = some n → SafeAllowed W K n) ∧
      (∀ n, W.known.char_ = some n → SafeAllowed W K n) ∧
      (∀ n, W.known.char_of_nat = some n → SafeAllowed W K n) ∧
      (∀ n, W.known.list_nil = some n → SafeAllowed W K n) ∧
      (∀ n, W.known.list_cons = some n → SafeAllowed W K n)
  strToNat : AllowStr → AllowNat
  nativeToNat : ∀ n, SafeAllowed W K n → W.ClassIs n .Definition → W.authorized n → AllowNat
  natSuccNotSingleCtor : AllowNat ∨
      ∀ ind d np ni ctors rec refl nst all res idx ctor,
        W.decl ind = some d →
        d.kind = .Inductive np ni ctors rec refl nst all res idx →
        ctors.val.length = 1 → ctors.val[0]? = some ctor → W.known.nat_succ ≠ some ctor

/-- Full world closure invariant for two-colored cone taint, extending `ConeEvalWorld` at
`P_proj := fun _ => True` with declaration-type closure for `infer .full`. -/
structure ConeWorld (W : World) (K : U32 → Prop) (AllowNat AllowStr : Prop) : Prop
    extends ConeEvalWorld W K (fun _ => True) AllowNat AllowStr where
  declTy : ∀ n d, W.decl n = some d → d.Safe → K n →
      ConstAllowed W K AllowNat AllowStr (fun _ => False) d.ty
  indCtorAllowed : ∀ n d np ni ctors rec refl nst all res idx ctor, W.decl n = some d → d.Safe → K n →
      d.kind = .Inductive np ni ctors rec refl nst all res idx → ctors.val = [ctor] →
      SafeDecl W ctor ∧ K ctor



/-! ### Two-colored value predicate `GoodVal` -/

/-- Spine predicate for a constant head `n`:
- for an unsafe recursor, every argument outside the `ni` index positions must satisfy `GoodVal`;
- for every other constant head, every argument must satisfy `GoodVal`. -/
def RecSpineIdxOK (W : World) (n : U32) (j : Nat) : Prop :=
  ∀ d np ni nm nmin rules k ind,
    W.decl n = some d → ¬ d.Safe → d.kind = .Recursor np ni nm nmin rules k ind →
    j < np.val + nm.val + nmin.val ∨ np.val + nm.val + nmin.val + ni.val ≤ j

mutual
/-- Cone taint invariant for a neutral head. -/
def GoodHead (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop) : CHead → Prop
  | .rigid _ ty => GoodVal W K P_proj AllowNat AllowStr F ty
  | .loc _ idx ty val => F idx ∧ GoodVal W K P_proj AllowNat AllowStr F ty ∧ ∀ e, val = some e → Allowed W K P_proj AllowNat AllowStr F e
  | .const n _ _ => EvalAllowed W K AllowNat n
  | .proj o _ recv => (EvalAllowed W K AllowNat o ∨ P_proj o) ∧ GoodVal W K P_proj AllowNat AllowStr F recv
  | .stuck fn => GoodVal W K P_proj AllowNat AllowStr F fn
  | .letVal v ty => GoodVal W K P_proj AllowNat AllowStr F v ∧ GoodVal W K P_proj AllowNat AllowStr F ty

/-- Cone taint invariant for a semantic NbE value. -/
def GoodVal (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop) : CVal → Prop
  | .neutral h args =>
      GoodHead W K P_proj AllowNat AllowStr F h ∧
      match h with
      | .const n _ _ => GoodRecSpine W K P_proj AllowNat AllowStr F (RecSpineIdxOK W n) 0 args
      | _ => GoodSpine W K P_proj AllowNat AllowStr F args
  | .lam d (.mk _ cs) b =>
      (Allowed W K P_proj AllowNat AllowStr F d ∧ Allowed W K P_proj AllowNat AllowStr F b ∧
        GoodCellsFor W K P_proj AllowNat AllowStr F (fun k => ¬ Avoids W d k) 0 cs ∧
        GoodCellsFor W K P_proj AllowNat AllowStr F (fun k => ¬ Avoids W b (k + 1)) 0 cs) ∨
      (∃ k outerArgs fvar xargs, TaintedIHNode W b k outerArgs fvar xargs ∧
        (∀ a ∈ outerArgs, ∃ j : U32, W.node a = some (.Bound j) ∧ k + 1 ≤ j.val) ∧
        (∃ fj : U32, W.node fvar = some (.Bound fj) ∧ k + 1 ≤ fj.val) ∧
        GoodCellsFor W K P_proj AllowNat AllowStr F (TaintedCellUsed W (k + 1) outerArgs fvar xargs) 0 cs)
  | .pi d (.mk _ cs) b =>
      Allowed W K P_proj AllowNat AllowStr F d ∧ Allowed W K P_proj AllowNat AllowStr F b ∧
      GoodCellsFor W K P_proj AllowNat AllowStr F (fun k => ¬ Avoids W d k) 0 cs ∧
      GoodCellsFor W K P_proj AllowNat AllowStr F (fun k => ¬ Avoids W b (k + 1)) 0 cs
  | .lamType _ _ _ => False
  | .sort _ => True
  | .nat _ => AllowNat
  | .str _ => AllowStr
  | .unused => True

/-- Cone taint invariant for every argument in a neutral spine. -/
def GoodSpine (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop) : List CVal → Prop
  | [] => True
  | a :: rest => GoodVal W K P_proj AllowNat AllowStr F a ∧ GoodSpine W K P_proj AllowNat AllowStr F rest

/-- Cone taint invariant for a recursor's spine arguments. -/
def GoodRecSpine (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop)
    (P : Nat → Prop) : Nat → List CVal → Prop
  | _, [] => True
  | j, a :: rest => (P j → GoodVal W K P_proj AllowNat AllowStr F a) ∧ GoodRecSpine W K P_proj AllowNat AllowStr F P (j + 1) rest

/-- Cone taint invariant for every environment cell referenced by a term. -/
def GoodCellsFor (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop)
    (P : Nat → Prop) : Nat → List (Option CVal) → Prop
  | _, [] => True
  | k, none :: rest => GoodCellsFor W K P_proj AllowNat AllowStr F P (k + 1) rest
  | k, some a :: rest => (P k → GoodVal W K P_proj AllowNat AllowStr F a) ∧ GoodCellsFor W K P_proj AllowNat AllowStr F P (k + 1) rest
end

/-- Parameterized local-table invariant for `ConeTaint`: every `F`-allowed local has `GoodVal` type
and `Allowed` optional let-value. -/
def LocalsAllowedFor (W : World) (T : LocalTable) (c : Nat) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop)
    (F : Nat → Prop) : Prop :=
  ∀ lid l, T c lid = some l → F l.index →
    GoodVal W K P_proj AllowNat AllowStr F l.ty ∧ ∀ e, l.value = some e → Allowed W K P_proj AllowNat AllowStr F e

/-- Local-table invariant for `ConeTaint` at `P_proj := fun _ => True`. -/
abbrev LocalsAllowed (W : World) (T : LocalTable) (c : Nat) (K : U32 → Prop) (AllowNat AllowStr : Prop)
    (F : Nat → Prop) : Prop :=
  LocalsAllowedFor W T c K (fun _ => True) AllowNat AllowStr F

/-- Environment whose every populated cell is a `.rigidVar` with a `GoodVal` domain (the shape of
`σ` throughout `infer .full` on a let-free term). -/
private def RigidGoodEnv (W : World) (K : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop) (σ : CEnv) : Prop :=
  ∀ i v, σ.cell i = some v → ∃ k d, v = .rigidVar k d ∧ GoodVal W K (fun _ => True) AllowNat AllowStr F d

/-- Cone taint invariant for an evaluation environment at a term. -/
def GoodEnvFor (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop)
    (e : U32) (σ : CEnv) : Prop :=
  GoodCellsFor W K P_proj AllowNat AllowStr F (fun k => ¬ Avoids W e k) 0 σ.cells

/-- Cone taint invariant for an evaluation environment at a binder body. -/
def GoodEnvForBody (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop)
    (b : U32) (σ : CEnv) : Prop :=
  GoodCellsFor W K P_proj AllowNat AllowStr F (fun k => ¬ Avoids W b (k + 1)) 0 σ.cells

/-! ### Basic spine, cell, and environment lemmas -/

theorem goodSpine_iff {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop} :
    ∀ {xs : List CVal}, GoodSpine W K P_proj AllowNat AllowStr F xs ↔ ∀ a ∈ xs, GoodVal W K P_proj AllowNat AllowStr F a
  | [] => by simp [GoodSpine]
  | a :: rest => by simp [GoodSpine, goodSpine_iff]

/-- Pointwise characterization of `GoodRecSpine`. -/
theorem goodRecSpine_iff {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {P : Nat → Prop} : ∀ {j : Nat} {xs : List CVal},
    GoodRecSpine W K P_proj AllowNat AllowStr F P j xs ↔
      ∀ i a, xs[i]? = some a → P (j + i) → GoodVal W K P_proj AllowNat AllowStr F a
  | _, [] => by simp [GoodRecSpine]
  | j, a :: rest => by
    simp only [GoodRecSpine, goodRecSpine_iff]
    constructor
    · rintro ⟨ha, hrest⟩ i v hg hp
      cases i with
      | zero => simp at hg; subst hg; exact ha (by simpa using hp)
      | succ i => exact hrest i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h
      refine ⟨fun hp => h 0 a rfl (by simpa using hp), fun i v hg hp =>
        h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)⟩

private theorem goodCellsFor_iff {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {P : Nat → Prop} : ∀ {k : Nat} {cs : List (Option CVal)},
    GoodCellsFor W K P_proj AllowNat AllowStr F P k cs ↔
      ∀ i v, cs[i]? = some (some v) → P (k + i) → GoodVal W K P_proj AllowNat AllowStr F v
  | _, [] => by simp [GoodCellsFor]
  | k, none :: cs => by
    simp only [GoodCellsFor, goodCellsFor_iff]
    constructor
    · intro h i v hg hp
      cases i with
      | zero => simp at hg
      | succ i => exact h i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h i v hg hp
      exact h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
  | k, some a :: cs => by
    simp only [GoodCellsFor, goodCellsFor_iff]
    constructor
    · rintro ⟨ha, hcs⟩ i v hg hp
      cases i with
      | zero => simp at hg; subst hg; exact ha (by simpa using hp)
      | succ i => exact hcs i v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)
    · intro h
      refine ⟨fun hp => h 0 a rfl (by simpa using hp), fun i v hg hp =>
        h (i + 1) v hg (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp)⟩

private theorem goodEnvFor_iff {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e : U32} {σ : CEnv} :
    GoodEnvFor W K P_proj AllowNat AllowStr F e σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W e i → GoodVal W K P_proj AllowNat AllowStr F v := by
  cases σ with | mk s cs =>
  simp only [GoodEnvFor, goodCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
  constructor
  · intro h i v hc hna
    cases hg : cs[i]? with
    | none => simp [hg] at hc
    | some oc =>
      cases oc with
      | none => simp [hg] at hc
      | some w => simp [hg] at hc; subst hc; exact h i w hg hna
  · intro h i v hg hna
    exact h i v (by simp [hg]) hna

private theorem goodEnvForBody_iff {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {b : U32} {σ : CEnv} :
    GoodEnvForBody W K P_proj AllowNat AllowStr F b σ ↔
      ∀ i v, σ.cell i = some v → ¬ Avoids W b (i + 1) → GoodVal W K P_proj AllowNat AllowStr F v := by
  cases σ with | mk s cs =>
  simp only [GoodEnvForBody, goodCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
  constructor
  · intro h i v hc hna
    cases hg : cs[i]? with
    | none => simp [hg] at hc
    | some oc =>
      cases oc with
      | none => simp [hg] at hc
      | some w => simp [hg] at hc; subst hc; exact h i w hg hna
  · intro h i v hg hna
    exact h i v (by simp [hg]) hna

private theorem goodCellsFor_cell_iff {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {P : Nat → Prop} {σ : CEnv} :
    GoodCellsFor W K P_proj AllowNat AllowStr F P 0 σ.cells ↔
      ∀ i v, σ.cell i = some v → P i → GoodVal W K P_proj AllowNat AllowStr F v := by
  cases σ with | mk s cs =>
  simp only [goodCellsFor_iff, Nat.zero_add, CEnv.cell, CEnv.cells]
  constructor
  · intro h i v hc hp
    cases hg : cs[i]? with
    | none => simp [hg] at hc
    | some oc =>
      cases oc with
      | none => simp [hg] at hc
      | some w => simp [hg] at hc; subst hc; exact h i w hg hp
  · intro h i v hg hp
    exact h i v (by simp [hg]) hp

/-- The empty evaluation environment satisfies `GoodEnvFor` at any term. -/
theorem goodEnvFor_empty (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop) (e : U32) :
    GoodEnvFor W K P_proj AllowNat AllowStr F e CEnv.empty := trivial

private theorem goodEnvFor_of_isRoot {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e : U32} {σ : CEnv} {ps : List U32} {us : List Lvl} (h : σ.IsRoot ps us) :
    GoodEnvFor W K P_proj AllowNat AllowStr F e σ := by
  cases σ with | mk s cs =>
  have : cs = [] := h.1
  subst this; trivial

private theorem goodEnvFor_push {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {b : U32} {σ : CEnv} {a : CVal}
    (hσ : GoodEnvForBody W K P_proj AllowNat AllowStr F b σ) (ha : GoodVal W K P_proj AllowNat AllowStr F a) :
    GoodEnvFor W K P_proj AllowNat AllowStr F b (σ.push a) :=
  goodEnvFor_iff.mpr fun i v hc hna => by
    cases i with
    | zero =>
      cases σ; simp [CEnv.push, CEnv.cell, CEnv.cells] at hc; subst hc; exact ha
    | succ i =>
      cases σ
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
      exact (goodEnvForBody_iff.mp hσ) i v (by simpa [CEnv.cell, CEnv.cells] using hc) hna

private theorem goodEnvFor_agree {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e : U32} {σ' σ : CEnv} (ha : Agree W e σ' σ) (hσ : GoodEnvFor W K P_proj AllowNat AllowStr F e σ) :
    GoodEnvFor W K P_proj AllowNat AllowStr F e σ' :=
  goodEnvFor_iff.mpr fun i v hc hna => by
    have heq := ha.2 i hna
    exact (goodEnvFor_iff.mp hσ) i v (heq.symm.trans hc) hna

private theorem goodSpine_append {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {xs ys : List CVal} (hx : GoodSpine W K P_proj AllowNat AllowStr F xs) (hy : GoodSpine W K P_proj AllowNat AllowStr F ys) :
    GoodSpine W K P_proj AllowNat AllowStr F (xs ++ ys) :=
  goodSpine_iff.mpr fun a ha => by
    rcases List.mem_append.mp ha with h | h
    · exact (goodSpine_iff.mp hx) a h
    · exact (goodSpine_iff.mp hy) a h

private theorem goodSpine_drop {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {xs : List CVal} (hx : GoodSpine W K P_proj AllowNat AllowStr F xs) (n : Nat) :
    GoodSpine W K P_proj AllowNat AllowStr F (xs.drop n) :=
  goodSpine_iff.mpr fun a ha => (goodSpine_iff.mp hx) a (List.mem_of_mem_drop ha)

private theorem goodSpine_take {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {xs : List CVal} (hx : GoodSpine W K P_proj AllowNat AllowStr F xs) (n : Nat) :
    GoodSpine W K P_proj AllowNat AllowStr F (xs.take n) :=
  goodSpine_iff.mpr fun a ha => (goodSpine_iff.mp hx) a (List.mem_of_mem_take ha)

private theorem goodRecSpine_snoc {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {P : Nat → Prop} {xs : List CVal} {a : CVal}
    (hx : GoodRecSpine W K P_proj AllowNat AllowStr F P 0 xs) (ha : GoodVal W K P_proj AllowNat AllowStr F a) :
    GoodRecSpine W K P_proj AllowNat AllowStr F P 0 (xs ++ [a]) :=
  goodRecSpine_iff.mpr fun i v hg hp => by
    by_cases hi : i < xs.length
    · rw [List.getElem?_append_left hi] at hg
      exact (goodRecSpine_iff.mp hx) i v hg hp
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hg
      cases hsub : i - xs.length with
      | zero =>
        rw [hsub] at hg; simp at hg; subst hg; exact ha
      | succ k =>
        rw [hsub] at hg; simp at hg

private theorem goodVal_of_nonRec_const {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {n : U32} {us : List Lvl} {cls : nbe.Class} {args : List CVal}
    (hv : GoodVal W K P_proj AllowNat AllowStr F (.neutral (.const n us cls) args))
    (hnonrec : ∀ d np ni nm nmin rules k ind,
      W.decl n = some d → ¬ d.Safe → d.kind ≠ .Recursor np ni nm nmin rules k ind) :
    GoodSpine W K P_proj AllowNat AllowStr F args :=
  goodSpine_iff.mpr fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact (goodRecSpine_iff.mp hv.2) i _ (List.getElem?_eq_getElem hi) fun d np ni nm nmin rules k ind hd hns hk =>
      absurd hk (hnonrec d np ni nm nmin rules k ind hd hns)

/-- A safe constant head forms a `GoodVal`. -/
theorem goodVal_of_safe_const {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {n : U32} {us : List Lvl} {cls : nbe.Class} {args : List CVal}
    (hv : GoodVal W K P_proj AllowNat AllowStr F (.neutral (.const n us cls) args))
    (hsafe : SafeDecl W n) :
    GoodSpine W K P_proj AllowNat AllowStr F args :=
  goodVal_of_nonRec_const hv fun d _ _ _ _ _ _ _ hd hns => by
    obtain ⟨d', hd', hs'⟩ := hsafe
    rw [hd] at hd'; cases hd'; exact absurd hs' hns

private theorem goodVal_of_ctor_const {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {n : U32} {us : List Lvl} {cls : nbe.Class} {args : List CVal} {cd : DeclInfo} {cp : U32} {cparams cf : Usize}
    (hv : GoodVal W K P_proj AllowNat AllowStr F (.neutral (.const n us cls) args))
    (hd : W.decl n = some cd) (hk : cd.kind = .Constructor cp cparams cf) :
    GoodSpine W K P_proj AllowNat AllowStr F args :=
  goodVal_of_nonRec_const hv fun d _ _ _ _ _ _ _ hd' _ hk' => by
    rw [hd] at hd'; cases hd'; rw [hk] at hk'; cases hk'

private theorem goodVal_of_classIs_nonRec {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {n : U32} {us : List Lvl} {cls : nbe.Class} {args : List CVal}
    (hv : GoodVal W K P_proj AllowNat AllowStr F (.neutral (.const n us cls) args))
    (hcls : W.ClassIs n cls) (hne : cls ≠ .Recursor) :
    GoodSpine W K P_proj AllowNat AllowStr F args :=
  goodVal_of_nonRec_const hv fun d _ _ _ _ _ _ _ hd _ hk => by
    have hcl := hcls.1
    simp only [World.cls, classOf, hd, hk] at hcl
    exact hne hcl.symm

private theorem goodVal_named {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {n : U32} {us : List Lvl} {v : CVal} (hn : W.Named n us v) (ha : EvalAllowed W K AllowNat n) :
    GoodVal W K P_proj AllowNat AllowStr F v := by
  obtain ⟨cls, _, rfl⟩ := hn
  exact ⟨ha, trivial⟩

/-! ### `Avoids` helpers for `LamsTo`, `PhysApps`, and `ConstAllowed` -/

private theorem not_avoids_bound {W : World} {e : U32} {j : U32} (hn : W.node e = some (.Bound j)) :
    ¬ Avoids W e j.val := fun hav => by
  cases hav with
  | bound hb hne => rw [hn] at hb; cases hb; exact hne rfl
  | _ => simp_all

private theorem not_avoids_physApps_head {W : World} {f : U32} {args : List U32} {e : U32} {i : Nat}
    (hp : PhysApps W.node f args e) (hf : ¬ Avoids W f i) : ¬ Avoids W e i := by
  induction hp with
  | nil => exact hf
  | snoc _ happ ih =>
    intro hav
    cases hav with
    | app hb ha _ => rw [happ] at hb; cases hb; exact ih ha
    | _ => simp_all

private theorem not_avoids_physApps_arg {W : World} {f : U32} {args : List U32} {e : U32} {i : Nat}
    (hp : PhysApps W.node f args e) {a : U32} (ha : a ∈ args) (hna : ¬ Avoids W a i) :
    ¬ Avoids W e i := by
  induction hp with
  | nil => cases ha
  | snoc _ happ ih =>
    intro hav
    cases hav with
    | app hb hf ha' =>
      rw [happ] at hb; cases hb
      rcases List.mem_append.mp ha with hmem | hmem
      · exact ih hmem hf
      · simp only [List.mem_singleton] at hmem; subst hmem; exact hna ha'
    | _ => simp_all

private theorem not_avoids_lamsTo {W : World} : ∀ {k : Nat} {e body : U32} {i : Nat},
    LamsTo W e k body → ¬ Avoids W body (i + k) → ¬ Avoids W e i
  | 0, _, _, _, .zero, h => h
  | k + 1, _, _, i, .succ hlam hl, h => by
    intro hav
    cases hav with
    | lam hb _ hbody =>
      rw [hlam] at hb; cases hb
      exact not_avoids_lamsTo hl (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h) hbody
    | _ => simp_all

private theorem not_avoids_taintedIH {W : World} {e : U32} {xlen : Nat} {outerArgs : List U32}
    {fvar : U32} {xargs : List U32} {i : Nat}
    (ht : TaintedIHNode W e xlen outerArgs fvar xargs)
    (hu : TaintedCellUsed W xlen outerArgs fvar xargs i) :
    ¬ Avoids W e i := by
  obtain ⟨body, hd, target, us, idxArgs, fieldArg, td, tnp, tni, tnm, tnmin, trules, tk, tind,
    hl, hp, _, _, _, _, _, _, _, hpf, _, _⟩ := ht
  refine not_avoids_lamsTo hl ?_
  rcases hu with ⟨a, ha, j, hna, hge, rfl⟩ | ⟨fj, hnf, hge, rfl⟩ | ⟨xa, hxa, xj, hnx, hge, rfl⟩
  · have hjeq : j.val - xlen + xlen = j.val := by omega
    rw [hjeq]
    exact not_avoids_physApps_arg hp (List.mem_append_left _ (List.mem_append_left _ ha)) (not_avoids_bound hna)
  · have hjeq : fj.val - xlen + xlen = fj.val := by omega
    rw [hjeq]
    exact not_avoids_physApps_arg hp (List.mem_append_right _ List.mem_cons_self)
      (not_avoids_physApps_head hpf (not_avoids_bound hnf))
  · have hjeq : xj.val - xlen + xlen = xj.val := by omega
    rw [hjeq]
    exact not_avoids_physApps_arg hp (List.mem_append_right _ List.mem_cons_self)
      (not_avoids_physApps_arg hpf hxa (not_avoids_bound hnx))

/-- `ConstAllowed` is monotone in the free-variable predicate. -/
theorem constAllowed_mono_free {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F₁ F₂ : Nat → Prop}
    {e : U32} (hsub : ∀ i, F₁ i → F₂ i) (h : ConstAllowed W K AllowNat AllowStr F₁ e) :
    ConstAllowed W K AllowNat AllowStr F₂ e :=
  ⟨h.1, fun i hi => hsub i (h.2.1 i hi), h.2.2⟩

private theorem constAllowed_bound (W : World) (K : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop)
    {e j : U32} (hn : W.node e = some (.Bound j)) : ConstAllowed W K AllowNat AllowStr F e :=
  ⟨fun _ hc => by cases hc <;> simp_all,
   fun _ hf => by cases hf <;> simp_all,
   fun hnat => by cases hnat <;> simp_all,
   fun hs => by cases hs <;> simp_all⟩

private theorem constAllowed_physApps_bound {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {f : U32} {args : List U32} {e : U32}
    (hp : PhysApps W.node f args e) (hf : ∃ fj, W.node f = some (.Bound fj))
    (hargs : ∀ a ∈ args, ∃ aj, W.node a = some (.Bound aj)) :
    ConstAllowed W K AllowNat AllowStr F e := by
  induction hp with
  | nil => obtain ⟨fj, hfj⟩ := hf; exact constAllowed_bound W K AllowNat AllowStr F hfj
  | snoc _ happ ih =>
    have h1 := ih (fun a ha => hargs a (List.mem_append_left _ ha))
    obtain ⟨aj, haj⟩ := hargs _ (List.mem_append_right _ List.mem_cons_self)
    have h2 := constAllowed_bound W K AllowNat AllowStr F haj
    refine ⟨fun c hc => ?_, fun i hi => ?_, fun hnat => ?_, fun hs => ?_⟩
    · cases hc with
      | appL h' hc' => rw [happ] at h'; cases h'; exact h1.1 c hc'
      | appR h' hc' => rw [happ] at h'; cases h'; exact h2.1 c hc'
      | _ => simp_all
    · cases hi with
      | appL h' hi' => rw [happ] at h'; cases h'; exact h1.2.1 i hi'
      | appR h' hi' => rw [happ] at h'; cases h'; exact h2.2.1 i hi'
      | _ => simp_all
    · cases hnat with
      | appL h' hn' => rw [happ] at h'; cases h'; exact h1.2.2.1 hn'
      | appR h' hn' => rw [happ] at h'; cases h'; exact h2.2.2.1 hn'
      | _ => simp_all
    · cases hs with
      | appL h' hs' => rw [happ] at h'; cases h'; exact h1.2.2.2 hs'
      | appR h' hs' => rw [happ] at h'; cases h'; exact h2.2.2.2 hs'
      | _ => simp_all

private theorem goodEnvFor_physApps_bound {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {f : U32} {args : List U32} {e : U32} {σ : CEnv}
    (hp : PhysApps W.node f args e)
    (hf : ∃ fj : U32, W.node f = some (.Bound fj) ∧ ∀ v, σ.cell fj.val = some v → GoodVal W K P_proj AllowNat AllowStr F v)
    (hargs : ∀ a ∈ args, ∃ aj : U32, W.node a = some (.Bound aj) ∧ ∀ v, σ.cell aj.val = some v → GoodVal W K P_proj AllowNat AllowStr F v) :
    GoodEnvFor W K P_proj AllowNat AllowStr F e σ := by
  induction hp with
  | nil =>
    obtain ⟨fj, hfj, hgv⟩ := hf
    refine goodEnvFor_iff.mpr fun i v hc hna => ?_
    have hieq : i = fj.val := by
      by_contra hne
      exact hna (.bound hfj (Ne.symm hne))
    rw [hieq] at hc
    exact hgv v hc
  | @snoc _ _ e1 _ _ happ ih =>
    have h1 := ih (fun a ha => hargs a (List.mem_append_left _ ha))
    obtain ⟨aj, haj, hgva⟩ := hargs _ (List.mem_append_right _ List.mem_cons_self)
    refine goodEnvFor_iff.mpr fun i v hc hna => ?_
    by_cases h1a : Avoids W e1 i
    · have h2a : ¬ Avoids W _ i := fun h2 => hna (.app happ h1a h2)
      have hieq : i = aj.val := by
        by_contra hne
        exact h2a (.bound haj (Ne.symm hne))
      rw [hieq] at hc
      exact hgva v hc
    · exact (goodEnvFor_iff.mp h1) i v hc h1a

private theorem constAllowed_app {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e f a : U32} (hn : W.node e = some (.App f a)) (h : ConstAllowed W K AllowNat AllowStr F e) :
    ConstAllowed W K AllowNat AllowStr F f ∧ ConstAllowed W K AllowNat AllowStr F a :=
  ⟨⟨fun c hc => h.1 c (.appL hn hc), fun i hi => h.2.1 i (.appL hn hi), fun hnat => h.2.2.1 (.appL hn hnat), fun hs => h.2.2.2 (.appL hn hs)⟩,
   ⟨fun c hc => h.1 c (.appR hn hc), fun i hi => h.2.1 i (.appR hn hi), fun hnat => h.2.2.1 (.appR hn hnat), fun hs => h.2.2.2 (.appR hn hs)⟩⟩

private theorem constAllowed_lam {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e d b : U32} (hn : W.node e = some (.Lam d b)) (h : ConstAllowed W K AllowNat AllowStr F e) :
    ConstAllowed W K AllowNat AllowStr F d ∧ ConstAllowed W K AllowNat AllowStr F b :=
  ⟨⟨fun c hc => h.1 c (.lamDom hn hc), fun i hi => h.2.1 i (.lamDom hn hi), fun hnat => h.2.2.1 (.lamDom hn hnat), fun hs => h.2.2.2 (.lamDom hn hs)⟩,
   ⟨fun c hc => h.1 c (.lamBody hn hc), fun i hi => h.2.1 i (.lamBody hn hi), fun hnat => h.2.2.1 (.lamBody hn hnat), fun hs => h.2.2.2 (.lamBody hn hs)⟩⟩

private theorem constAllowed_pi {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e d b : U32} (hn : W.node e = some (.Pi d b)) (h : ConstAllowed W K AllowNat AllowStr F e) :
    ConstAllowed W K AllowNat AllowStr F d ∧ ConstAllowed W K AllowNat AllowStr F b :=
  ⟨⟨fun c hc => h.1 c (.piDom hn hc), fun i hi => h.2.1 i (.piDom hn hi), fun hnat => h.2.2.1 (.piDom hn hnat), fun hs => h.2.2.2 (.piDom hn hs)⟩,
   ⟨fun c hc => h.1 c (.piBody hn hc), fun i hi => h.2.1 i (.piBody hn hi), fun hnat => h.2.2.1 (.piBody hn hnat), fun hs => h.2.2.2 (.piBody hn hs)⟩⟩

private theorem constAllowed_let {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e t v b : U32} (hn : W.node e = some (.Let t v b)) (h : ConstAllowed W K AllowNat AllowStr F e) :
    ConstAllowed W K AllowNat AllowStr F t ∧ ConstAllowed W K AllowNat AllowStr F v ∧ ConstAllowed W K AllowNat AllowStr F b :=
  ⟨⟨fun c hc => h.1 c (.letTy hn hc), fun i hi => h.2.1 i (.letTy hn hi), fun hnat => h.2.2.1 (.letTy hn hnat), fun hs => h.2.2.2 (.letTy hn hs)⟩,
   ⟨fun c hc => h.1 c (.letVal hn hc), fun i hi => h.2.1 i (.letVal hn hi), fun hnat => h.2.2.1 (.letVal hn hnat), fun hs => h.2.2.2 (.letVal hn hs)⟩,
   ⟨fun c hc => h.1 c (.letBody hn hc), fun i hi => h.2.1 i (.letBody hn hi), fun hnat => h.2.2.1 (.letBody hn hnat), fun hs => h.2.2.2 (.letBody hn hs)⟩⟩

private theorem constAllowed_proj {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e o idx r : U32} (hn : W.node e = some (.Proj o idx r)) (h : ConstAllowed W K AllowNat AllowStr F e) :
    ConstAllowed W K AllowNat AllowStr F r :=
  ⟨fun c hc => h.1 c (.projRecv hn hc), fun i hi => h.2.1 i (.projRecv hn hi), fun hnat => h.2.2.1 (.projRecv hn hnat), fun hs => h.2.2.2 (.projRecv hn hs)⟩

private theorem allowed_mono_free {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F₁ F₂ : Nat → Prop}
    {e : U32} (hsub : ∀ i, F₁ i → F₂ i) (h : Allowed W K P_proj AllowNat AllowStr F₁ e) :
    Allowed W K P_proj AllowNat AllowStr F₂ e :=
  ⟨constAllowed_mono_free hsub h.1, h.2⟩

private theorem allowed_bound (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop)
    {e j : U32} (hn : W.node e = some (.Bound j)) : Allowed W K P_proj AllowNat AllowStr F e :=
  ⟨constAllowed_bound W K AllowNat AllowStr F hn, fun _ hc => by cases hc <;> simp_all⟩

private theorem allowed_physApps_bound {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {f : U32} {args : List U32} {e : U32}
    (hp : PhysApps W.node f args e) (hf : ∃ fj, W.node f = some (.Bound fj))
    (hargs : ∀ a ∈ args, ∃ aj, W.node a = some (.Bound aj)) :
    Allowed W K P_proj AllowNat AllowStr F e := by
  refine ⟨constAllowed_physApps_bound hp hf hargs, ?_⟩
  induction hp with
  | nil => obtain ⟨fj, hfj⟩ := hf; exact (allowed_bound W K P_proj AllowNat AllowStr F hfj).2
  | snoc _ happ ih =>
    have h1 := ih (fun a ha => hargs a (List.mem_append_left _ ha))
    obtain ⟨aj, haj⟩ := hargs _ (List.mem_append_right _ List.mem_cons_self)
    intro c hc
    cases hc with
    | appL h' hc' => rw [happ] at h'; cases h'; exact h1 c hc'
    | appR h' hc' => rw [happ] at h'; cases h'; exact (allowed_bound W K P_proj AllowNat AllowStr F haj).2 c hc'
    | _ => simp_all

private theorem allowed_app {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e f a : U32} (hn : W.node e = some (.App f a)) (h : Allowed W K P_proj AllowNat AllowStr F e) :
    Allowed W K P_proj AllowNat AllowStr F f ∧ Allowed W K P_proj AllowNat AllowStr F a :=
  ⟨⟨(constAllowed_app hn h.1).1, fun c hc => h.2 c (.appL hn hc)⟩,
   ⟨(constAllowed_app hn h.1).2, fun c hc => h.2 c (.appR hn hc)⟩⟩

private theorem allowed_lam {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e d b : U32} (hn : W.node e = some (.Lam d b)) (h : Allowed W K P_proj AllowNat AllowStr F e) :
    Allowed W K P_proj AllowNat AllowStr F d ∧ Allowed W K P_proj AllowNat AllowStr F b :=
  ⟨⟨(constAllowed_lam hn h.1).1, fun c hc => h.2 c (.lamDom hn hc)⟩,
   ⟨(constAllowed_lam hn h.1).2, fun c hc => h.2 c (.lamBody hn hc)⟩⟩

private theorem allowed_pi {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e d b : U32} (hn : W.node e = some (.Pi d b)) (h : Allowed W K P_proj AllowNat AllowStr F e) :
    Allowed W K P_proj AllowNat AllowStr F d ∧ Allowed W K P_proj AllowNat AllowStr F b :=
  ⟨⟨(constAllowed_pi hn h.1).1, fun c hc => h.2 c (.piDom hn hc)⟩,
   ⟨(constAllowed_pi hn h.1).2, fun c hc => h.2 c (.piBody hn hc)⟩⟩

private theorem allowed_let {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e t v b : U32} (hn : W.node e = some (.Let t v b)) (h : Allowed W K P_proj AllowNat AllowStr F e) :
    Allowed W K P_proj AllowNat AllowStr F t ∧ Allowed W K P_proj AllowNat AllowStr F v ∧ Allowed W K P_proj AllowNat AllowStr F b :=
  ⟨⟨(constAllowed_let hn h.1).1, fun c hc => h.2 c (.letTy hn hc)⟩,
   ⟨(constAllowed_let hn h.1).2.1, fun c hc => h.2 c (.letVal hn hc)⟩,
   ⟨(constAllowed_let hn h.1).2.2, fun c hc => h.2 c (.letBody hn hc)⟩⟩

private theorem allowed_proj {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e o idx r : U32} (hn : W.node e = some (.Proj o idx r)) (h : Allowed W K P_proj AllowNat AllowStr F e) :
    (EvalAllowed W K AllowNat o ∨ P_proj o) ∧ Allowed W K P_proj AllowNat AllowStr F r :=
  ⟨h.2 o (.projOwner hn), ⟨constAllowed_proj hn h.1, fun c hc => h.2 c (.projRecv hn hc)⟩⟩

private theorem goodEnvFor_appL {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e f a : U32} {σ : CEnv} (hn : W.node e = some (.App f a)) (hσ : GoodEnvFor W K P_proj AllowNat AllowStr F e σ) :
    GoodEnvFor W K P_proj AllowNat AllowStr F f σ :=
  goodEnvFor_iff.mpr fun i v hc hna =>
    (goodEnvFor_iff.mp hσ) i v hc fun hav => hna (by cases hav with | app hb hf _ => rw [hn] at hb; cases hb; exact hf | _ => simp_all)

private theorem goodEnvFor_appR {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e f a : U32} {σ : CEnv} (hn : W.node e = some (.App f a)) (hσ : GoodEnvFor W K P_proj AllowNat AllowStr F e σ) :
    GoodEnvFor W K P_proj AllowNat AllowStr F a σ :=
  goodEnvFor_iff.mpr fun i v hc hna =>
    (goodEnvFor_iff.mp hσ) i v hc fun hav => hna (by cases hav with | app hb _ ha => rw [hn] at hb; cases hb; exact ha | _ => simp_all)

private theorem goodEnvFor_lamDom {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e d b : U32} {σ : CEnv} (hn : W.node e = some (.Lam d b)) (hσ : GoodEnvFor W K P_proj AllowNat AllowStr F e σ) :
    GoodEnvFor W K P_proj AllowNat AllowStr F d σ :=
  goodEnvFor_iff.mpr fun i v hc hna =>
    (goodEnvFor_iff.mp hσ) i v hc fun hav => hna (by cases hav with | lam hb hd _ => rw [hn] at hb; cases hb; exact hd | _ => simp_all)

private theorem goodEnvFor_lamBody {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e d b : U32} {σ : CEnv} (hn : W.node e = some (.Lam d b)) (hσ : GoodEnvFor W K P_proj AllowNat AllowStr F e σ) :
    GoodEnvForBody W K P_proj AllowNat AllowStr F b σ :=
  goodEnvForBody_iff.mpr fun i v hc hna =>
    (goodEnvFor_iff.mp hσ) i v hc fun hav => hna (by cases hav with | lam hb _ hbd => rw [hn] at hb; cases hb; exact hbd | _ => simp_all)

private theorem goodEnvFor_piDom {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e d b : U32} {σ : CEnv} (hn : W.node e = some (.Pi d b)) (hσ : GoodEnvFor W K P_proj AllowNat AllowStr F e σ) :
    GoodEnvFor W K P_proj AllowNat AllowStr F d σ :=
  goodEnvFor_iff.mpr fun i v hc hna =>
    (goodEnvFor_iff.mp hσ) i v hc fun hav => hna (by cases hav with | pi hb hd _ => rw [hn] at hb; cases hb; exact hd | _ => simp_all)

private theorem goodEnvFor_piBody {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e d b : U32} {σ : CEnv} (hn : W.node e = some (.Pi d b)) (hσ : GoodEnvFor W K P_proj AllowNat AllowStr F e σ) :
    GoodEnvForBody W K P_proj AllowNat AllowStr F b σ :=
  goodEnvForBody_iff.mpr fun i v hc hna =>
    (goodEnvFor_iff.mp hσ) i v hc fun hav => hna (by cases hav with | pi hb _ hbd => rw [hn] at hb; cases hb; exact hbd | _ => simp_all)

private theorem goodEnvFor_letVal {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e t v b : U32} {σ : CEnv} (hn : W.node e = some (.Let t v b)) (hσ : GoodEnvFor W K P_proj AllowNat AllowStr F e σ) :
    GoodEnvFor W K P_proj AllowNat AllowStr F v σ :=
  goodEnvFor_iff.mpr fun i w hc hna =>
    (goodEnvFor_iff.mp hσ) i w hc fun hav => hna (by cases hav with | letE hb _ hv _ => rw [hn] at hb; cases hb; exact hv | _ => simp_all)

private theorem goodEnvFor_letBody {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e t v b : U32} {σ : CEnv} (hn : W.node e = some (.Let t v b)) (hσ : GoodEnvFor W K P_proj AllowNat AllowStr F e σ) :
    GoodEnvForBody W K P_proj AllowNat AllowStr F b σ :=
  goodEnvForBody_iff.mpr fun i w hc hna =>
    (goodEnvFor_iff.mp hσ) i w hc fun hav => hna (by cases hav with | letE hb _ _ hbd => rw [hn] at hb; cases hb; exact hbd | _ => simp_all)

private theorem goodEnvFor_proj {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e o idx r : U32} {σ : CEnv} (hn : W.node e = some (.Proj o idx r)) (hσ : GoodEnvFor W K P_proj AllowNat AllowStr F e σ) :
    GoodEnvFor W K P_proj AllowNat AllowStr F r σ :=
  goodEnvFor_iff.mpr fun i w hc hna =>
    (goodEnvFor_iff.mp hσ) i w hc fun hav => hna (by cases hav with | proj hb hr => rw [hn] at hb; cases hb; exact hr | _ => simp_all)

/-! ### Operational inversion helpers for `eval` / `applySpine` / `whnf` -/

private theorem derives_whnf_ctor_or_opaque_eq {W : World} {Δ : Ctx} {c : U32} {us : List Lvl}
    {cls : nbe.Class} {args : List CVal} {r : CVal}
    (hcls : cls = .Constructor ∨ cls = .Opaque)
    (h : Derives W Δ (.whnf (.neutral (.const c us cls) args) r)) :
    r = .neutral (.const c us cls) args ∨ (∃ k, r = .nat k ∧ W.known.nat_succ = some c) := by
  cases h with
  | whnfRefl => exact .inl rfl
  | whnfStep hst hw =>
    cases hst with
    | stepNative _ _ _ _ _ _ => rcases hcls with h | h <;> cases h
    | stepSucc hns _ _ _ _ =>
      cases hw with
      | whnfRefl => exact .inr ⟨_, rfl, hns⟩
      | whnfStep hst2 _ => cases hst2
    | stepDelta _ _ _ _ _ _ _ => rcases hcls with h | h <;> cases h
    | stepIota _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rcases hcls with h | h <;> cases h
    | stepQuot hc _ _ _ _ _ _ _ _ => rcases hcls with h | h <;> rcases hc with hc | hc <;> cases h.symm.trans hc

private theorem derives_applySpine_const_noNat {W : World} {Δ : Ctx} {c : U32} {us : List Lvl} {cls : nbe.Class}
    {base args : List CVal} {r : CVal}
    (h : Derives W Δ (.applySpine (.neutral (.const c us cls) base) args r)) :
    r = .neutral (.const c us cls) (base ++ args) := by
  induction args generalizing base with
  | nil =>
    cases h
    simp
  | cons a rest ih =>
    cases h with
    | applySpineCons hap hrest =>
      cases hap with
      | stuckApp hst => cases hst
      | neutralApp _ =>
        simpa [List.append_assoc] using ih hrest

private theorem derives_eval_physApps_rec {W : World} {Δ : Ctx} {σ : CEnv}
    {hd : U32} {target : U32} {us}
    {td : DeclInfo} {tnp tni tnm tnmin : Usize} {trules} {tk : Bool} {tind : U32}
    (hnode : W.node hd = some (.Const target us))
    (hdecl : W.decl target = some td) (hkind : td.kind = .Recursor tnp tni tnm tnmin trules tk tind) :
    ∀ {args : List U32} {e : U32} {r : CVal},
    PhysApps W.node hd args e → Derives W Δ (.eval σ e r) →
    ∃ ls cls vals, r = .neutral (.const target ls cls) vals ∧
      W.ClassFits target cls ∧
      List.Forall₂ (fun a v => Derives W Δ (.eval σ a v)) args vals
  | _, _, _, .nil, hev => by
    cases hev with
    | const hn _ hfit rfl =>
      rw [hnode] at hn; cases hn
      exact ⟨_, _, [], rfl, hfit, .nil⟩
    | _ => simp_all
  | _, _, _, .snoc hp happ, hev => by
    cases hev with
    | app hn hevf heva hap =>
      rw [happ] at hn; cases hn
      obtain ⟨ls, cls, vals, rfl, hfit, hfor⟩ := derives_eval_physApps_rec hnode hdecl hkind hp hevf
      cases hap with
      | stuckApp hst => cases hst
      | neutralApp _ =>
        have hsnoc : ∀ {xs : List U32} {ys : List CVal} {x y},
            List.Forall₂ (fun a v => Derives W Δ (.eval σ a v)) xs ys →
            Derives W Δ (.eval σ x y) →
            List.Forall₂ (fun a v => Derives W Δ (.eval σ a v)) (xs ++ [x]) (ys ++ [y]) := by
          intro xs ys x y hxy h1
          induction hxy with
          | nil => exact .cons h1 .nil
          | cons h0 _ ih => exact .cons h0 ih
        exact ⟨ls, cls, vals ++ [_], rfl, hfit, hsnoc hfor heva⟩
    | _ => simp_all

/-! ### Rule body evaluation predicates and per-case helpers -/

/-- A rule-body argument is either a bound variable whose cell in `σ` is `GoodVal`, or a
`TaintedIHNode` whose referenced cells in `σ` are `GoodVal`. -/
private def GoodRuleArg (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop)
    (σ : CEnv) (x : U32) : Prop :=
  (∃ j : U32, W.node x = some (.Bound j) ∧ ∀ v, σ.cell j.val = some v → GoodVal W K P_proj AllowNat AllowStr F v) ∨
  (∃ xlen outerArgs fvar xargs, TaintedIHNode W x xlen outerArgs fvar xargs ∧
    GoodCellsFor W K P_proj AllowNat AllowStr F (TaintedCellUsed W xlen outerArgs fvar xargs) 0 σ.cells)

/-- A rule-body prefix `PhysApps mvar xs e` where `mvar` is a `GoodVal` bound variable and
every `x ∈ xs` satisfies `GoodRuleArg`. -/
private def GoodRulePrefix (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop)
    (σ : CEnv) (e : U32) : Prop :=
  ∃ mvar xs, PhysApps W.node mvar xs e ∧
    (∃ mj : U32, W.node mvar = some (.Bound mj) ∧ ∀ v, σ.cell mj.val = some v → GoodVal W K P_proj AllowNat AllowStr F v) ∧
    (∀ x ∈ xs, GoodRuleArg W K P_proj AllowNat AllowStr F σ x)

/-- Rule-body environment readiness at `k + 1` remaining outer lambdas. -/
private def RuleLamReady (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop)
    (σ : CEnv) (b : U32) (k : Nat) : Prop :=
  ∃ body mvar fvars ihs,
    LamsTo W b k body ∧
    PhysApps W.node mvar (fvars ++ ihs) body ∧
    (∃ mj : U32, W.node mvar = some (.Bound mj) ∧
      (mj.val < k + 1 ∨ ∀ v, σ.cell (mj.val - (k + 1)) = some v → GoodVal W K P_proj AllowNat AllowStr F v)) ∧
    (∀ fv ∈ fvars, ∃ fj : U32, W.node fv = some (.Bound fj) ∧
      (fj.val < k + 1 ∨ ∀ v, σ.cell (fj.val - (k + 1)) = some v → GoodVal W K P_proj AllowNat AllowStr F v)) ∧
    (∀ ih ∈ ihs, ∃ xlen outerArgs fvar xargs, TaintedIHNode W ih xlen outerArgs fvar xargs ∧
      ∀ i, TaintedCellUsed W xlen outerArgs fvar xargs i →
        i < k + 1 ∨ ∀ v, σ.cell (i - (k + 1)) = some v → GoodVal W K P_proj AllowNat AllowStr F v)

/-- Induction motive for `derives_goodVal`: only the operational evaluation forms carry
non-trivial obligations; typing, conversion, and congruence forms are `True`. -/
private def GoodForm (W : World) (K P_proj : U32 → Prop) (AllowNat AllowStr : Prop) (F : Nat → Prop) : Form → Prop
  | .eval σ e v =>
      (Allowed W K P_proj AllowNat AllowStr F e → GoodEnvFor W K P_proj AllowNat AllowStr F e σ → GoodVal W K P_proj AllowNat AllowStr F v) ∧
      (∀ xlen outerArgs fvar xargs, TaintedIHNode W e xlen outerArgs fvar xargs →
        GoodCellsFor W K P_proj AllowNat AllowStr F (TaintedCellUsed W xlen outerArgs fvar xargs) 0 σ.cells →
        GoodVal W K P_proj AllowNat AllowStr F v) ∧
      (GoodRulePrefix W K P_proj AllowNat AllowStr F σ e → GoodVal W K P_proj AllowNat AllowStr F v)
  | .apply f a r =>
      (GoodVal W K P_proj AllowNat AllowStr F f → GoodVal W K P_proj AllowNat AllowStr F a → GoodVal W K P_proj AllowNat AllowStr F r) ∧
      (∀ d σ body, f = .lam d σ body → GoodRulePrefix W K P_proj AllowNat AllowStr F (σ.push a) body →
        GoodVal W K P_proj AllowNat AllowStr F r)
  | .applySpine f args r =>
      (GoodVal W K P_proj AllowNat AllowStr F f → GoodSpine W K P_proj AllowNat AllowStr F args → GoodVal W K P_proj AllowNat AllowStr F r) ∧
      (∀ d σ b k, f = .lam d σ b → k + 1 ≤ args.length → RuleLamReady W K P_proj AllowNat AllowStr F σ b k →
        GoodSpine W K P_proj AllowNat AllowStr F args → GoodVal W K P_proj AllowNat AllowStr F r)
  | .project s o _ r => (EvalAllowed W K AllowNat o ∨ P_proj o) → GoodVal W K P_proj AllowNat AllowStr F s → GoodVal W K P_proj AllowNat AllowStr F r
  | .strList _ _ r => AllowStr → GoodVal W K P_proj AllowNat AllowStr F r
  | .strCtor s r => GoodVal W K P_proj AllowNat AllowStr F s → GoodVal W K P_proj AllowNat AllowStr F r
  | .stringType _ _ τ => AllowStr → GoodVal W K P_proj AllowNat AllowStr F τ
  | .whnf v r => GoodVal W K P_proj AllowNat AllowStr F v → GoodVal W K P_proj AllowNat AllowStr F r
  | .step v r => GoodVal W K P_proj AllowNat AllowStr F v → GoodVal W K P_proj AllowNat AllowStr F r
  | .iotaK k _ _ m m' => GoodVal W K P_proj AllowNat AllowStr F m → k = false → GoodVal W K P_proj AllowNat AllowStr F m'
  | .iotaEta ind m m' => (EvalAllowed W K AllowNat ind ∨ P_proj ind) → GoodVal W K P_proj AllowNat AllowStr F m →
      GoodVal W K P_proj AllowNat AllowStr F m' ∨
      ∃ ctor ls cls ps0 ps, (cls = .Constructor ∨ cls = .Opaque) ∧
        (AllowNat ∨ W.known.nat_succ ≠ some ctor) ∧
        m' = .neutral (.const ctor ls cls) (ps0 ++ ps) ∧
        GoodSpine W K P_proj AllowNat AllowStr F ps ∧
        ∀ cd cp cparams cf, W.decl ctor = some cd → cd.kind = .Constructor cp cparams cf →
          ps.length = cf.val
  | .iotaLit m m' => GoodVal W K P_proj AllowNat AllowStr F m → GoodVal W K P_proj AllowNat AllowStr F m'
  | .structEta ind m r => (EvalAllowed W K AllowNat ind ∨ P_proj ind) → GoodVal W K P_proj AllowNat AllowStr F m →
      GoodVal W K P_proj AllowNat AllowStr F r ∨
      ∃ ctor ls cls ps0 ps, (cls = .Constructor ∨ cls = .Opaque) ∧
        (AllowNat ∨ W.known.nat_succ ≠ some ctor) ∧
        r = .neutral (.const ctor ls cls) (ps0 ++ ps) ∧
        GoodSpine W K P_proj AllowNat AllowStr F ps ∧
        ∀ cd cp cparams cf, W.decl ctor = some cd → cd.kind = .Constructor cp cparams cf →
          ps.length = cf.val
  | .etaFields m ind f fields acc r =>
      (EvalAllowed W K AllowNat ind ∨ P_proj ind) → GoodVal W K P_proj AllowNat AllowStr F m →
      ∀ ctor ls cls ps0 ps, acc = .neutral (.const ctor ls cls) (ps0 ++ ps) →
        GoodSpine W K P_proj AllowNat AllowStr F ps →
        GoodVal W K P_proj AllowNat AllowStr F r ∨
        ∃ ps', r = .neutral (.const ctor ls cls) (ps0 ++ ps ++ ps') ∧
          ps'.length = fields - f ∧ GoodSpine W K P_proj AllowNat AllowStr F ps'
  | .dom v D => GoodVal W K P_proj AllowNat AllowStr F v →
      (∀ d σ b, v = .lam d σ b → ¬ ∃ k o fv xa, TaintedIHNode W b k o fv xa) →
      GoodVal W K P_proj AllowNat AllowStr F D
  | .inst p a τ => GoodVal W K P_proj AllowNat AllowStr F p → GoodVal W K P_proj AllowNat AllowStr F a → GoodVal W K P_proj AllowNat AllowStr F τ
  | _ => True

private theorem taintedCells_push {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {k : Nat} {outerArgs : List U32} {fvar : U32} {xargs : List U32} {σ : CEnv} {a : CVal}
    (hσ : GoodCellsFor W K P_proj AllowNat AllowStr F (TaintedCellUsed W (k + 1) outerArgs fvar xargs) 0 σ.cells)
    (ha : GoodVal W K P_proj AllowNat AllowStr F a) :
    GoodCellsFor W K P_proj AllowNat AllowStr F (TaintedCellUsed W k outerArgs fvar xargs) 0 (σ.push a).cells := by
  refine goodCellsFor_cell_iff.mpr fun i v hc hu => ?_
  cases i with
  | zero =>
    cases σ; simp [CEnv.push, CEnv.cell, CEnv.cells] at hc; subst hc; exact ha
  | succ i =>
    cases σ
    simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
    refine (goodCellsFor_cell_iff.mp hσ) i v (by simpa [CEnv.cell, CEnv.cells] using hc) ?_
    rcases hu with ⟨x, hx, j, hnx, hge, heq⟩ | ⟨fj, hnf, hge, heq⟩ | ⟨xa, hxa, xj, hnx, hge, heq⟩
    · exact .inl ⟨x, hx, j, hnx, by omega, by omega⟩
    · exact .inr (.inl ⟨fj, hnf, by omega, by omega⟩)
    · exact .inr (.inr ⟨xa, hxa, xj, hnx, by omega, by omega⟩)

private theorem taintedCells_agree {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {e : U32} {xlen : Nat} {outerArgs : List U32} {fvar : U32} {xargs : List U32} {σ σ' : CEnv}
    (ht : TaintedIHNode W e xlen outerArgs fvar xargs)
    (hag : Agree W e σ σ')
    (hσ : GoodCellsFor W K P_proj AllowNat AllowStr F (TaintedCellUsed W xlen outerArgs fvar xargs) 0 σ.cells) :
    GoodCellsFor W K P_proj AllowNat AllowStr F (TaintedCellUsed W xlen outerArgs fvar xargs) 0 σ'.cells := by
  refine goodCellsFor_cell_iff.mpr fun i v hc hu => ?_
  have hna := not_avoids_taintedIH ht hu
  have heq := hag.2 i hna
  exact (goodCellsFor_cell_iff.mp hσ) i v (heq.trans hc) hu

private theorem taintedIHNode_step_lam {W : World} {e d b : U32} {k : Nat} {outerArgs : List U32}
    {fvar : U32} {xargs : List U32}
    (hlam : W.node e = some (.Lam d b))
    (ht : TaintedIHNode W e (k + 1) outerArgs fvar xargs) :
    TaintedIHNode W b k outerArgs fvar xargs ∧
    (∀ a ∈ outerArgs, ∃ j : U32, W.node a = some (.Bound j) ∧ k + 1 ≤ j.val) ∧
    (∃ fj : U32, W.node fvar = some (.Bound fj) ∧ k + 1 ≤ fj.val) := by
  obtain ⟨body, hd, target, us, idxArgs, fieldArg, td, tnp, tni, tnm, tnmin, trules, tk, tind,
    hl, hp, hnd, hns, hdec, hkd, hol, hil, hou, hpf, hfv, hxa⟩ := ht
  cases hl with
  | succ hlam' hl' =>
    rw [hlam] at hlam'; cases hlam'
    refine ⟨⟨body, hd, target, us, idxArgs, fieldArg, td, tnp, tni, tnm, tnmin, trules, tk, tind,
      hl', hp, hnd, hns, hdec, hkd, hol, hil,
      fun a ha => by obtain ⟨j, hj, hge⟩ := hou a ha; exact ⟨j, hj, by omega⟩,
      hpf, by obtain ⟨fj, hfj, hge⟩ := hfv; exact ⟨fj, hfj, by omega⟩, hxa⟩, hou, hfv⟩

private theorem taintedIHNode_not_node {W : World} {e : U32} {xlen : Nat} {outerArgs : List U32}
    {fvar : U32} {xargs : List U32} {nd : expr_ast.Node}
    (ht : TaintedIHNode W e xlen outerArgs fvar xargs) (hn : W.node e = some nd)
    (hnotApp : ∀ f a, nd ≠ .App f a) (hnotLam : ∀ d b, nd ≠ .Lam d b) : False := by
  obtain ⟨body, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, hp, _⟩ := ht
  cases hl with
  | zero =>
    obtain ⟨_, _, happ⟩ := physApps_snoc_inv hp
    rw [hn] at happ; cases happ; exact hnotApp _ _ rfl
  | succ hlam _ =>
    rw [hn] at hlam; cases hlam; exact hnotLam _ _ rfl

private theorem goodRulePrefix_not_node {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {σ : CEnv} {e : U32} {nd : expr_ast.Node}
    (hrp : GoodRulePrefix W K P_proj AllowNat AllowStr F σ e) (hn : W.node e = some nd)
    (hnotBound : ∀ j, nd ≠ .Bound j) (hnotApp : ∀ f a, nd ≠ .App f a) : False := by
  obtain ⟨mvar, xs, hp, ⟨mj, hmj, _⟩, _⟩ := hrp
  cases hp with
  | nil => rw [hn] at hmj; cases hmj; exact hnotBound _ rfl
  | snoc _ happ => rw [hn] at happ; cases happ; exact hnotApp _ _ rfl

private theorem ruleLamReady_push_zero {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {σ : CEnv} {body : U32} {a : CVal}
    (hr : RuleLamReady W K P_proj AllowNat AllowStr F σ body 0) (ha : GoodVal W K P_proj AllowNat AllowStr F a) :
    GoodRulePrefix W K P_proj AllowNat AllowStr F (σ.push a) body := by
  obtain ⟨body', mvar, fvars, ihs, hl, hp, ⟨mj, hmj, hmjOK⟩, hfvars, hihs⟩ := hr
  cases hl
  have hcell : ∀ i, (i < 1 ∨ ∀ v, σ.cell (i - 1) = some v → GoodVal W K P_proj AllowNat AllowStr F v) →
      ∀ v, (σ.push a).cell i = some v → GoodVal W K P_proj AllowNat AllowStr F v := by
    intro i hi v hv
    cases i with
    | zero => cases σ; simp [CEnv.push, CEnv.cell, CEnv.cells] at hv; subst hv; exact ha
    | succ i' =>
      cases σ
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hv
      exact (hi.resolve_left (by omega)) v (by simpa [CEnv.cell, CEnv.cells] using hv)
  refine ⟨mvar, fvars ++ ihs, hp, ⟨mj, hmj, hcell mj.val hmjOK⟩, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hfv | hih
  · obtain ⟨fj, hfj, hok⟩ := hfvars x hfv
    exact .inl ⟨fj, hfj, hcell fj.val hok⟩
  · obtain ⟨xlen, oa, fv, xa, ht, hok⟩ := hihs x hih
    exact .inr ⟨xlen, oa, fv, xa, ht, goodCellsFor_cell_iff.mpr fun i v hv hu => hcell i (hok i hu) v hv⟩

private theorem ruleLamReady_step_lam {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {σ σ' : CEnv} {b d' b' : U32} {k' : Nat} {a : CVal}
    (hr : RuleLamReady W K P_proj AllowNat AllowStr F σ b (k' + 1)) (ha : GoodVal W K P_proj AllowNat AllowStr F a)
    (hlam : W.node b = some (.Lam d' b')) (hag : Agree W b (σ.push a) σ') :
    RuleLamReady W K P_proj AllowNat AllowStr F σ' b' k' := by
  obtain ⟨body, mvar, fvars, ihs, hl, hp, ⟨mj, hmj, hmjOK⟩, hfvars, hihs⟩ := hr
  cases hl with
  | succ hlam' hl' =>
    rw [hlam] at hlam'; cases hlam'
    have hstep : ∀ i, ¬ Avoids W body i →
        (i < k' + 2 ∨ ∀ v, σ.cell (i - (k' + 2)) = some v → GoodVal W K P_proj AllowNat AllowStr F v) →
        i < k' + 1 ∨ ∀ v, σ'.cell (i - (k' + 1)) = some v → GoodVal W K P_proj AllowNat AllowStr F v := by
      intro i hna hi
      by_cases hlt : i < k' + 1
      · exact .inl hlt
      · right
        intro v hv
        have hidx : i - (k' + 1) + (k' + 1) = i := by omega
        have hnaB : ¬ Avoids W b (i - (k' + 1)) := not_avoids_lamsTo (.succ hlam hl') (by simpa [hidx] using hna)
        have hpush : (σ.push a).cell (i - (k' + 1)) = some v := (hag.2 _ hnaB).trans hv
        by_cases heq : i = k' + 1
        · rw [heq, Nat.sub_self] at hpush
          cases σ; simp [CEnv.push, CEnv.cell, CEnv.cells] at hpush; subst hpush; exact ha
        · have hsub : i - (k' + 1) = (i - (k' + 2)) + 1 := by omega
          rw [hsub] at hpush
          cases σ
          simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hpush
          exact (hi.resolve_left (by omega)) v (by simpa [CEnv.cell, CEnv.cells] using hpush)
    refine ⟨body, mvar, fvars, ihs, hl', hp,
      ⟨mj, hmj, hstep mj.val (not_avoids_physApps_head hp (not_avoids_bound hmj)) hmjOK⟩,
      fun fv hfv => by
        obtain ⟨fj, hfj, hok⟩ := hfvars fv hfv
        exact ⟨fj, hfj, hstep fj.val (not_avoids_physApps_arg hp (List.mem_append_left _ hfv) (not_avoids_bound hfj)) hok⟩,
      fun ih hih => by
        obtain ⟨xlen, oa, fv, xa, ht, hok⟩ := hihs ih hih
        exact ⟨xlen, oa, fv, xa, ht, fun i hu =>
          hstep i (not_avoids_physApps_arg hp (List.mem_append_right _ hih) (not_avoids_taintedIH ht hu)) (hok i hu)⟩⟩

private theorem case_app {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {Δ : Ctx} {σ : CEnv} {e f a : U32} {vf va vr : CVal}
    (hn : W.node e = some (.App f a))
    (hevf : Derives W Δ (.eval σ f vf)) (heva : Derives W Δ (.eval σ a va))
    (ihf : GoodForm W K P_proj AllowNat AllowStr F (.eval σ f vf))
    (iha : GoodForm W K P_proj AllowNat AllowStr F (.eval σ a va))
    (ihap : GoodForm W K P_proj AllowNat AllowStr F (.apply vf va vr)) :
    GoodForm W K P_proj AllowNat AllowStr F (.eval σ e vr) := by
  refine ⟨fun hta hσ => ?_, fun xlen outerArgs fvar xargs ht hσ => ?_, fun hrp => ?_⟩
  · obtain ⟨hf, ha⟩ := allowed_app hn hta
    exact ihap.1 (ihf.1 hf (goodEnvFor_appL hn hσ)) (iha.1 ha (goodEnvFor_appR hn hσ))
  · cases xlen with
    | succ k =>
      obtain ⟨body, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, _⟩ := ht
      cases hl with | succ hlam _ => rw [hn] at hlam; cases hlam
    | zero =>
      obtain ⟨body, hd, target, us, idxArgs, fieldArg, td, tnp, tni, tnm, tnmin, trules, tk, tind,
        hl, hp, hnd, hns, hdec, hkd, hol, hil, hou, hpf, hfv, hxa⟩ := ht
      cases hl
      obtain ⟨epre, hp', happ⟩ := physApps_snoc_inv hp
      rw [hn] at happ; cases happ
      obtain ⟨ls, cls, vals, rfl, _, hfor⟩ := derives_eval_physApps_rec hnd hdec hkd hp' hevf
      have hfa : GoodVal W K P_proj AllowNat AllowStr F va := by
        refine iha.1 (allowed_physApps_bound hpf
          (by obtain ⟨fj, hfj, _⟩ := hfv; exact ⟨fj, hfj⟩)
          (fun x hx => by obtain ⟨xj, hxj⟩ := hxa x hx; exact ⟨xj, hxj⟩)) ?_
        refine goodEnvFor_physApps_bound hpf ?_ ?_
        · obtain ⟨fj, hfj, _⟩ := hfv
          exact ⟨fj, hfj, fun v hv => (goodCellsFor_cell_iff.mp hσ) fj.val v hv
            (.inr (.inl ⟨fj, hfj, Nat.zero_le _, by simp⟩))⟩
        · intro x hx
          obtain ⟨xj, hxj⟩ := hxa x hx
          exact ⟨xj, hxj, fun v hv => (goodCellsFor_cell_iff.mp hσ) xj.val v hv
            (.inr (.inr ⟨x, hx, xj, hxj, Nat.zero_le _, by simp⟩))⟩
      have hrecSpine : GoodRecSpine W K P_proj AllowNat AllowStr F (RecSpineIdxOK W target) 0 vals := by
        refine goodRecSpine_iff.mpr fun i v hv hidx => ?_
        have hidx' := hidx td tnp tni tnm tnmin trules tk tind hdec (fun hs => hns ⟨td, hdec, hs⟩) hkd
        have hlen : (outerArgs ++ idxArgs).length = vals.length := hfor.length_eq
        have hiLt : i < (outerArgs ++ idxArgs).length := by
          rw [hlen]; exact (List.getElem?_eq_some_iff.mp hv).1
        have hiOuter : i < outerArgs.length := by
          rw [List.length_append, hol, hil] at hiLt; omega
        have hevA : Derives W Δ (.eval σ (outerArgs[i]'hiOuter) v) := by
          have hvLt : i < vals.length := (List.getElem?_eq_some_iff.mp hv).1
          have hveq : vals[i]'hvLt = v := Option.some.inj ((List.getElem?_eq_getElem hvLt).symm.trans hv)
          have haeq : (outerArgs ++ idxArgs)[i]'hiLt = outerArgs[i]'hiOuter := List.getElem_append_left hiOuter
          rw [← haeq, ← hveq]
          exact (List.forall₂_iff_get.mp hfor).2 i hiLt hvLt
        obtain ⟨j, hj, _⟩ := hou (outerArgs[i]'hiOuter) (List.getElem_mem hiOuter)
        cases hevA with
        | bound hb hc =>
          rw [hj] at hb; cases hb
          exact (goodCellsFor_cell_iff.mp hσ) j.val v hc
            (.inl ⟨outerArgs[i]'hiOuter, List.getElem_mem hiOuter, j, hj, Nat.zero_le _, by simp⟩)
        | _ => simp_all
      exact ihap.1 ⟨⟨fun hs => absurd hs hns,
        fun _ hcl => by have h1 := hcl.1; simp only [World.cls, classOf, hdec, hkd] at h1; cases h1⟩, hrecSpine⟩ hfa
  · obtain ⟨mvar, xs, hp, hmvar, hargs⟩ := hrp
    cases hp with
    | nil => obtain ⟨mj, hmj, _⟩ := hmvar; rw [hn] at hmj; cases hmj
    | snoc hp' happ =>
      rw [hn] at happ; cases happ
      have hvf : GoodVal W K P_proj AllowNat AllowStr F vf :=
        ihf.2.2 ⟨mvar, _, hp', hmvar, fun x hx => hargs x (List.mem_append_left _ hx)⟩
      have hva : GoodVal W K P_proj AllowNat AllowStr F va := by
        rcases hargs a (List.mem_append_right _ List.mem_cons_self) with ⟨j, hj, hgv⟩ | ⟨xlen, oa, fv, xa, ht, hcs⟩
        · cases heva with
          | bound hb hc => rw [hj] at hb; cases hb; exact hgv _ hc
          | _ => simp_all
        · exact iha.2.1 xlen oa fv xa ht hcs
      exact ihap.1 hvf hva

private theorem case_applySpineCons {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {Δ : Ctx} {f a f' r : CVal} {rest : List CVal}
    (hap : Derives W Δ (.apply f a f'))
    (ihap : GoodForm W K P_proj AllowNat AllowStr F (.apply f a f'))
    (ihrest : GoodForm W K P_proj AllowNat AllowStr F (.applySpine f' rest r)) :
    GoodForm W K P_proj AllowNat AllowStr F (.applySpine f (a :: rest) r) := by
  refine ⟨fun hf hsp => ihrest.1 (ihap.1 hf hsp.1) hsp.2,
    fun d σ b k hfeq hlen hr hsp => ?_⟩
  subst hfeq
  cases k with
  | zero =>
    exact ihrest.1 (ihap.2 d σ b rfl (ruleLamReady_push_zero hr hsp.1)) hsp.2
  | succ k' =>
    cases hap with
    | stuckApp hs => cases hs
    | beta hev =>
      have ⟨body, mvar, fvars, ihs, hl, _⟩ := hr
      cases hl with
      | succ hlam _ =>
        cases hev with
        | lam hn hag _ =>
          rw [hlam] at hn; cases hn
          exact ihrest.2 _ _ _ k' rfl (by simpa using hlen)
            (ruleLamReady_step_lam hr hsp.1 hlam hag) hsp.2
        | bound hn _ | free hn _ _ | sort hn _ _ | const hn _ _ _ | nat hn | str hn | pi hn _ _ | app hn _ _ _ | letE hn _ _ | proj hn _ _ =>
          rw [hlam] at hn; cases hn

private theorem case_stepNative {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {n : U32} {op : native.Op} {x y : Nat} {r : CVal}
    (hW : ConeEvalWorld W K P_proj AllowNat AllowStr) (hnAl : SafeAllowed W K n)
    (hcls : W.ClassIs n .Definition) (hauth : W.authorized n) (hnat : NativeResult W op x y r) :
    GoodVal W K P_proj AllowNat AllowStr F r := by
  obtain ⟨_, _, _, hbt, hbf⟩ := hW.knownAllowed
  have hAllow : AllowNat := hW.nativeToNat n hnAl hcls hauth
  cases op <;> simp only [NativeResult] at hnat
  case Beq =>
    split at hnat
    · obtain ⟨b, hres, hnam⟩ := hnat; exact goodVal_named hnam ⟨hbt b hres.1, fun _ _ => hAllow⟩
    · obtain ⟨b, hres, hnam⟩ := hnat; exact goodVal_named hnam ⟨hbf b hres.1, fun _ _ => hAllow⟩
  case Ble =>
    split at hnat
    · obtain ⟨b, hres, hnam⟩ := hnat; exact goodVal_named hnam ⟨hbt b hres.1, fun _ _ => hAllow⟩
    · obtain ⟨b, hres, hnam⟩ := hnat; exact goodVal_named hnam ⟨hbf b hres.1, fun _ _ => hAllow⟩
  all_goals (subst hnat; exact hAllow)

private theorem case_litNat {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {k : Nat} {c : CVal} (hW : ConeEvalWorld W K P_proj AllowNat AllowStr) (hnc : NatCtor W k c)
    (hAllow : AllowNat) :
    GoodVal W K P_proj AllowNat AllowStr F c := by
  obtain ⟨_, hz, hs, _, _⟩ := hW.knownAllowed
  cases k with
  | zero =>
    obtain ⟨z, hres, hnam⟩ := hnc
    exact goodVal_named hnam ⟨hz z hres.1, fun _ _ => hAllow⟩
  | succ k' =>
    obtain ⟨s, hres, cls, _, rfl⟩ := hnc
    exact ⟨⟨hs s hres.1, fun _ _ => hAllow⟩, ⟨fun _ => hAllow, trivial⟩⟩

private theorem case_structEta {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {Δ : Ctx} {induct : U32} {m r0 r : CVal} {ls : List Lvl} {targs : List CVal}
    {d : DeclInfo} {params ni : Usize} {ctors} {rec refl : Bool} {nst : Usize} {all} {res idx : U32}
    {fields : Usize} {ctor : U32} {cd : DeclInfo} {cparent : U32} {cparamsU : Usize} {cc : CVal}
    (hW : ConeEvalWorld W K P_proj AllowNat AllowStr)
    (hns : NonrecStructure W induct)
    (hd : W.decl induct = some d) (hk : d.kind = .Inductive params ni ctors rec refl nst all res idx)
    (hctor : ctors.val[0]? = some ctor)
    (hcd : W.decl ctor = some cd) (hck : cd.kind = .Constructor cparent cparamsU fields)
    (hcc : W.Named ctor ls cc)
    (hap : Derives W Δ (.applySpine cc (targs.take params.val) r0))
    (_hef : Derives W Δ (.etaFields m induct 0 fields.val r0 r))
    (ihef : GoodForm W K P_proj AllowNat AllowStr F (.etaFields m induct 0 fields.val r0 r)) :
    GoodForm W K P_proj AllowNat AllowStr F (.structEta induct m r) := by
  intro hind hm
  obtain ⟨d0, p0, cs0, rf0, ns0, all0, r0u, idx0, hd0, hk0, hclen0⟩ := hns
  rw [hd] at hd0; cases hd0
  rw [hk] at hk0; cases hk0
  obtain ⟨cls, hfit, rfl⟩ := hcc
  have hcls : cls = .Constructor ∨ cls = .Opaque := by
    rcases hfit with hcl | hop
    · left; simp only [World.cls, classOf, hcd, hck] at hcl; exact hcl
    · exact .inr hop
  have hNotSucc : AllowNat ∨ W.known.nat_succ ≠ some ctor :=
    hW.natSuccNotSingleCtor.imp id fun h => h induct d params 0#usize ctors false refl nst all res idx ctor hd hk hclen0 hctor
  have hr0 := derives_applySpine_const_noNat hap
  simp only [List.nil_append] at hr0
  have hr0' : r0 = CVal.neutral (.const ctor ls cls) (targs.take params.val ++ List.nil) := by
    simpa using hr0
  rcases ihef hind hm ctor ls cls (targs.take params.val) List.nil hr0' trivial with hg | ⟨ps', hr', hlen', hps'⟩
  · exact .inl hg
  · refine .inr ⟨ctor, ls, cls, targs.take params.val, ps', hcls, hNotSucc, by simpa using hr', hps',
      fun cd' cp' cparams' cf' hcd' hck' => ?_⟩
    rw [hcd] at hcd'; cases hcd'; rw [hck] at hck'; cases hck'
    simpa using hlen'

private theorem case_etaFieldsNext {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {Δ : Ctx} {m : CVal} {induct : U32} {f fields : Nat} {acc p acc' r : CVal}
    (hlt : f < fields)
    (hap : Derives W Δ (.apply acc p acc'))
    (hef : Derives W Δ (.etaFields m induct (f + 1) fields acc' r))
    (ihp : GoodForm W K P_proj AllowNat AllowStr F (.project m induct f p))
    (ihef : GoodForm W K P_proj AllowNat AllowStr F (.etaFields m induct (f + 1) fields acc' r)) :
    GoodForm W K P_proj AllowNat AllowStr F (.etaFields m induct f fields acc r) := by
  intro hind hm ctor ls cls ps0 ps hacc hps
  have hpG := ihp hind hm
  cases hap with
  | beta _ => cases hacc
  | stuckApp hst => cases hacc; cases hst
  | neutralApp _ =>
    cases hacc
    have hacc' : CVal.neutral (.const ctor ls cls) (ps0 ++ ps ++ [p]) =
        CVal.neutral (.const ctor ls cls) (ps0 ++ (ps ++ [p])) := by simp [List.append_assoc]
    rcases ihef hind hm ctor ls cls ps0 (ps ++ [p]) hacc' (goodSpine_append hps ⟨hpG, trivial⟩) with hg | ⟨ps', hr', hlen', hps'⟩
    · exact .inl hg
    · refine .inr ⟨p :: ps', ?_, by simp only [List.length_cons, hlen']; omega, ⟨hpG, hps'⟩⟩
      simpa [List.append_assoc] using hr'

private theorem case_stepIota {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {Δ : Ctx} {n : U32} {us : List Lvl} {args : List CVal}
    {d : DeclInfo} {np ni nm nmin : Usize} {rules} {k : Bool} {induct : U32}
    {m0 m1 m2 m3 : CVal} {c : U32} {cus : List Lvl} {cargs : List CVal}
    {rule : env.Rule} {cd : DeclInfo} {cparent : U32} {cparams fields : Usize}
    {σ₀ : CEnv} {rhs r : CVal}
    (hW : ConeEvalWorld W K P_proj AllowNat AllowStr)
    (hd : W.decl n = some d) (hk : d.kind = .Recursor np ni nm nmin rules k induct)
    (hmaj : args[np.val + nm.val + nmin.val + ni.val]? = some m0)
    (hw23 : Derives W Δ (.whnf m2 m3))
    (hlit : Derives W Δ (.iotaLit m3 (.neutral (.const c cus .Constructor) cargs)))
    (hfind : rules.val.find? (·.ctor == c) = some rule)
    (hcd : W.decl c = some cd) (hck : cd.kind = .Constructor cparent cparams fields)
    (hfeq : fields = rule.nfields) (hclen : cargs.length = cparams.val + fields.val)
    (hroot : σ₀.IsRoot d.params us)
    (hev : Derives W Δ (.eval σ₀ rule.rhs rhs))
    (ihK : GoodForm W K P_proj AllowNat AllowStr F (.iotaK k induct np.val m0 m1))
    (ihEta : GoodForm W K P_proj AllowNat AllowStr F (.iotaEta induct m1 m2))
    (ihW : GoodForm W K P_proj AllowNat AllowStr F (.whnf m2 m3))
    (ihLit : GoodForm W K P_proj AllowNat AllowStr F (.iotaLit m3 (.neutral (.const c cus .Constructor) cargs)))
    (ihe : GoodForm W K P_proj AllowNat AllowStr F (.eval σ₀ rule.rhs rhs))
    (ihsp : GoodForm W K P_proj AllowNat AllowStr F (.applySpine rhs (args.take (np.val + nm.val + nmin.val) ++
      cargs.drop (cargs.length - rule.nfields.val) ++
      args.drop (np.val + nm.val + nmin.val + ni.val + 1)) r)) :
    GoodForm W K P_proj AllowNat AllowStr F (.step (.neutral (.const n us .Recursor) args) r) := by
  intro hv
  have hruleMem : rule ∈ rules.val := List.mem_of_find?_eq_some hfind
  have hmajLt : np.val + nm.val + nmin.val + ni.val < args.length :=
    (List.getElem?_eq_some_iff.mp hmaj).1
  have hpreG : GoodSpine W K P_proj AllowNat AllowStr F (args.take (np.val + nm.val + nmin.val)) :=
    goodSpine_iff.mpr fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi1 : i < np.val + nm.val + nmin.val := by simp at hi; omega
      have hi2 : i < args.length := by omega
      have hget : args[i]? = some ((args.take (np.val + nm.val + nmin.val))[i]'hi) := by
        rw [List.getElem_take, List.getElem?_eq_getElem hi2]
      exact (goodRecSpine_iff.mp hv.2) i _ hget fun d' np' ni' nm' nmin' rules' k' ind' hd' _ hk' => by
        rw [hd] at hd'; cases hd'; rw [hk] at hk'; cases hk'; exact .inl (by omega)
  have hm0G : GoodVal W K P_proj AllowNat AllowStr F m0 :=
    (goodRecSpine_iff.mp hv.2) _ m0 hmaj fun d' np' ni' nm' nmin' rules' k' ind' hd' _ hk' => by
      rw [hd] at hd'; cases hd'; rw [hk] at hk'; cases hk'; exact .inr (by omega)
  have hextraG : GoodSpine W K P_proj AllowNat AllowStr F (args.drop (np.val + nm.val + nmin.val + ni.val + 1)) :=
    goodSpine_iff.mpr fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hi2 : np.val + nm.val + nmin.val + ni.val + 1 + i < args.length := by simp at hi; omega
      have hget : args[np.val + nm.val + nmin.val + ni.val + 1 + i]? =
          some ((args.drop (np.val + nm.val + nmin.val + ni.val + 1))[i]'hi) := by
        rw [List.getElem_drop, List.getElem?_eq_getElem hi2]
      exact (goodRecSpine_iff.mp hv.2) _ _ hget fun d' np' ni' nm' nmin' rules' k' ind' hd' _ hk' => by
        rw [hd] at hd'; cases hd'; rw [hk] at hk'; cases hk'; exact .inr (by omega)
  have hfieldsG : GoodSpine W K P_proj AllowNat AllowStr F (cargs.drop (cargs.length - rule.nfields.val)) := by
    cases hkB : k with
    | true =>
      subst hkB
      have hz := hW.recKZero n d np ni nm nmin rules induct rule hd hk hruleMem
      rw [hz, Nat.sub_zero, List.drop_length]
      trivial
    | false =>
      subst hkB
      have hm1G : GoodVal W K P_proj AllowNat AllowStr F m1 := ihK hm0G rfl
      rcases ihEta (.inr (hW.recOwner n d np ni nm nmin rules false induct hd hk)) hm1G with hm2G | ⟨ctor, ls, cls, ps0, ps, hcls, hNotSucc, rfl, hpsG, hpsLen⟩
      · have hcG := ihLit (ihW hm2G)
        exact goodSpine_drop (goodVal_of_ctor_const hcG hcd hck) _
      · rcases derives_whnf_ctor_or_opaque_eq hcls hw23 with rfl | ⟨k', rfl, hns⟩
        · cases hlit with
          | litSame =>
            have hlen := hpsLen cd cparent cparams fields hcd hck
            rw [← hfeq, List.length_append, hlen, Nat.add_sub_cancel, List.drop_left]
            exact hpsG
        · have hAllow : AllowNat := hNotSucc.resolve_right (fun hne => hne hns)
          exact goodSpine_drop (goodVal_of_ctor_const (ihLit hAllow) hcd hck) _
  have hallG : GoodSpine W K P_proj AllowNat AllowStr F (args.take (np.val + nm.val + nmin.val) ++
      cargs.drop (cargs.length - rule.nfields.val) ++
      args.drop (np.val + nm.val + nmin.val + ni.val + 1)) :=
    goodSpine_append (goodSpine_append hpreG hfieldsG) hextraG
  by_cases hsafe : d.Safe
  · have hK : K n := hv.1.1 ⟨d, hd, hsafe⟩
    have hrhsT := hW.recSafeRhs n d np ni nm nmin rules k induct rule hd hsafe hK hk hruleMem
    exact ihsp.1 (ihe.1 (allowed_mono_free (fun _ h => h.elim) hrhsT) (goodEnvFor_of_isRoot hroot)) hallG
  · obtain ⟨body, mvar, fvars, ihs, mj, hl, hp, hmj, hmjLt, hfvars, hihs⟩ :=
      hW.recUnsafeShape n d np ni nm nmin rules k induct rule hd hsafe hk hruleMem
    cases htot : np.val + nm.val + nmin.val + rule.nfields.val with
    | zero =>
      rw [htot] at hmjLt
      omega
    | succ k' =>
      rw [htot] at hl hmjLt
      cases hl with
      | succ hlam hl' =>
        cases hev with
        | lam hn _ _ =>
          rw [hlam] at hn; cases hn
          have hlenApplied : k' + 1 ≤ (args.take (np.val + nm.val + nmin.val) ++
              cargs.drop (cargs.length - rule.nfields.val) ++
              args.drop (np.val + nm.val + nmin.val + ni.val + 1)).length := by
            simp only [List.length_append, List.length_take, List.length_drop]
            have hnf : rule.nfields.val ≤ cargs.length := by rw [hclen, hfeq]; omega
            omega
          refine ihsp.2 _ _ _ k' rfl hlenApplied ?_ hallG
          refine ⟨body, mvar, fvars, ihs, hl', hp, ⟨mj, hmj, .inl hmjLt⟩,
            fun fv hfv => by
              obtain ⟨fj, hfj, hfjLt⟩ := hfvars fv hfv
              exact ⟨fj, hfj, .inl (htot ▸ hfjLt)⟩,
            fun ih hih => by
              obtain ⟨xlen, oa, fv, xa, ht, hbound⟩ := hihs ih hih
              exact ⟨xlen, oa, fv, xa, ht, fun i hu => .inl (htot ▸ hbound i hu)⟩⟩
        | bound hn _ | free hn _ _ | sort hn _ _ | const hn _ _ _ | nat hn | str hn | pi hn _ _ | app hn _ _ _ | letE hn _ _ | proj hn _ _ =>
          rw [hlam] at hn; cases hn

/-- Main two-colored taint preservation theorem on `Derives`. -/
theorem derives_goodVal {W : World} {K P_proj : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {Δ : Ctx} {f : Form}
    (hW : ConeEvalWorld W K P_proj AllowNat AllowStr)
    (h : Derives W Δ f)
    (hLoc : ∀ lid l, Δ.locals lid = some l → F l.index →
      GoodVal W K P_proj AllowNat AllowStr F l.ty ∧ ∀ e, l.value = some e → Allowed W K P_proj AllowNat AllowStr F e) :
    GoodForm W K P_proj AllowNat AllowStr F f := by
  induction h with
  | bound hn hcell =>
    refine ⟨fun _ hσ => (goodEnvFor_iff.mp hσ) _ _ hcell (not_avoids_bound hn),
      fun _ _ _ _ ht _ => False.elim (taintedIHNode_not_node ht hn (fun _ _ h => by cases h) (fun _ _ h => by cases h)),
      fun hrp => ?_⟩
    obtain ⟨mvar, xs, hp, ⟨mj, hmj, hgv⟩, _⟩ := hrp
    cases hp with
    | nil => rw [hn] at hmj; cases hmj; exact hgv _ hcell
    | snoc _ happ => rw [hn] at happ; cases happ
  | free hn hloc hidx =>
    refine ⟨fun hta _ =>
        let hfi := hidx ▸ hta.1.2.1 _ (.free hn)
        let ⟨hty, hval⟩ := hLoc _ _ hloc hfi
        ⟨⟨hfi, hty, hval⟩, trivial⟩,
      fun _ _ _ _ ht _ => False.elim (taintedIHNode_not_node ht hn (fun _ _ h => by cases h) (fun _ _ h => by cases h)),
      fun hrp => False.elim (goodRulePrefix_not_node hrp hn (fun _ h => by cases h) (fun _ _ h => by cases h))⟩
  | sort hn _ hv =>
    subst hv
    exact ⟨fun _ _ => trivial,
      fun _ _ _ _ ht _ => False.elim (taintedIHNode_not_node ht hn (fun _ _ h => by cases h) (fun _ _ h => by cases h)),
      fun hrp => False.elim (goodRulePrefix_not_node hrp hn (fun _ h => by cases h) (fun _ _ h => by cases h))⟩
  | const hn _ _ hv =>
    subst hv
    exact ⟨fun hta _ => ⟨hta.1.1 _ (.const hn), trivial⟩,
      fun _ _ _ _ ht _ => False.elim (taintedIHNode_not_node ht hn (fun _ _ h => by cases h) (fun _ _ h => by cases h)),
      fun hrp => False.elim (goodRulePrefix_not_node hrp hn (fun _ h => by cases h) (fun _ _ h => by cases h))⟩
  | nat hn =>
    exact ⟨fun hta _ => hta.1.2.2.1 (.nat rfl hn),
      fun _ _ _ _ ht _ => False.elim (taintedIHNode_not_node ht hn (fun _ _ h => by cases h) (fun _ _ h => by cases h)),
      fun hrp => False.elim (goodRulePrefix_not_node hrp hn (fun _ h => by cases h) (fun _ _ h => by cases h))⟩
  | str hn =>
    exact ⟨fun hta _ => hta.1.2.2.2 (.str hn),
      fun _ _ _ _ ht _ => False.elim (taintedIHNode_not_node ht hn (fun _ _ h => by cases h) (fun _ _ h => by cases h)),
      fun hrp => False.elim (goodRulePrefix_not_node hrp hn (fun _ h => by cases h) (fun _ _ h => by cases h))⟩
  | @lam _ σ σ' e d b hn hag _ =>
    cases σ' with | mk sub cs =>
    refine ⟨fun hta hσ => ?_, fun xlen oa fv xa ht hσ => ?_,
      fun hrp => False.elim (goodRulePrefix_not_node hrp hn (fun _ h => by cases h) (fun _ _ h => by cases h))⟩
    · obtain ⟨hd, hb⟩ := allowed_lam hn hta
      have hσ' := goodEnvFor_agree ⟨hag.1.symm, fun i h => (hag.2 i h).symm⟩ hσ
      exact .inl ⟨hd, hb, goodEnvFor_lamDom hn hσ', goodEnvFor_lamBody hn hσ'⟩
    · cases xlen with
      | zero =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, hp, _⟩ := ht
        cases hl; obtain ⟨_, _, happ⟩ := physApps_snoc_inv hp; rw [hn] at happ; cases happ
      | succ k =>
        obtain ⟨ht', hou, hfv⟩ := taintedIHNode_step_lam hn ht
        exact .inr ⟨k, oa, fv, xa, ht', hou, hfv, taintedCells_agree ht hag hσ⟩
  | @pi _ σ σ' e d b hn hag _ =>
    cases σ' with | mk sub cs =>
    refine ⟨fun hta hσ => ?_,
      fun _ _ _ _ ht _ => False.elim (taintedIHNode_not_node ht hn (fun _ _ h => by cases h) (fun _ _ h => by cases h)),
      fun hrp => False.elim (goodRulePrefix_not_node hrp hn (fun _ h => by cases h) (fun _ _ h => by cases h))⟩
    obtain ⟨hd, hb⟩ := allowed_pi hn hta
    have hσ' := goodEnvFor_agree ⟨hag.1.symm, fun i h => (hag.2 i h).symm⟩ hσ
    exact ⟨hd, hb, goodEnvFor_piDom hn hσ', goodEnvFor_piBody hn hσ'⟩
  | app hn hevf heva _ ihf iha ihap => exact case_app hn hevf heva (ihf hLoc) (iha hLoc) (ihap hLoc)
  | letE hn _ _ ihv ihb =>
    refine ⟨fun hta hσ => ?_,
      fun _ _ _ _ ht _ => False.elim (taintedIHNode_not_node ht hn (fun _ _ h => by cases h) (fun _ _ h => by cases h)),
      fun hrp => False.elim (goodRulePrefix_not_node hrp hn (fun _ h => by cases h) (fun _ _ h => by cases h))⟩
    obtain ⟨_, hv, hb⟩ := allowed_let hn hta
    exact (ihb hLoc).1 hb (goodEnvFor_push (goodEnvFor_letBody hn hσ) ((ihv hLoc).1 hv (goodEnvFor_letVal hn hσ)))
  | proj hn _ _ ihs ihp =>
    refine ⟨fun hta hσ => ?_,
      fun _ _ _ _ ht _ => False.elim (taintedIHNode_not_node ht hn (fun _ _ h => by cases h) (fun _ _ h => by cases h)),
      fun hrp => False.elim (goodRulePrefix_not_node hrp hn (fun _ h => by cases h) (fun _ _ h => by cases h))⟩
    obtain ⟨ho, hr⟩ := allowed_proj hn hta
    exact ihp hLoc ho ((ihs hLoc).1 hr (goodEnvFor_proj hn hσ))
  | @beta _ d σ b a r _ ihb =>
    cases σ with | mk sub cs =>
    refine ⟨fun hf ha => ?_, fun _ _ _ heq hrp => by cases heq; exact (ihb hLoc).2.2 hrp⟩
    rcases hf with ⟨_, hb, _, hσ⟩ | ⟨k, oa, fv, xa, ht, _, _, hσ⟩
    · exact (ihb hLoc).1 hb (goodEnvFor_push hσ ha)
    · exact (ihb hLoc).2.1 k oa fv xa ht (taintedCells_push hσ ha)
  | stuckApp hs => exact ⟨fun hf ha => ⟨hf, ⟨ha, trivial⟩⟩, fun _ _ _ heq _ => by subst heq; cases hs⟩
  | @neutralApp _ h args a _ =>
    refine ⟨fun hf ha => ?_, fun _ _ _ heq _ => by cases heq⟩
    cases h with
    | const _ _ _ => exact ⟨hf.1, goodRecSpine_snoc hf.2 ha⟩
    | rigid _ _ | loc _ _ _ _ | proj _ _ _ | stuck _ | letVal _ _ => exact ⟨hf.1, goodSpine_append hf.2 ⟨ha, trivial⟩⟩
  | applySpineNil => exact ⟨fun hf _ => hf, fun _ _ _ _ _ hle => by simp at hle⟩
  | applySpineCons hap _ ihap ihrest => exact case_applySpineCons hap (ihap hLoc) (ihrest hLoc)
  | ctorProjNever hd hk _ hget _ =>
    exact fun _ hs => (goodSpine_iff.mp (goodVal_of_ctor_const hs hd hk)) _ (List.mem_of_getElem? hget)
  | ctorProjChecked hd hk _ hget _ _ _ _ =>
    exact fun _ hs => (goodSpine_iff.mp (goodVal_of_ctor_const hs hd hk)) _ (List.mem_of_getElem? hget)
  | neutralProj _ => exact fun ho hs => ⟨⟨ho, hs⟩, trivial⟩
  | strProj _ _ _ ihc ihw ihp => exact fun ho hs => ihp hLoc ho (ihw hLoc (ihc hLoc hs))
  | strNil hchK hniK _ _ _ hch hni _ _ ihap _ =>
    intro hstr
    obtain ⟨_, _, hchar, _, hnil, _⟩ := hW.strAllowed hstr
    have hAllow := hW.strToNat hstr
    exact (ihap hLoc).1 (goodVal_named hni ⟨hnil _ hniK.1, fun _ _ => hAllow⟩) (goodVal_named hch ⟨hchar _ hchK.1, fun _ _ => hAllow⟩)
  | strCons _ hchK hcoK hcnK hch hco hcn _ _ _ _ _ ihL ih1 ih2 ih3 ih4 _ =>
    intro hstr
    obtain ⟨_, _, hchar, hcnA, _, hcons⟩ := hW.strAllowed hstr
    have hAllow := hW.strToNat hstr
    exact (ih4 hLoc).1 ((ih3 hLoc).1 ((ih1 hLoc).1 (goodVal_named hco ⟨hcons _ hcoK.1, fun _ _ => hAllow⟩) (goodVal_named hch ⟨hchar _ hchK.1, fun _ _ => hAllow⟩))
      ((ih2 hLoc).1 (goodVal_named hcn ⟨hcnA _ hcnK.1, fun _ _ => hAllow⟩) hAllow)) (ihL hLoc hstr)
  | strCtor _ _ hwr hol _ ihL ihap =>
    intro hstr
    obtain ⟨_, holA, _, _, _, _⟩ := hW.strAllowed hstr
    have hAllow := hW.strToNat hstr
    exact (ihap hLoc).1 (goodVal_named hol ⟨holA _ hwr.1, fun _ _ => hAllow⟩) (ihL hLoc hstr)
  | whnfRefl => exact fun hv => hv
  | whnfStep _ _ ihs ihw => exact fun hv => ihw hLoc (ihs hLoc hv)
  | stepLocal _ _ _ ihe ihsp =>
    exact fun hv => (ihsp hLoc).1 ((ihe hLoc).1 (hv.1.2.2 _ rfl) (goodEnvFor_empty W K P_proj AllowNat AllowStr F _)) hv.2
  | stepLet _ ihsp => exact fun hv => (ihsp hLoc).1 hv.1.1 hv.2
  | stepProj _ _ _ ihw ihp ihsp => exact fun hv => (ihsp hLoc).1 (ihp hLoc hv.1.1 (ihw hLoc hv.1.2)) hv.2
  | stepNative hcls _ hauth _ _ hnat _ _ => exact fun hv => case_stepNative hW hv.1.1 hcls hauth hnat
  | stepSucc hns hcls _ _ _ _ =>
    intro hv
    exact hv.1.2 hns hcls
  | stepDelta hd hk hsafe _ hroot _ _ ihe ihsp =>
    intro hv
    exact (ihsp hLoc).1 ((ihe hLoc).1 (allowed_mono_free (fun _ h => h.elim) (hW.defVal _ _ _ _ hd hsafe (hv.1.1 ⟨_, hd, hsafe⟩) hk))
      (goodEnvFor_of_isRoot hroot)) (goodVal_of_safe_const hv ⟨_, hd, hsafe⟩)
  | stepIota hd hk _ hmaj _ _ hw23 hlit hfind hcd hck hfeq hclen _ hroot hev _ ihK ihEta ihW ihLit _ ihe ihsp =>
    exact case_stepIota hW hd hk hmaj hw23 hlit hfind hcd hck hfeq hclen hroot hev (ihK hLoc) (ihEta hLoc)
      (ihW hLoc) (ihLit hLoc) (ihe hLoc) (ihsp hLoc)
  | stepQuot hc hcls hmaj _ _ hf _ _ hmc ihw _ ihap ihsp =>
    intro hv
    have hargs := goodVal_of_classIs_nonRec hv hcls (by rcases hc with rfl | rfl <;> simp)
    have hfG := (goodSpine_iff.mp hargs) _ (List.mem_of_getElem? hf)
    have hmG := (goodSpine_iff.mp hargs) _ (List.mem_of_getElem? hmaj)
    have hrepG := (goodSpine_iff.mp (goodVal_of_classIs_nonRec (ihw hLoc hmG) hmc (by simp))) _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact (ihsp hLoc).1 ((ihap hLoc).1 hfG hrepG) (goodSpine_drop hargs _)
  | iotaPlain => exact fun hm _ => hm
  | iotaKLike _ _ => exact fun _ hne => by cases hne
  | etaSame => exact fun _ hm => .inl hm
  | etaExpand _ _ ihe => exact fun ho hm => ihe hLoc ho hm
  | litSame => exact fun hm => hm
  | litNat hnc => exact fun hallow => case_litNat hW hnc hallow
  | litStr _ _ ihc ihw => exact fun hm => ihw hLoc (ihc hLoc hm)
  | structEta hns _ _ _ _ hd hk _ hctor hcd hck _ hcc hap hef _ _ _ _ ihef =>
    exact case_structEta hW hns hd hk hctor hcd hck hcc hap hef (ihef hLoc)
  | etaFieldsDone => exact fun _ _ _ _ _ _ _ hacc _ => .inr ⟨[], by simpa using hacc, by simp, trivial⟩
  | etaFieldsNext hlt _ hap hef ihp _ ihef => exact case_etaFieldsNext hlt hap hef (ihp hLoc) (ihef hLoc)
  | @domLam _ d σ b D _ ihe =>
    cases σ with | mk sub cs =>
    intro hv hnt
    rcases hv with ⟨hd, _, hσ, _⟩ | ⟨k, oa, fv, xa, ht, _⟩
    · exact (ihe hLoc).1 hd hσ
    · exact absurd ⟨k, oa, fv, xa, ht⟩ (hnt _ _ _ rfl)
  | @domPi _ d σ b D _ ihe =>
    cases σ with | mk sub cs =>
    exact fun hv _ => (ihe hLoc).1 hv.1 hv.2.2.1
  | stringIO hkn hnam _ =>
    intro hstr
    exact goodVal_named hnam ⟨(hW.strAllowed hstr).1 _ hkn.1, fun _ _ => hW.strToNat hstr⟩
  | stringFullSchema hkn hnam _ =>
    intro hstr
    exact goodVal_named hnam ⟨(hW.strAllowed hstr).1 _ hkn.1, fun _ _ => hW.strToNat hstr⟩
  | domLamType => exact fun hv _ => hv.elim
  | @instPi _ d σ b a τ _ ihe =>
    cases σ with | mk sub cs =>
    exact fun hp ha => (ihe hLoc).1 hp.2.1 (goodEnvFor_push hp.2.2.2 ha)
  | instLamType _ _ => exact fun hp _ => hp.elim

  | _ => trivial


/-! ### Upgrading `ConstAllowed` to `TermAllowed` via `infer .full` -/

private theorem derives_constType_goodVal {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {Δ : Ctx} {n : U32} {us : List Lvl} {T : CVal}
    (hW : ConeWorld W K AllowNat AllowStr) (h : Derives W Δ (.constType n us T))
    (hLoc : ∀ lid l, Δ.locals lid = some l → F l.index →
      GoodVal W K (fun _ => True) AllowNat AllowStr F l.ty ∧ ∀ e, l.value = some e → Allowed W K (fun _ => True) AllowNat AllowStr F e)
    (hsafe : SafeDecl W n) (hK : K n) : GoodVal W K (fun _ => True) AllowNat AllowStr F T := by
  cases h with
  | constType hd _ hroot hev =>
    obtain ⟨d', hd', hs'⟩ := hsafe; rw [hd] at hd'; cases hd'
    exact (derives_goodVal hW.toConeEvalWorld hev hLoc).1
      (allowed_mono_free (fun _ h => h.elim) (Allowed.of_constAllowed (hW.declTy _ _ hd hs' hK)))
      (goodEnvFor_of_isRoot hroot)

private theorem derives_instMany_goodVal {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {Δ : Ctx} (hW : ConeWorld W K AllowNat AllowStr)
    (hLoc : ∀ lid l, Δ.locals lid = some l → F l.index →
      GoodVal W K (fun _ => True) AllowNat AllowStr F l.ty ∧ ∀ e, l.value = some e → Allowed W K (fun _ => True) AllowNat AllowStr F e) :
    ∀ {T : CVal} {args : List CVal} {R : CVal},
      Derives W Δ (.instMany T args R) →
      GoodVal W K (fun _ => True) AllowNat AllowStr F T →
      GoodSpine W K (fun _ => True) AllowNat AllowStr F args →
      GoodVal W K (fun _ => True) AllowNat AllowStr F R := by
  intro T args R h
  generalize hf : Form.instMany T args R = form at h
  induction h generalizing T args R with
  | instManyNil => cases hf; exact fun hT _ => hT
  | instManyCons hw _ hi _ _ _ ihm =>
    cases hf
    intro hT hargs
    cases hargs with | intro ha hrest =>
    exact ihm hLoc rfl (derives_goodVal hW.toConeEvalWorld hi hLoc (derives_goodVal hW.toConeEvalWorld hw hLoc hT) ha) hrest
  | _ => cases hf

private theorem derives_projFields_goodVal {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {Δ : Ctx} (hW : ConeWorld W K AllowNat AllowStr)
    (hLoc : ∀ lid l, Δ.locals lid = some l → F l.index →
      GoodVal W K (fun _ => True) AllowNat AllowStr F l.ty ∧ ∀ e, l.value = some e → Allowed W K (fun _ => True) AllowNat AllowStr F e) :
    ∀ {s : CVal} {n : U32} {prop : Bool} {f i : Nat} {T R : CVal},
      Derives W Δ (.projFields s n prop f i T R) →
      GoodVal W K (fun _ => True) AllowNat AllowStr F s →
      GoodVal W K (fun _ => True) AllowNat AllowStr F T →
      GoodVal W K (fun _ => True) AllowNat AllowStr F R := by
  intro s n prop f i T R h
  generalize hf : Form.projFields s n prop f i T R = form at h
  induction h generalizing s n prop f i T R with
  | projFieldsDone => cases hf; exact fun _ hT => hT
  | projFieldsUses _ hw _ _ _ hp hi _ _ _ _ _ _ ihf =>
    cases hf
    intro hs hT
    exact ihf hLoc rfl hs (derives_goodVal hW.toConeEvalWorld hi hLoc (derives_goodVal hW.toConeEvalWorld hw hLoc hT)
      (derives_goodVal hW.toConeEvalWorld hp hLoc (.inr trivial) hs))
  | projFieldsAvoids _ hw _ _ hi _ _ _ ihf =>
    cases hf
    intro hs hT
    exact ihf hLoc rfl hs (derives_goodVal hW.toConeEvalWorld hi hLoc (derives_goodVal hW.toConeEvalWorld hw hLoc hT) trivial)
  | _ => cases hf

private theorem derives_projType_goodVal {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {Δ : Ctx} {s st : CVal} {n : U32} {i : Nat} {τ : CVal}
    (hW : ConeWorld W K AllowNat AllowStr) (h : Derives W Δ (.projType .full s st n i τ))
    (hLoc : ∀ lid l, Δ.locals lid = some l → F l.index →
      GoodVal W K (fun _ => True) AllowNat AllowStr F l.ty ∧ ∀ e, l.value = some e → Allowed W K (fun _ => True) AllowNat AllowStr F e)
    (hs : GoodVal W K (fun _ => True) AllowNat AllowStr F s) (hst : GoodVal W K (fun _ => True) AllowNat AllowStr F st)
    (hsafe : ∀ d, W.decl n = some d → d.Safe) :
    EvalAllowed W K AllowNat n ∧ GoodVal W K (fun _ => True) AllowNat AllowStr F τ := by
  cases h with
  | projType hw hd _ hk hctors _ _ hct him hpf hw2 hpi hd2 _ =>
    have hds := hsafe _ hd
    have hnw := derives_goodVal hW.toConeEvalWorld hw hLoc hst
    have hKn : K n := hnw.1.1 ⟨_, hd, hds⟩
    obtain ⟨hCtorS, hCtorK⟩ := hW.indCtorAllowed _ _ _ _ _ _ _ _ _ _ _ _ hd hds hKn hk hctors
    have hT0 := derives_constType_goodVal hW hct hLoc hCtorS hCtorK
    have hsargs : GoodSpine W K (fun _ => True) AllowNat AllowStr F _ := goodVal_of_safe_const hnw ⟨_, hd, hds⟩
    have hT1 := derives_instMany_goodVal hW hLoc him hT0 (goodSpine_take hsargs _)
    have hT2 := derives_projFields_goodVal hW hLoc hpf hs hT1
    have hP := derives_goodVal hW.toConeEvalWorld hw2 hLoc hT2
    exact ⟨⟨fun _ => hKn, fun _ hcl => by have h1 := hcl.1; simp only [World.cls, classOf, hd, hk] at h1; cases h1⟩,
      derives_goodVal hW.toConeEvalWorld hd2 hLoc hP (fun _ _ _ heq => by rw [heq] at hpi; cases hpi)⟩

private theorem rigidGoodEnv_to_goodEnvFor {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {σ : CEnv} (hσ : RigidGoodEnv W K AllowNat AllowStr F σ) (e : U32) : GoodEnvFor W K (fun _ => True) AllowNat AllowStr F e σ :=
  goodEnvFor_iff.mpr fun i v hc _ => by
    obtain ⟨k, d, rfl, hd⟩ := hσ i v hc
    exact ⟨hd, trivial⟩

private theorem rigidGoodEnv_push {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {σ : CEnv} {k : Nat} {d : CVal} (hσ : RigidGoodEnv W K AllowNat AllowStr F σ)
    (hd : GoodVal W K (fun _ => True) AllowNat AllowStr F d) : RigidGoodEnv W K AllowNat AllowStr F (σ.push (.rigidVar k d)) := by
  intro i v hc
  cases i with
  | zero => cases σ; simp [CEnv.push, CEnv.cell] at hc; cases hc; exact ⟨k, d, rfl, hd⟩
  | succ i =>
    cases σ
    simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
    exact hσ i v (by simpa [CEnv.cell, CEnv.cells] using hc)

private theorem rigidGoodEnv_restricts {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    {σ σ' : CEnv} (hr : σ'.Restricts σ) (hσ : RigidGoodEnv W K AllowNat AllowStr F σ) :
    RigidGoodEnv W K AllowNat AllowStr F σ' := by
  intro i v hc
  exact hσ i v (hr.2 i v hc)

private theorem noLet_app_inv {node : U32 → Option expr_ast.Node} {e f a : U32}
    (hn : node e = some (.App f a)) (h : NoLet node e) :
    (∀ d b, node f ≠ some (.Lam d b)) ∧ NoLet node f ∧ NoLet node a := by
  cases h with
  | app hn' hfl hf ha => rw [hn] at hn'; cases hn'; exact ⟨hfl, hf, ha⟩
  | _ => simp_all

private theorem noLet_lam_inv {node : U32 → Option expr_ast.Node} {e d b : U32}
    (hn : node e = some (.Lam d b)) (h : NoLet node e) : NoLet node d ∧ NoLet node b := by
  cases h with
  | lam hn' hd hb => rw [hn] at hn'; cases hn'; exact ⟨hd, hb⟩
  | _ => simp_all

private theorem noLet_pi_inv {node : U32 → Option expr_ast.Node} {e d b : U32}
    (hn : node e = some (.Pi d b)) (h : NoLet node e) : NoLet node d ∧ NoLet node b := by
  cases h with
  | pi hn' hd hb => rw [hn] at hn'; cases hn'; exact ⟨hd, hb⟩
  | _ => simp_all

private theorem noLet_proj_inv {node : U32 → Option expr_ast.Node} {e o idx r : U32}
    (hn : node e = some (.Proj o idx r)) (h : NoLet node e) : NoLet node r := by
  cases h with
  | proj hn' hr => rw [hn] at hn'; cases hn'; exact hr
  | _ => simp_all

private theorem noLet_let_false {node : U32 → Option expr_ast.Node} {e t v b : U32}
    (hn : node e = some (.Let t v b)) (h : NoLet node e) : False := by
  cases h <;> simp_all

private theorem vtype_rigidVar_eq {W : World} {Δ : Ctx} {g : Grade} {k : Nat} {d τ : CVal}
    (h : Derives W Δ (.vtype g (.rigidVar k d) τ)) : τ = d := by
  generalize hf : Form.vtype g (.rigidVar k d) τ = form at h
  induction h generalizing g τ with
  | vNeutral hhd hsp =>
    cases hf; cases hhd; cases hsp; rfl
  | vPiIO hpi _ =>
    cases hf; cases hpi
  | vtypeVariant hvar _ ih =>
    cases hf
    cases hvar with
    | neutral hhd hsp =>
      cases hhd with
      | rigid _ => cases hsp; exact ih rfl
  | vtypeIOOfFull _ ih =>
    cases hf; exact ih rfl
  | _ => cases hf

private theorem derives_whnf_lamType_eq {W : World} {Δ : Ctx} {d r : CVal} {σ : CEnv} {b : U32}
    (h : Derives W Δ (.whnf (.lamType d σ b) r)) : r = .lamType d σ b := by
  cases h with
  | whnfRefl => rfl
  | whnfStep hs _ => cases hs

private theorem infer_full_lam_is_lamType {W : World} {Δ : Ctx} {σ : CEnv} {e dom body : U32} {τ : CVal}
    (hn : W.node e = some (.Lam dom body)) (h : Derives W Δ (.infer .full σ e τ)) :
    ∃ d σ' b, τ = .lamType d σ' b := by
  generalize hf : Form.infer .full σ e τ = form at h
  induction h generalizing σ with
  | inferAgree _ _ _ ih =>
    cases hf; exact ih rfl
  | lamFull _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hf; exact ⟨_, _, _, rfl⟩
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _ | inferConst h1 _ _ _ _ _ | inferNat h1 _ _ | inferStr h1 _ | appFullUses h1 _ _ _ _ _ _ _ _ _ | appFullAvoids h1 _ _ _ _ _ _ _ _ _ | appFullLamClosed h1 _ _ _ _ _ _ _ _ _ _ _ | inferPi h1 _ _ _ _ _ _ _ | letFull h1 _ _ _ _ _ _ _ _ | inferProj h1 _ _ _ => cases hf; rw [hn] at h1; cases h1
  | _ => cases hf

/-- Full type inference preserves `TermAllowed` (including projection owners). -/
theorem derives_infer_full_termAllowed {W : World} {K : U32 → Prop} {AllowNat AllowStr : Prop} {F : Nat → Prop}
    (hW : ConeWorld W K AllowNat AllowStr) :
    ∀ {Δ : Ctx} {σ : CEnv} {e : U32} {τ : CVal},
      Derives W Δ (.infer .full σ e τ) →
      Δ.unsafe_ = false →
      (∀ lid l, Δ.locals lid = some l → F l.index →
        GoodVal W K (fun _ => True) AllowNat AllowStr F l.ty ∧ ∀ v, l.value = some v → Allowed W K (fun _ => True) AllowNat AllowStr F v) →
      NoLet W.node e →
      ConstAllowed W K AllowNat AllowStr F e →
      RigidGoodEnv W K AllowNat AllowStr F σ →
      ((∀ d b, W.node e ≠ some (.Lam d b)) → GoodVal W K (fun _ => True) AllowNat AllowStr F τ) ∧ TermAllowed W K AllowNat AllowStr F e := by
  intro Δ σ e τ h
  generalize hf : Form.infer .full σ e τ = form at h
  induction h generalizing σ e τ with
  | inferBound hn hcell hvt =>
    cases hf
    intro _ _ _ hca hσ
    obtain ⟨k, d, rfl, hd⟩ := hσ _ _ hcell
    rw [vtype_rigidVar_eq hvt]
    exact ⟨fun _ => hd, ⟨fun c hc => by cases hc <;> simp_all, hca.2.1, hca.2.2⟩⟩
  | inferFree hn hloc hidx =>
    cases hf
    intro _ hLoc _ hca _
    have hfi : F _ := hidx ▸ hca.2.1 _ (.free hn)
    exact ⟨fun _ => (hLoc _ _ hloc hfi).1, ⟨fun c hc => by cases hc <;> simp_all, hca.2.1, hca.2.2⟩⟩
  | inferSort hn _ _ =>
    cases hf
    intro _ _ _ hca _
    exact ⟨fun _ => trivial, ⟨fun c hc => by cases hc <;> simp_all, hca.2.1, hca.2.2⟩⟩
  | inferConst hn _ hd _ hfull hct =>
    cases hf
    intro hu hLoc _ hca _
    have hds := (hfull rfl).1 hu
    have hKn : K _ := (hca.1 _ (.const hn)).1 ⟨_, hd, hds⟩
    have hT := derives_constType_goodVal hW hct hLoc ⟨_, hd, hds⟩ hKn
    refine ⟨fun _ => hT, ⟨fun c hc => ?_, hca.2.1, hca.2.2⟩⟩
    cases hc with
    | const hn' => rw [hn] at hn'; cases hn'; exact hca.1 _ (.const hn)
    | _ => simp_all
  | inferNat hn hres hnam =>
    cases hf
    intro _ _ _ hca _
    exact ⟨fun _ => goodVal_named hnam ⟨hW.knownAllowed.1 _ hres.1, fun _ _ => hca.2.2.1 (.nat rfl hn)⟩,
      ⟨fun c hc => by cases hc <;> simp_all, hca.2.1, hca.2.2⟩⟩
  | inferStr hn hst =>
    cases hf
    intro _ hLoc _ hca _
    exact ⟨fun _ => derives_goodVal hW.toConeEvalWorld hst hLoc (hca.2.2.2 (.str hn)),
      ⟨fun c hc => by cases hc <;> simp_all, hca.2.1, hca.2.2⟩⟩
  | appFullUses hn _ hw _ _ _ _ _ heva hinst ihf _ _ iha _ _ _ _ =>
    cases hf
    intro hu hLoc hnl hca hσ
    obtain ⟨hfl, hnlf, hnla⟩ := noLet_app_inv hn hnl
    obtain ⟨hcaf, hcaa⟩ := constAllowed_app hn hca
    obtain ⟨hTf, htaf⟩ := ihf rfl hu hLoc hnlf hcaf hσ
    obtain ⟨_, htaa⟩ := iha rfl hu hLoc hnla hcaa hσ
    have hP := derives_goodVal hW.toConeEvalWorld hw hLoc (hTf hfl)
    have hA := (derives_goodVal hW.toConeEvalWorld heva hLoc).1 (Allowed.of_constAllowed hcaa) (rigidGoodEnv_to_goodEnvFor hσ _)
    have hτ := derives_goodVal hW.toConeEvalWorld hinst hLoc hP hA
    refine ⟨fun _ => hτ, ⟨fun c hc => ?_, hca.2.1, hca.2.2⟩⟩
    cases hc with
    | appL hn'' hc' => rw [hn] at hn''; cases hn''; exact htaf.1 c hc'
    | appR hn'' hc' => rw [hn] at hn''; cases hn''; exact htaa.1 c hc'
    | _ => simp_all
  | appFullAvoids hn _ hw _ _ _ _ _ _ hinst ihf _ _ iha _ _ _ =>
    cases hf
    intro hu hLoc hnl hca hσ
    obtain ⟨hfl, hnlf, hnla⟩ := noLet_app_inv hn hnl
    obtain ⟨hcaf, hcaa⟩ := constAllowed_app hn hca
    obtain ⟨hTf, htaf⟩ := ihf rfl hu hLoc hnlf hcaf hσ
    obtain ⟨_, htaa⟩ := iha rfl hu hLoc hnla hcaa hσ
    have hP := derives_goodVal hW.toConeEvalWorld hw hLoc (hTf hfl)
    have hτ := derives_goodVal hW.toConeEvalWorld hinst hLoc hP trivial
    refine ⟨fun _ => hτ, ⟨fun c hc => ?_, hca.2.1, hca.2.2⟩⟩
    cases hc with
    | appL hn'' hc' => rw [hn] at hn''; cases hn''; exact htaf.1 c hc'
    | appR hn'' hc' => rw [hn] at hn''; cases hn''; exact htaa.1 c hc'
    | _ => simp_all
  | appFullLamClosed hn hlam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hf
    intro _ _ hnl _ _
    obtain ⟨hfl, _, _⟩ := noLet_app_inv hn hnl
    exact (hfl _ _ hlam).elim
  | inferAgree _ hres _ ih =>
    cases hf
    intro hu hLoc hnl hca hσ
    exact ih rfl hu hLoc hnl hca (rigidGoodEnv_restricts hres hσ)
  | @lamFull _ _ _ _ _ _ _ _ _ _ _ hn _ _ hevd _ _ _ _ _ ihd _ _ ihb =>
    cases hf
    intro hu hLoc hnl hca hσ
    obtain ⟨hnld, hnlb⟩ := noLet_lam_inv hn hnl
    obtain ⟨hcad, hcab⟩ := constAllowed_lam hn hca
    obtain ⟨_, htad⟩ := ihd rfl hu hLoc hnld hcad hσ
    have hD := (derives_goodVal hW.toConeEvalWorld hevd hLoc).1 (Allowed.of_constAllowed hcad) (rigidGoodEnv_to_goodEnvFor hσ _)
    obtain ⟨_, htab⟩ := ihb rfl hu hLoc hnlb hcab (rigidGoodEnv_push hσ hD)
    refine ⟨fun hne => (hne _ _ hn).elim, ⟨fun c hc => ?_, hca.2.1, hca.2.2⟩⟩
    cases hc with
    | lamDom hn'' hc' => rw [hn] at hn''; cases hn''; exact htad.1 c hc'
    | lamBody hn'' hc' => rw [hn] at hn''; cases hn''; exact htab.1 c hc'
    | _ => simp_all
  | inferPi hn _ _ hevd _ _ _ _ ihd _ _ ihb _ =>
    cases hf
    intro hu hLoc hnl hca hσ
    obtain ⟨hnld, hnlb⟩ := noLet_pi_inv hn hnl
    obtain ⟨hcad, hcab⟩ := constAllowed_pi hn hca
    obtain ⟨_, htad⟩ := ihd rfl hu hLoc hnld hcad hσ
    have hD := (derives_goodVal hW.toConeEvalWorld hevd hLoc).1 (Allowed.of_constAllowed hcad) (rigidGoodEnv_to_goodEnvFor hσ _)
    obtain ⟨_, htab⟩ := ihb rfl hu hLoc hnlb hcab (rigidGoodEnv_push hσ hD)
    refine ⟨fun _ => trivial, ⟨fun c hc => ?_, hca.2.1, hca.2.2⟩⟩
    cases hc with
    | piDom hn'' hc' => rw [hn] at hn''; cases hn''; exact htad.1 c hc'
    | piBody hn'' hc' => rw [hn] at hn''; cases hn''; exact htab.1 c hc'
    | _ => simp_all
  | letFull hn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hf
    intro _ _ hnl _ _
    exact (noLet_let_false hn hnl).elim
  | @inferProj _ _ _ _ n _ s _ _ _ hn hinfs hevs hpt ihs _ _ =>
    cases hf
    intro hu hLoc hnl hca hσ
    have hnls := noLet_proj_inv hn hnl
    have hcas := constAllowed_proj hn hca
    obtain ⟨hstFn, htas⟩ := ihs rfl hu hLoc hnls hcas hσ
    have hsNotLam : ∀ d b, W.node s ≠ some (.Lam d b) := by
      intro d b hslam
      obtain ⟨dv, σv, bv, hstEq⟩ := infer_full_lam_is_lamType hslam hinfs
      cases hpt with
      | projType hw _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        rw [hstEq] at hw
        have heq := derives_whnf_lamType_eq hw
        cases heq
    have hst := hstFn hsNotLam
    have hsv := (derives_goodVal hW.toConeEvalWorld hevs hLoc).1 (Allowed.of_constAllowed hcas) (rigidGoodEnv_to_goodEnvFor hσ _)
    have hsafeOwner : ∀ d, W.decl n = some d → d.Safe := by
      cases hpt with
      | projType _ hd hs _ _ _ _ _ _ _ _ _ _ _ =>
        intro d' hd'; rw [hd] at hd'; cases hd'; exact hs rfl hu
    obtain ⟨hEvalN, hτ⟩ := derives_projType_goodVal hW hpt hLoc hsv hst hsafeOwner
    refine ⟨fun _ => hτ, ⟨fun c hc => ?_, hca.2.1, hca.2.2⟩⟩
    cases hc with
    | projOwner hn'' => rw [hn] at hn''; cases hn''; exact hEvalN
    | projRecv hn'' hc' => rw [hn] at hn''; cases hn''; exact htas.1 c hc'
    | _ => simp_all
  | _ => cases hf

end Layered.Check
