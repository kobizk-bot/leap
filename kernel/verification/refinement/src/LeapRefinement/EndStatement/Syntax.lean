module

public import LeapRefinement.EndStatement.Journal
public import SessionTheory.Heads
public import Metalean.Checker.Value.PartialHead
public import Metalean.Checker.Value.Projection
public import Metalean.Checker.Value.RawSound

/-!
# End statement: Reading Rust syntax into `Metalean`

Reading Rust syntax into `Metalean` (`NameKeyDenotes`, `RoleCoord`,
`IndBlockDecor`, `BindingTable`, `ReadScope`, `World`, `RawUnivDenotes`, `UnivDenotes`,
`LocalTele`, `recrHeadSpecWithPerm`, `denoteCoord`, named literal expansions `C/N/L/S`,
`liftFree`, `StageOwnerOK`, `splitFields`, `ExprDenotes`, `TypedRead`) for M1–M3.

`publicCaseTele`, `publicRecrTele`, and `recrHeadSpecWithPerm` build IH types directly from
`Ctor.ihType` / `AuxCtor.ihType` via `Ctx.ofTypes` and `Fin.decodeSigma`, with no dummy terms
or `Option`/`.getD` fallbacks.
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-! ### UTF-8 / BigUint / UniverseArgs surface adapters -/

/-- Exact nonnegative natural value of a `num_bigint::BigUint` (`BigUint.val` in `TypesExternal`). -/
def _root_.Leap.Statement.BigUint.toNat (k : Leap.Statement.BigUint) : Nat := k.val

/-! ### Names, occurrences, and role-coordinate bindings -/

/-- `pre` includes the known private `PUnit` seed.
`resolve` and `support` are tied to the physical captured arena and cut placements by
`ScopeResolveEq` in `Realizes.lean`. -/
structure BindingTable {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) where
  resolve : U32 → Option Occurrence
  coord : Occurrence → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ o₁ o₂ rc, coord o₁ = some rc → coord o₂ = some rc → o₁ = o₂
  seedPriv : ∀ o rc, coord o = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position
  support : Lean.Name → Option Occurrence

/-- Private formation stage kind for a `ReadScope`. -/
inductive FormationStage where
  | completed
  | familyStage
  | ctorStage
  | recRuleZeroStage
  deriving DecidableEq, Repr

/-- Captured M1–M3 read scope: epoch, event index, captured physical arenas, and stage. -/
structure ReadScope where
  epoch : Leap.Statement.InputId
  eventIdx : Nat
  arenas : CapturedArenas
  stage : FormationStage

/-- Logical world at a history cut: seed environment extending `punitEnv`, endpoint environment `E`
extending `seedEnv`, and scope-indexed `BindingTable`s. -/
structure World where
  ζseed : Sigs
  ζ : Sigs
  seedEnv : Env ζseed
  E : Env ζ
  seedFromPUnit : Env.Prefix punitEnv seedEnv
  aboveSeed : Env.Prefix seedEnv E
  atScope : ReadScope → BindingTable E (Env.Prefix.trans seedFromPUnit aboveSeed)

/-- Denotation of a `RoleCoord` at universe arguments `us`.
Returns `none` on missing decoration or incorrect level arity. -/
noncomputable def denoteCoord {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ℓ : Nat}
    (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  match rc with
  | .const _ nl η =>
    (listToFinFun us nl).map (.const η)
  | .ind (ι := ι) η s =>
    (listToFinFun us ι.nlevels).map fun ls => (indHeadSpec E η s ls).term
  | .ctor (ι := ι) η s c => do
    let d ← B.indDecor η
    let ls ← listToFinFun us ι.nlevels
    pure (ctorHeadSpec E η s c ls (d.ctorPerm (.inl s) c) (d.srcFields (.inl s) c){ls}).term
  | .recr (ι := ι) η s => do
    let d ← B.indDecor η
    if d.onlyProp then
      let ls ← listToFinFun us ι.nlevels
      pure (recrHeadSpecWithPerm E η s ls .zero d).term
    else
      match us with
      | l :: rest =>
        let ls ← listToFinFun rest ι.nlevels
        pure (recrHeadSpecWithPerm E η s ls l d).term
      | [] => none
  | .quotTy η => (quotHeadSpec E η .type us).map HeadSpec.term
  | .quotMk η => (quotHeadSpec E η .mk us).map HeadSpec.term
  | .quotLift η => (quotHeadSpec E η .lift us).map HeadSpec.term
  | .quotInd η => (quotHeadSpec E η .ind us).map HeadSpec.term

/-! ### Named literal expansions `C`, `N`, `L`, `S` -/

/-- `C(k, us)`: designated support-name head expansion in `Option`. -/
noncomputable def litC {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ℓ : Nat} (k : Lean.Name) (us : List (Level ℓ)) :
    Option (Expr ζ ℓ 0) :=
  B.support k >>= B.coord >>= fun rc => denoteCoord E B rc us

/-- `N(k)`: named Peano expansion of natural literal `k`. -/
noncomputable def litN {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ℓ : Nat} : Nat → Option (Expr ζ ℓ 0)
  | 0 => litC E B `Nat.zero List.nil
  | k + 1 => do
    let s ← litC E B `Nat.succ List.nil
    let n ← litN E B k
    pure (.app s n)

/-- `L(cs)`: named `List Char` expansion of Unicode scalar list `cs`. -/
noncomputable def litL {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ℓ : Nat} : List Char → Option (Expr ζ ℓ 0)
  | [] => do
    let nil_ ← litC E B `List.nil ([Level.zero])
    let ch ← litC E B `Char List.nil
    pure (.app nil_ ch)
  | c :: cs => do
    let cons_ ← litC E B `List.cons ([Level.zero])
    let ch ← litC E B `Char List.nil
    let ofNat ← litC E B `Char.ofNat List.nil
    let n ← litN E B c.toNat
    let tl ← litL E B cs
    pure (.app (.app (.app cons_ ch) (.app ofNat n)) tl)

/-- `S(text)`: named `String.ofList (L(text.toList))` expansion of string literal `text`. -/
noncomputable def litS {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) {ℓ : Nat} (text : String) : Option (Expr ζ ℓ 0) := do
  let ofL ← litC E B `String.ofList List.nil
  let l ← litL E B text.toList
  pure (.app ofL l)

/-! ### `liftFree`, `StageOwnerOK`, `splitFields`, `ExprDenotes`, and `TypedRead` -/

/-- Lift a query free-variable map under one additional local binder. -/
def liftFree {n : Nat} (φ : U32 → Option (Var n)) : U32 → Option (Var (n + 1)) :=
  fun f => (φ f).map Fin.castSucc

/-- Declarative structural reading of a Rust `Expr` handle `e` under duplicate-free universe
parameters `ps`, let-bearing local telescope `Ξ : LocalTele ζ ps.length n m`, and optional
query free-variable map `φ : U32 → Option (Var n)` (empty for all declarations). -/
inductive ExprDenotes {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre)
    (nodes : Nat → Option Kernel.expr_ast.Node)
    (levels : Nat → Option Kernel.level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup) :
    {n m : Nat} → LocalContext ζ ps.length n m → (U32 → Option (Var n)) →
    U32 → Expr ζ ps.length n → Prop where
  | bound {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ e} {idx : U32} (hlt : idx.val < n) :
      nodes e.val = some (.Bound idx) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.var ⟨n - 1 - idx.val, by omega⟩)
  | free {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ e fv v} :
      nodes e.val = some (.Free fv) → φ fv = some v →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.var v)
  | sort {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ e l u} :
      nodes e.val = some (.«Sort» l) → UnivDenotes levels ps hnodup l u →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.sort u)
  | const {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ e cname us ls occ rc t} :
      nodes e.val = some (.Const cname us) →
      B.resolve cname = some occ → B.coord occ = some rc →
      List.Forall₂ (UnivDenotes levels ps hnodup) (UniverseArgs.toList us) ls →
      denoteCoord E B rc ls = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | app {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ e f a f' a'} :
      nodes e.val = some (.App f a) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ f f' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ a a' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.app f' a')
  | lam {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ e t b t' b'} :
      nodes e.val = some (.Lam t b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.lam t' b')
  | pi {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ e t b t' b'} :
      nodes e.val = some (.Pi t b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.forallE t' b')
  | letE {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ e t v b t' v' b'} :
      nodes e.val = some (.Let t v b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ v v' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocLet t' v') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.letE t' v' b')
  | natLit {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ e k t} :
      nodes e.val = some (.Nat k) → litN E B k.val = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | strLit {n m : Nat} {Ξ : LocalContext ζ ps.length n m} {φ e s t} :
      nodes e.val = some (.Str s) → litS E B s = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {n m : Nat}
      {Ξ : LocalContext ζ ps.length n m} {φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx d} :
      nodes e.val = some (.Proj owner idx s) →
      B.resolve owner = some occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx.val < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx.val, hlt⟩) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ s s' →
      E[Ξ.toCtx] ⊢[K] s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK K η →
      TelescopeProjOK E η (Head.here.map pre.sigs) sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx.val, hlt⟩ →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s')

/-- Universal typed reading judgment `TypedRead`:
`h` reads as `r`, `r[σ]` has type `T` in `Ξ.toCtx` under `K`, and every alternate reading `r'`
of `h` is typed-equal to `r[σ]` at `T` under `K`. -/
def TypedRead {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre)
    (nodes : Nat → Option Kernel.expr_ast.Node)
    (levels : Nat → Option Kernel.level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup)
    {n m : Nat} (Ξ : LocalContext ζ ps.length n m) (φ : U32 → Option (Var n))
    (h : U32) (r : Expr ζ ps.length n) (T : Expr ζ ps.length m) : Prop :=
  let R := ExprDenotes E K B nodes levels ps hnodup Ξ φ
  let σ := Ξ.letSubst
  R h r ∧ (E[Ξ.toCtx] ⊢[K] r.subst σ : T) ∧
    ∀ r', R h r' → (E[Ξ.toCtx] ⊢[K] r.subst σ ≡ r'.subst σ : T)

end Leap.EndStatement
