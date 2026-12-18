module

public import Metalean.Checker.Value.PartialHead
public import Metalean.Checker.Value.Projection
public import Metalean.Checker.Value.RawSound

/-!
# Slot-independent syntax of the end statement

Role coordinates, block decorations, let-bearing local telescopes, the public recursor and rule
telescopes, the fixed spellings, projection admissibility, the private formation stages, the typed
field exchange and the raw trees of nested discovery. None of them mentions a cell slot, so the
signed end statement and the session theory share them.
-/

@[expose] public section

namespace Leap.EndStatement

open Metalean Metalean.Checker.Value CategoryTheory

/-- Undecorated public logical coordinate in `E : Env ζ`: identifies the exact entry head and
component ordinal, without decorations (`onlyProp`, `Perm`) that could bypass injectivity. -/
inductive RoleCoord {ζ : Sigs} : Type where
  | const (kind : ConstKind) (nlevels : Nat) (η : Head ζ (.const kind nlevels))
  | ind {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  | ctor {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  | recr {ι : IndSig} (η : Head ζ (.inductive ι)) (s : ι.SortIdx)
  | quotTy (η : Head ζ .quot)
  | quotMk (η : Head ζ .quot)
  | quotLift (η : Head ζ .quot)
  | quotInd (η : Head ζ .quot)

/-- Entry position of the underlying logical head for every role constructor. -/
def RoleCoord.entryIndex {ζ : Sigs} : RoleCoord (ζ := ζ) → Nat
  | .const _ _ η => η.position
  | .ind η _ => η.position
  | .ctor η _ _ => η.position
  | .recr η _ => η.position
  | .quotTy η => η.position
  | .quotMk η => η.position
  | .quotLift η => η.position
  | .quotInd η => η.position

/-- Per-inductive-block public decoration data (one fixed set per `η : Head ζ (.inductive ι)`,
shared coherently across all constructors and recursors of that block). -/
structure IndBlockDecor {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) where
  ctorPerm : (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) → Perm (ι.allCtorArity s c)
  srcFields : (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) →
              Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity s c)
  onlyProp : Bool

/-- Transport a `RoleCoord` along a signature prefix morphism `pre : ζ₁ ⟶ ζ₂`. -/
def RoleCoord.map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) : RoleCoord (ζ := ζ₁) → RoleCoord (ζ := ζ₂)
  | .const kind nl η => .const kind nl (η.map pre)
  | .ind η s         => .ind (η.map pre) s
  | .ctor η s c      => .ctor (η.map pre) s c
  | .recr η s        => .recr (η.map pre) s
  | .quotTy η        => .quotTy (η.map pre)
  | .quotMk η        => .quotMk (η.map pre)
  | .quotLift η      => .quotLift (η.map pre)
  | .quotInd η       => .quotInd (η.map pre)

/-- Transport `IndBlockDecor` along an environment prefix morphism `pre : E₁.as ⟶ E₂.as`. -/
def IndBlockDecor.map {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    (pre : E₁.as ⟶ E₂.as) {ι : IndSig} {η : Head ζ₁ (.inductive ι)}
    (d : IndBlockDecor E₁ η) : IndBlockDecor E₂ (η.map pre.sigs) where
  ctorPerm := d.ctorPerm
  srcFields := fun s c => (d.srcFields s c).map pre.sigs
  onlyProp := d.onlyProp

/-! ### Let-bearing local telescopes (`LocalTele`), `denoteCoord`, literals, `ExprDenotes` -/

/-- Local telescope with genuine variables (`snocVar`) and local definitions (`snocLet`),
mapping `n` source binders into a variable-only `Metalean` context `toCtx : Ctx ζ ℓ 0 m`
via the simultaneous let-substitution `letSubst : Subst ζ ℓ n m`. -/
inductive LocalContext (ζ : Sigs) (ℓ : Nat) : (n m : Nat) → Type where
  | nil : LocalContext ζ ℓ 0 0
  | snocVar {n m} (Ξ : LocalContext ζ ℓ n m) (A : Expr ζ ℓ n) : LocalContext ζ ℓ (n + 1) (m + 1)
  | snocLet {n m} (Ξ : LocalContext ζ ℓ n m) (A v : Expr ζ ℓ n) : LocalContext ζ ℓ (n + 1) m

def LocalContext.letSubst {ζ : Sigs} {ℓ n m : Nat} : LocalContext ζ ℓ n m → Subst ζ ℓ n m
  | .nil           => Fin.elim0
  | .snocVar Ξ _   => Subst.lift Ξ.letSubst
  | .snocLet Ξ _ v => Subst.extend Ξ.letSubst (v.subst Ξ.letSubst)

def LocalContext.toCtx {ζ : Sigs} {ℓ n m : Nat} : LocalContext ζ ℓ n m → Ctx ζ ℓ 0 m
  | .nil           => .nil
  | .snocVar Ξ A   => Ξ.toCtx.snoc (A.subst Ξ.letSubst)
  | .snocLet Ξ _ _ => Ξ.toCtx

/-- Convert an exact-length list into a `Fin n`-indexed function, or `none` on arity mismatch. -/
def listToFinFun {α : Type} (xs : List α) (n : Nat) : Option (Fin n → α) :=
  if h : xs.length = n then
    some fun i => xs[i.val]'(by omega)
  else
    none

/-- Pre-IH type of core IH index `f` for primary or auxiliary constructor `(s, c)`, living at
depth `n + allCtorNfields + allCtorNrecFields` (before any IH binders are introduced). -/
def allIhType {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) (f : Fin (ι.allCtorNIhs s c)) :
    Expr ζ ℓ (n + ι.allCtorNfields s c + ι.allCtorNrecFields s c) :=
  let I := (E.get η).block
  match s with
  | .inl s₀ => (I.ctors s₀ c).ihType η ls ps ms f
  | .inr a  => ((I.auxSorts a).ctors c).ihType η ls ps ms f

/-- Canonical public IH permutation for constructor `(s, c)`: sorts core IH indices
`f : Fin (ι.allCtorNIhs s c)` in increasing order of their public field positions
`(d.ctorPerm s c).toLean (ι.allCtorIhFieldPos s c f)` (breaking ties stably by `f.val`). -/
def publicIhOrder {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (d : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    List (Fin (ι.allCtorNIhs s c)) :=
  (List.finRange (ι.allCtorNIhs s c)).mergeSort fun f₁ f₂ =>
    let p₁ := ((d.ctorPerm s c).toLean (ι.allCtorIhFieldPos s c f₁)).val
    let p₂ := ((d.ctorPerm s c).toLean (ι.allCtorIhFieldPos s c f₂)).val
    p₁ < p₂ || (p₁ == p₂ && f₁.val ≤ f₂.val)

/-- Exact length of `publicIhOrder`, eliminating all `Option` fallbacks when indexing IH slots. -/
theorem publicIhOrder_length {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (d : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (publicIhOrder d s c).length = ι.allCtorNIhs s c := by
  simp [publicIhOrder, List.length_mergeSort, List.length_finRange]

/-- Exact total lookup of the `k`-th public IH's core index (no fallback). -/
def publicIhCoreIdx {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    (d : IndBlockDecor E η) (s : ι.SortIdx) (c : Fin (ι.allNctors s))
    (k : Fin (ι.allCtorNIhs s c)) : Fin (ι.allCtorNIhs s c) :=
  (publicIhOrder d s c)[k.val]'(by rw [publicIhOrder_length]; exact k.isLt)

/-- Build a public minor telescope for constructor `(t, c)` at depth `n` (with parameters `ps`
and motives `ms`), permuting fields via `d.ctorPerm t c` and building IHs directly from the
pre-IH types `allIhType` via `Ctx.ofTypes` with explicit weakening by `k`. -/
def publicCaseTele {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    Ctx ζ ℓ n (n + ι.allCtorArity t c + ι.allCtorNIhs t c) :=
  let arity := ι.allCtorArity t c
  let pubFields : Ctx ζ ℓ n (n + arity) :=
    Ctx.substN ps arity ((d.srcFields t c){ls})
  let p := d.ctorPerm t c
  let fieldPermSubst : Subst ζ ℓ (n + ι.allCtorNfields t c + ι.allCtorNrecFields t c) (n + arity) :=
    fun v =>
      if hlt : v.val < n then
        .var ⟨v.val, by omega⟩
      else
        let pos : Fin arity := ⟨v.val - n, by dsimp [arity, IndSig.allCtorArity]; omega⟩
        .var ⟨n + (p.toLean pos).val, by have := (p.toLean pos).isLt; omega⟩
  let pubBaseIh : Fin (ι.allCtorNIhs t c) → Expr ζ ℓ (n + arity) := fun k =>
    (allIhType E η ls ps ms t c (publicIhCoreIdx d t c k)).subst fieldPermSubst
  pubFields ++ Ctx.ofTypes pubBaseIh

/-- Public minor type for constructor `(t, c)` using `publicCaseTele`. -/
def publicCaseType {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ n : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (ps : Fin ι.nparams → Expr ζ ℓ n) (ms : ι.SortIdx → Expr ζ ℓ n)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) : Expr ζ ℓ n :=
  let arity := ι.allCtorArity t c
  let nIhs := ι.allCtorNIhs t c
  let p := d.ctorPerm t c
  let ps' : Fin ι.nparams → Expr ζ ℓ (n + arity + nIhs) := fun q => ((ps q).wkN arity).wkN nIhs
  let ms' : ι.SortIdx → Expr ζ ℓ (n + arity + nIhs) := fun s => ((ms s).wkN arity).wkN nIhs
  let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (n + arity + nIhs) := fun f =>
    .var ⟨n + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (n + arity + nIhs) := fun r =>
    .var ⟨n + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let ret : Expr ζ ℓ (n + arity + nIhs) :=
    let is := fun i => E.allTargetIndex η ls ps' t c fds i
    let ctorApp :=
      match t, c, fds, recFds with
      | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps' fds recFds
      | .inr a, c, fds, recFds =>
        let I := (E.get η).block
        let aux := I.auxSorts a
        let h := aux.ctorArity_eq c
        .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
          (I.auxLevels a ls) (I.auxParams η a ls ps')
          (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
    (ms' t).apps is |>.app ctorApp
  (publicCaseTele E η ls ps ms d t c).pi ret

/-- Primary minor binders in public order, mirroring `Env.primaryCaseBinders` with `Fin.decodeSigma`
(total, zero `.getD` fallback). -/
def publicPrimaryCaseBinders {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E η) :
    Ctx ζ ℓ ι.motivesEnd (ι.motivesEnd + Fin.sum ι.nctors) :=
  Ctx.ofTypes fun tag =>
    let ⟨s₀, c⟩ := Fin.decodeSigma ι.nctors tag
    publicCaseType E η ls
      (fun p => .var ((p.castAdd ι.nsorts).castAdd ι.nnested))
      (fun | .inl t => .var ((t.natAdd ι.nparams).castAdd ι.nnested)
           | .inr a => .var (a.natAdd (ι.nparams + ι.nsorts)))
      d (.inl s₀) c

/-- Auxiliary minor binders in public order, mirroring `Env.auxCaseBinders` with `Fin.decodeSigma`
(total, zero `.getD` fallback). -/
def publicAuxCaseBinders {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (d : IndBlockDecor E η) :
    Ctx ζ ℓ (ι.motivesEnd + Fin.sum ι.nctors) ι.casesEnd :=
  Ctx.ofTypes fun tag =>
    let ⟨a, c⟩ := Fin.decodeSigma ι.auxNctors tag
    publicCaseType E η ls
      (fun p => .var (((p.castAdd ι.nsorts).castAdd ι.nnested).castAdd (Fin.sum ι.nctors)))
      (fun | .inl t => .var (((t.natAdd ι.nparams).castAdd ι.nnested).castAdd (Fin.sum ι.nctors))
           | .inr b => .var ((b.natAdd (ι.nparams + ι.nsorts)).castAdd (Fin.sum ι.nctors)))
      d (.inr a) c

/-- Build the public recursor telescope with permuted minor types (`recrHeadSpecWithPerm`),
matching `Env.allRecrTele` component-for-component with zero fallbacks. -/
def publicRecrTele {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) : Ctx ζ ℓ 0 (ι.recrEnd s) :=
  let ps : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun param => .var (param.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  let maj := (E.get η).block.sortType η s ls
    (fun param => (ps param).wkN (ι.allNindices s))
    fun index : Fin (ι.allNindices s) => .var ⟨ι.casesEnd + index.val, by omega⟩
  ((E.get η).block.params{ls} ++
    E.primaryMotiveBinders η ls l ++
    E.auxMotiveBinders η ls l ++
    publicPrimaryCaseBinders E η ls d ++
    publicAuxCaseBinders E η ls d ++
    E.allIndexTele η ls s ps).snoc maj

/-- Public-order recursor head specification:
λ over the public telescope (`publicRecrTele`), then the saturated `.recr η s ls l` at its
parameters, motives, adapted minors, indices and major. Each core minor adapter is λ over
positional fields and IHs followed by the public minor applied to those variables in public
field and IH order, including each auxiliary specialization. -/
def recrHeadSpecWithPerm {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (s : ι.SortIdx) (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) : HeadSpec ζ ℓ :=
  let base := ι.recrEnd s
  let ps : Fin ι.nparams → Expr ζ ℓ base :=
    fun p => .var (IndSig.RecrBinder.param (s := s) p).resolve
  let ms : ι.SortIdx → Expr ζ ℓ base :=
    fun t => .var (IndSig.RecrBinder.motive (s := s) t).resolve
  let adaptMinor (t : ι.SortIdx) (c : Fin (ι.allNctors t)) : Expr ζ ℓ base :=
    let arity := ι.allCtorArity t c
    let nIhs := ι.allCtorNIhs t c
    let caseTele : Ctx ζ ℓ base (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      E.allCaseTele η ls ps ms t c
    let minorVar : Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      .var ⟨(IndSig.RecrBinder.case (s := s) t c).resolve.val, by
        have h := (IndSig.RecrBinder.case (s := s) t c).resolve.isLt; omega⟩
    let p := d.ctorPerm t c
    let pubFieldArgs : Fin arity → Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      fun j =>
        let pos := p.toMeta j
        .var ⟨base + pos.val, by have := pos.isLt; dsimp [arity, IndSig.allCtorArity] at *; omega⟩
    let pubIhArgs : Fin nIhs → Expr ζ ℓ (base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + nIhs) :=
      fun k =>
        let coreIdx := publicIhCoreIdx d t c k
        .var ⟨base + ι.allCtorNfields t c + ι.allCtorNrecFields t c + coreIdx.val,
          by have := coreIdx.isLt; omega⟩
    let applied := (minorVar.apps pubFieldArgs).apps pubIhArgs
    caseTele.lam applied
  { arity := base
    tele := publicRecrTele E η s ls l d
    body := .recr η s ls l ps ms adaptMinor
      (fun i => .var (IndSig.RecrBinder.index (s := s) i).resolve)
      (.var (IndSig.RecrBinder.major (s := s)).resolve)
    ret := ι.recrBody s }

/-- The 25 reserved structural spellings consulted by `BindingTable.support`: the kernel's one spelling registry
`synthetic::SPELLINGS` (`synthetic.rs:16-33` at `f7b82d7bdb`; `Layered.Check.fixedSpellings_registry`), the 14
`nbe::Known` slots, the 7 remaining reserved-signature and quotient prerequisites and the 4 binder annotation
gadgets. Independent of which names are installed. -/
def fixedSpellings : List Lean.Name :=
  -- 14 `nbe::Known` slots:
  [ `Nat, `Nat.zero, `Nat.succ,
    `String, `String.ofList,
    `Char, `Char.ofNat,
    `List, `List.nil, `List.cons,
    `Bool.true, `Bool.false,
    `eagerReduce, `And,
  -- 7 remaining reserved-signature / quotient prerequisites (`synthetic.rs` `FIXED`):
    `True, `Bool, `Eq, `Nonempty, `Iff, `Quot, `Quot.mk,
  -- 4 binder annotation gadgets (`inductive::Gadgets`):
    `outParam, `semiOutParam, `optParam, `autoParam ]

/-- Public-order symbolic redex context `P, M, m, f` for recursor rule `(t, c)`. -/
def publicRuleRedexCtx {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    Ctx ζ ℓ 0 (ι.casesEnd + ι.allCtorArity t c) :=
  let ps : Fin ι.nparams → Expr ζ ℓ ι.casesEnd :=
    fun p => .var (p.castLE (by dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega))
  let pubFields : Ctx ζ ℓ ι.casesEnd (ι.casesEnd + ι.allCtorArity t c) :=
    Ctx.substN ps (ι.allCtorArity t c) ((d.srcFields t c){ls})
  (E.get η).block.params{ls} ++
    E.primaryMotiveBinders η ls l ++
    E.auxMotiveBinders η ls l ++
    publicPrimaryCaseBinders E η ls d ++
    publicAuxCaseBinders E η ls d ++
    pubFields

/-- Return type `M_t resultIndices (ctor P f)` of the symbolic redex for rule `(t, c)` in
`publicRuleRedexCtx`. -/
def publicRuleRedexRet {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    Expr ζ ℓ (ι.casesEnd + ι.allCtorArity t c) :=
  let arity := ι.allCtorArity t c
  let p := d.ctorPerm t c
  let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let mVar : Expr ζ ℓ (ι.casesEnd + arity) :=
    match t with
    | .inl s => .var ⟨ι.nparams + s.val, by have := s.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
    | .inr a => .var ⟨ι.nparams + ι.nsorts + a.val, by have := a.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
    .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
    .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let is := fun i => E.allTargetIndex η ls ps' t c fds i
  let ctorApp :=
    match t, c, fds, recFds with
    | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps' fds recFds
    | .inr a, c, fds, recFds =>
      let I := (E.get η).block
      let aux := I.auxSorts a
      let h := aux.ctorArity_eq c
      .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
        (I.auxLevels a ls) (I.auxParams η a ls ps')
        (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
  (mVar.apps is).app ctorApp

/-- Closed symbolic redex Π-type `Π P M m f, M_t resultIndices (ctor P f)` of recursor rule
`(t, c)` in public order. -/
def publicRuleRedexPiType {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) : Expr ζ ℓ 0 :=
  (publicRuleRedexCtx E η ls l d t c).pi (publicRuleRedexRet E η ls d t c)

/-- Saturated recursor redex `r_t P M m resultIndices (ctor P f)` in `publicRuleRedexCtx`. -/
def publicRuleSaturatedRedex {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (l : Level ℓ)
    (d : IndBlockDecor E η) (t : ι.SortIdx) (c : Fin (ι.allNctors t)) :
    Expr ζ ℓ (ι.casesEnd + ι.allCtorArity t c) :=
  let arity := ι.allCtorArity t c
  let p := d.ctorPerm t c
  let ps' : Fin ι.nparams → Expr ζ ℓ (ι.casesEnd + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; dsimp [IndSig.casesEnd, IndSig.motivesEnd]; omega⟩
  let fds : Fin (ι.allCtorNfields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun f =>
    .var ⟨ι.casesEnd + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let recFds : Fin (ι.allCtorNrecFields t c) → Expr ζ ℓ (ι.casesEnd + arity) := fun r =>
    .var ⟨ι.casesEnd + (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨ι.allCtorNfields t c + r.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let is := fun i => E.allTargetIndex η ls ps' t c fds i
  let ctorApp :=
    match t, c, fds, recFds with
    | .inl s₀, c, fds, recFds => .ctor η s₀ c ls ps' fds recFds
    | .inr a, c, fds, recFds =>
      let I := (E.get η).block
      let aux := I.auxSorts a
      let h := aux.ctorArity_eq c
      .ctor aux.head aux.sort (c.cast aux.nctors_eq.symm)
        (I.auxLevels a ls) (I.auxParams η a ls ps')
        (fun f => fds (f.cast h.1)) (fun r => recFds (r.cast h.2))
  let prefixVars : Fin ι.casesEnd → Expr ζ ℓ (ι.casesEnd + arity) :=
    fun v => .var ⟨v.val, by omega⟩
  (((recrHeadSpecWithPerm E η t ls l d).term.wkClosed.apps prefixVars).apps is).app ctorApp

/-- `StageOwnerOK K η` holds iff all head rules are permitted at `η` under `K`
(automatic when `K = .all`; excludes the new head in private formation stages F/C/R₀). -/
def StageOwnerOK {ζ : Sigs} {ι : IndSig} (K : HeadRuleSet ζ) (η : Head ζ (.inductive ι)) : Prop :=
  ∀ k : HeadRuleKind, K.allow η k

/-- Split a positional field index in `Fin (nfields + nrecFields)` at the ordinary-field count. -/
def splitFields {a b : Nat} (i : Fin (a + b)) : Fin a ⊕ Fin b :=
  if h : i.val < a then
    .inl ⟨i.val, h⟩
  else
    .inr ⟨i.val - a, by omega⟩

/-- Public field `f` syntactically occurs in some later public field `k > f` of the
public constructor telescope `srcFields` (`nbe.rs:4255-4264` `pi_uses_binder`). -/
def SrcFieldMentioned {ζ : Sigs} {ι : IndSig} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    (srcFields : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl sSort) c))
    (f : Nat) : Prop :=
  ∃ (k : Nat) (_hk : k < ι.allCtorArity (.inl sSort) c) (_hfk : f < k),
    (srcFields.entry (p := ι.nparams + k) (by omega) (by omega)).mentions
      ⟨ι.nparams + f, by omega⟩ = true

/-- Telescope-wide projection admissibility:
`GenericProjOK` for the target field `idx` and for every earlier public field `f < idx.val`
syntactically mentioned anywhere in the remaining public constructor telescope `srcFields`. -/
def TelescopeProjOK {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    (ηU : Head ζ (.inductive PUnit.sig)) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
    (hi : IsEmpty (Fin (ι.nindices sSort))) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ) (v : Level ℓ)
    (perm : Perm (ι.allCtorArity (.inl sSort) c))
    (srcFields : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl sSort) c))
    (idx : Fin (ι.allCtorArity (.inl sSort) c)) : Prop :=
  GenericProjOK E η ηU sSort c hi ls v (splitFields (perm.toMeta idx)) ∧
  ∀ (f : Nat) (_hfi : f < idx.val) (hft : f < ι.allCtorArity (.inl sSort) c),
    SrcFieldMentioned srcFields f →
    ∃ v_f : Level ℓ,
      GenericProjOK E η ηU sSort c hi ls v_f (splitFields (perm.toMeta ⟨f, hft⟩))

theorem TelescopeProjOK.instL {ζ : Sigs} {E : Env ζ} {ι : IndSig} {η : Head ζ (.inductive ι)}
    {ηU : Head ζ (.inductive PUnit.sig)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {ℓ ℓ' : Nat} {ls : Fin ι.nlevels → Level ℓ} {v : Level ℓ}
    {perm : Perm (ι.allCtorArity (.inl sSort) c)}
    {srcFields : Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity (.inl sSort) c)}
    {idx : Fin (ι.allCtorArity (.inl sSort) c)}
    (h : TelescopeProjOK E η ηU sSort c hi ls v perm srcFields idx)
    (ls' : Param ℓ → Level ℓ') :
    TelescopeProjOK E η ηU sSort c hi (fun q => (ls q){ls'}) (v{ls'}) perm srcFields idx :=
  ⟨h.1.instL ls', fun f hfi hft hm =>
    let ⟨vf, hgp⟩ := h.2 f hfi hft hm
    ⟨vf{ls'}, hgp.instL ls'⟩⟩

/-! ### Private formation stages (`F`, `C`, `R₀`) and inductive block correspondence -/

/-- Stage `F` head-rule set (`lab/ideas/kernel-soundness/inductive-admission.md:30-38`): earlier heads unrestricted,
new inductive head permits `.indDF` only (no constructors, no recursor, no ι/projections on `Head.here`). -/
def stageFRules {ζ₀ : Sigs} {ι : IndSig} : HeadRuleSet (ζ₀.snoc (.inductive ι)) :=
  HeadRuleSet.noRec

/-- Stage `C` head-rule set: earlier heads unrestricted, new head permits `.indDF` and `.ctorDF`. -/
def stageCRules {ζ₀ : Sigs} {ι : IndSig} : HeadRuleSet (ζ₀.snoc (.inductive ι)) where
  allow := fun η k =>
    match η with
    | .there _ => True
    | .here    => k = .indDF ∨ k = .ctorDF

/-- Stage `R₀` head-rule set: earlier heads unrestricted, new head permits `.indDF`, `.ctorDF`,
and `.recrDF` (no ι / auxIota / etaStruct rules yet). -/
def stageR0Rules {ζ₀ : Sigs} {ι : IndSig} : HeadRuleSet (ζ₀.snoc (.inductive ι)) where
  allow := fun η k =>
    match η with
    | .there _ => True
    | .here    => k = .indDF ∨ k = .ctorDF ∨ k = .recrDF

/-- `TypedFieldExchange`:
requires well-formed public and positional field contexts in `stageFRules`, well-typed inverse
variable substitutions `toPubSubst` / `toPosSubst` induced by `ctorPerm`, explicit `TypeEqR`
domain agreement for every ordinary and recursive field (carrying binder telescopes, target sorts,
and recursive indices), result-index well-typedness in `stageFRules`, and strict public-order
alignment of IH slots with their exact recursive fields. -/
def TypedFieldExchange {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) : Prop :=
  let E₁ := E₀.snoc (.inductive I)
  let K := stageFRules (ζ₀ := ζ₀) (ι := ι)
  let arity := ι.allCtorArity s c
  let p := decor.ctorPerm s c
  let paramsCtx := I.params.map (.step (sig := .inductive ι) .refl)
  let pubCtx : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + arity) :=
    paramsCtx ++ decor.srcFields s c
  let posFieldsCore := E₁.allFieldTele .here Level.param
    (fun q => .var ⟨q.val, q.isLt⟩) s c
  let posCtx : Ctx (ζ₀.snoc (.inductive ι)) ι.nlevels 0 (ι.nparams + arity) :=
    paramsCtx ++ posFieldsCore.castEnd (by dsimp [arity, IndSig.allCtorArity]; omega)
  let toPubSubst : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + arity) (ι.nparams + arity) :=
    fun v =>
      if h : v.val < ι.nparams then .var v
      else
        let pos : Fin arity := ⟨v.val - ι.nparams, by omega⟩
        .var ⟨ι.nparams + (p.toLean pos).val, by have := (p.toLean pos).isLt; omega⟩
  let toPosSubst : Subst (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + arity) (ι.nparams + arity) :=
    fun v =>
      if h : v.val < ι.nparams then .var v
      else
        let pub : Fin arity := ⟨v.val - ι.nparams, by omega⟩
        .var ⟨ι.nparams + (p.toMeta pub).val, by have := (p.toMeta pub).isLt; omega⟩
  let psPub : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; omega⟩
  let fdsPub : Fin (ι.allCtorNfields s c) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + arity) :=
    fun f => .var ⟨ι.nparams + (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).val,
      by have := (p.toLean ⟨f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩).isLt; omega⟩
  let psPos : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + arity) :=
    fun q => .var ⟨q.val, by have := q.isLt; omega⟩
  let fdsPos : Fin (ι.allCtorNfields s c) → Expr (ζ₀.snoc (.inductive ι)) ι.nlevels (ι.nparams + arity) :=
    fun f => .var ⟨ι.nparams + f.val, by dsimp [arity, IndSig.allCtorArity]; omega⟩
  CtxWFR E₁ K pubCtx ∧
  CtxWFR E₁ K posCtx ∧
  SubstWFR E₁ K posCtx pubCtx toPubSubst ∧
  SubstWFR E₁ K pubCtx posCtx toPosSubst ∧
  (∀ v : Var (ι.nparams + arity), (toPubSubst v).subst toPosSubst = .var v) ∧
  (∀ v : Var (ι.nparams + arity), (toPosSubst v).subst toPubSubst = .var v) ∧
  -- Carry every ordinary and recursive field domain in BOTH directions (`toPubSubst` & `toPosSubst`):
  (∀ f : Fin arity,
    TypeEqR E₁ K pubCtx
      (pubCtx.get ⟨ι.nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩)
      ((posCtx.get ⟨ι.nparams + f.val, by have := f.isLt; omega⟩).subst toPubSubst) ∧
    TypeEqR E₁ K posCtx
      (posCtx.get ⟨ι.nparams + f.val, by have := f.isLt; omega⟩)
      ((pubCtx.get ⟨ι.nparams + (p.toLean f).val, by have := (p.toLean f).isLt; omega⟩).subst toPosSubst)) ∧
  -- Carry result indices between positional and public presentations in BOTH directions:
  (∀ k : Fin (ι.allNindices s),
    (∃ tyPub, DefeqR E₁ K pubCtx
      (E₁.allTargetIndex .here Level.param psPub s c fdsPub k)
      ((E₁.allTargetIndex .here Level.param psPos s c fdsPos k).subst toPubSubst) tyPub) ∧
    (∃ tyPos, DefeqR E₁ K posCtx
      (E₁.allTargetIndex .here Level.param psPos s c fdsPos k)
      ((E₁.allTargetIndex .here Level.param psPub s c fdsPub k).subst toPosSubst) tyPos)) ∧
  -- Strict public-field order alignment of IH slots (`publicIhOrder` vs `allCtorIhFieldPos`)
  -- and exact IH recursive-field domain transport at each selected public field:
  (∀ (q : Fin (ι.allCtorNIhs s c)),
    let coreIdx := publicIhCoreIdx decor s c q
    let posField := ι.allCtorIhFieldPos s c coreIdx
    let pubField := p.toLean posField
    TypeEqR E₁ K pubCtx
      (pubCtx.get ⟨ι.nparams + pubField.val, by have := pubField.isLt; omega⟩)
      ((posCtx.get ⟨ι.nparams + posField.val, by have := posField.isLt; omega⟩).subst toPubSubst)) ∧
  (∀ (q₁ q₂ : Fin (ι.allCtorNIhs s c)),
    q₁.val < q₂.val →
    let f₁ := publicIhCoreIdx decor s c q₁
    let f₂ := publicIhCoreIdx decor s c q₂
    (p.toLean (ι.allCtorIhFieldPos s c f₁)).val < (p.toLean (ι.allCtorIhFieldPos s c f₂)).val)

/-- Structural raw universe tree decoded from `CapturedArenas` (for exact structural equality
in nested discovery keys, never semantic level equivalence). -/
inductive RawUniv where
  | zero
  | param (nm : Lean.Name)
  | succ (u : RawUniv)
  | max (a b : RawUniv)
  | imax (a b : RawUniv)
  deriving DecidableEq

/-- Structural raw expression tree decoded from `CapturedArenas` (for exact structural key
comparison and FIFO nested discovery in `lab/ideas/kernel-soundness/inductive-admission.md` §§6–7). -/
inductive RawExpr where
  | bound (idx : Nat)
  | sort (u : RawUniv)
  | const (nm : Lean.Name) (us : List RawUniv)
  | app (f a : RawExpr)
  | lam (ty body : RawExpr)
  | pi (ty body : RawExpr)
  | letE (ty val body : RawExpr)
  | proj (owner : Lean.Name) (idx : Nat) (struct : RawExpr)
  | natLit (n : Nat)
  | strLit (s : String)
  deriving DecidableEq

/-- Interpret a `RawUniv` against an ordered list of decoded level parameter names `psNames`. -/
def rawUnivToLevel (psNames : List Lean.Name) : RawUniv → Option (Level psNames.length)
  | .zero => some .zero
  | .param nm =>
    match psNames.findIdx? (· == nm) with
    | some idx =>
      if h : idx < psNames.length then some (.param ⟨idx, h⟩) else none
    | none => none
  | .succ a => (rawUnivToLevel psNames a).map .succ
  | .max a b => do
    let la ← rawUnivToLevel psNames a
    let lb ← rawUnivToLevel psNames b
    some (.max la lb)
  | .imax a b => do
    let la ← rawUnivToLevel psNames a
    let lb ← rawUnivToLevel psNames b
    some (.imax la lb)

/-- Capture-avoiding level substitution on `RawUniv`. -/
def rawUnivSubst (pNames : List Lean.Name) (ls : List RawUniv) : RawUniv → RawUniv
  | .zero => .zero
  | .param nm =>
    match pNames.findIdx? (· == nm) with
    | some idx => ls[idx]?.getD (.param nm)
    | none => .param nm
  | .succ a => .succ (rawUnivSubst pNames ls a)
  | .max a b => .max (rawUnivSubst pNames ls a) (rawUnivSubst pNames ls b)
  | .imax a b => .imax (rawUnivSubst pNames ls a) (rawUnivSubst pNames ls b)

/-- Convert a `Ctx` into a `LocalTele` of pure variable binders (no `let`s). -/
def LocalContext.ofCtx {ζ : Sigs} {ℓ : Nat} : {n : Nat} → Ctx ζ ℓ 0 n → LocalContext ζ ℓ n n
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => (LocalContext.ofCtx Γ).snocVar A

/-- Global 0-based minor index of constructor `(idx, c)` across primary then auxiliary sorts. -/
def globalMinorIdx {ι : IndSig} (idx : ι.SortIdx) (c : Fin (ι.allNctors idx)) : Nat :=
  match idx with
  | .inl s => (Fin.encodeSigma ι.nctors ⟨s, c⟩).val
  | .inr a => Fin.sum ι.nctors + (Fin.encodeSigma ι.auxNctors ⟨a, c⟩).val

/-- Well-formedness of a `LocalTele` under `E`: at each prefix `A[σ]` is a type and a `let`
has `v[σ] : A[σ]`, with `σ = Ξ.letSubst` at that prefix. -/
inductive LocalContextWF {ζ : Sigs} (E : Env ζ) {ℓ : Nat} :
    {n m : Nat} → LocalContext ζ ℓ n m → Prop where
  | nil : LocalContextWF E .nil
  | snocVar {n m} {Ξ : LocalContext ζ ℓ n m} {A} {u : Level ℓ} :
      LocalContextWF E Ξ →
      E[Ξ.toCtx] ⊢ A.subst Ξ.letSubst : .sort u →
      LocalContextWF E (Ξ.snocVar A)
  | snocLet {n m} {Ξ : LocalContext ζ ℓ n m} {A v} {u : Level ℓ} :
      LocalContextWF E Ξ →
      E[Ξ.toCtx] ⊢ A.subst Ξ.letSubst : .sort u →
      E[Ξ.toCtx] ⊢ v.subst Ξ.letSubst : A.subst Ξ.letSubst →
      LocalContextWF E (Ξ.snocLet A v)

end Leap.EndStatement
