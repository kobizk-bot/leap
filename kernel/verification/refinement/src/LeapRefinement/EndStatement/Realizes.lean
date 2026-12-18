module

public import LeapRefinement.EndStatement.Syntax
public import SessionTheory.DiscoverRun

/-!
# End Statement: Declarations, Inductive Blocks, `Realizes`, `CatalogueEq`, and `AxiomLedger`

Declarations, inductive blocks, `Realizes`, `CatalogueEq`, and `AxiomLedger` for M1–M3
(`HistoryCut` has `.fresh` and `.snoc` only; `.loaded`/`.imported` cuts and `BaseEq`/`ReplayEq`
belong to M4).
-/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-! ### Structural syntax comparison across arenas -/

/-- Installed-row safety predicate `SafeDecl(d) := ¬d.unsafe_ ∧ ¬d.partial` (`env.rs:84-92`). -/
def SafeDecl (d : Kernel.env.Decl) : Prop :=
  d.unsafe_ = false ∧ d.«partial» = false

/-- Two name handles in possibly distinct arenas denote the exact same structural `Lean.Name`. -/
def NameHandleEq (keys₁ keys₂ : Nat → Option Kernel.env.NameKey) (n₁ n₂ : U32) : Prop :=
  ∃ nm : Lean.Name, NameKeyDenotes keys₁ n₁ nm ∧ NameKeyDenotes keys₂ n₂ nm

/-- Raw ordered universe-tree comparison across arenas (before quotienting into `Metalean.Level`),
comparing parameter names structurally via `NameHandleEq`. -/
inductive UnivTreeEq (a₁ a₂ : CapturedArenas) : U32 → U32 → Prop where
  | zero {l₁ l₂} :
      a₁.levels l₁.val = some .Zero → a₂.levels l₂.val = some .Zero →
      UnivTreeEq a₁ a₂ l₁ l₂
  | param {l₁ l₂ p₁ p₂} :
      a₁.levels l₁.val = some (.Param p₁) → a₂.levels l₂.val = some (.Param p₂) →
      NameHandleEq a₁.keys a₂.keys p₁ p₂ →
      UnivTreeEq a₁ a₂ l₁ l₂
  | succ {l₁ l₂ x₁ x₂} :
      a₁.levels l₁.val = some (.Succ x₁) → a₂.levels l₂.val = some (.Succ x₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ l₁ l₂
  | max {l₁ l₂ x₁ y₁ x₂ y₂} :
      a₁.levels l₁.val = some (.Max x₁ y₁) → a₂.levels l₂.val = some (.Max x₂ y₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ y₁ y₂ → UnivTreeEq a₁ a₂ l₁ l₂
  | imax {l₁ l₂ x₁ y₁ x₂ y₂} :
      a₁.levels l₁.val = some (.IMax x₁ y₁) → a₂.levels l₂.val = some (.IMax x₂ y₂) →
      UnivTreeEq a₁ a₂ x₁ x₂ → UnivTreeEq a₁ a₂ y₁ y₂ → UnivTreeEq a₁ a₂ l₁ l₂

/-- Raw structural expression-tree comparison across captured and installed arenas, preserving
raw universe order, binder annotations, constant names, projection owners, and literal contents. -/
inductive ExprTreeEq (a₁ a₂ : CapturedArenas) : U32 → U32 → Prop where
  | bound {e₁ e₂ idx} :
      a₁.nodes e₁.val = some (.Bound idx) → a₂.nodes e₂.val = some (.Bound idx) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | free {e₁ e₂ fv} :
      a₁.nodes e₁.val = some (.Free fv) → a₂.nodes e₂.val = some (.Free fv) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | sort {e₁ e₂ l₁ l₂} :
      a₁.nodes e₁.val = some (.«Sort» l₁) → a₂.nodes e₂.val = some (.«Sort» l₂) →
      UnivTreeEq a₁ a₂ l₁ l₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | const {e₁ e₂ c₁ c₂ us₁ us₂} :
      a₁.nodes e₁.val = some (.Const c₁ us₁) → a₂.nodes e₂.val = some (.Const c₂ us₂) →
      NameHandleEq a₁.keys a₂.keys c₁ c₂ →
      List.Forall₂ (UnivTreeEq a₁ a₂) (UniverseArgs.toList us₁) (UniverseArgs.toList us₂) →
      ExprTreeEq a₁ a₂ e₁ e₂
  | app {e₁ e₂ f₁ a₁' f₂ a₂'} :
      a₁.nodes e₁.val = some (.App f₁ a₁') → a₂.nodes e₂.val = some (.App f₂ a₂') →
      ExprTreeEq a₁ a₂ f₁ f₂ → ExprTreeEq a₁ a₂ a₁' a₂' → ExprTreeEq a₁ a₂ e₁ e₂
  | lam {e₁ e₂ t₁ b₁ t₂ b₂} :
      a₁.nodes e₁.val = some (.Lam t₁ b₁) → a₂.nodes e₂.val = some (.Lam t₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ b₁ b₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | pi {e₁ e₂ t₁ b₁ t₂ b₂} :
      a₁.nodes e₁.val = some (.Pi t₁ b₁) → a₂.nodes e₂.val = some (.Pi t₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ b₁ b₂ → ExprTreeEq a₁ a₂ e₁ e₂
  | letE {e₁ e₂ t₁ v₁ b₁ t₂ v₂ b₂} :
      a₁.nodes e₁.val = some (.Let t₁ v₁ b₁) → a₂.nodes e₂.val = some (.Let t₂ v₂ b₂) →
      ExprTreeEq a₁ a₂ t₁ t₂ → ExprTreeEq a₁ a₂ v₁ v₂ → ExprTreeEq a₁ a₂ b₁ b₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | proj {e₁ e₂ o₁ o₂ idx s₁ s₂} :
      a₁.nodes e₁.val = some (.Proj o₁ idx s₁) → a₂.nodes e₂.val = some (.Proj o₂ idx s₂) →
      NameHandleEq a₁.keys a₂.keys o₁ o₂ → ExprTreeEq a₁ a₂ s₁ s₂ →
      ExprTreeEq a₁ a₂ e₁ e₂
  | natLit {e₁ e₂ k₁ k₂} :
      a₁.nodes e₁.val = some (.Nat k₁) → a₂.nodes e₂.val = some (.Nat k₂) →
      k₁.val = k₂.val → ExprTreeEq a₁ a₂ e₁ e₂
  | strLit {e₁ e₂ s₁ s₂} :
      a₁.nodes e₁.val = some (.Str s₁) → a₂.nodes e₂.val = some (.Str s₂) →
      s₁ = s₂ → ExprTreeEq a₁ a₂ e₁ e₂

/-! ### Physical cut placements and exact `resolve` / `support` binding equations -/

/-- All installed `(rowKey, occurrence, decl, postArenas)` rows accumulated along an M1–M3
`HistoryCut` in installation order. -/
def cutNamedRows : HistoryCut → List (U32 × Occurrence × Kernel.env.Decl × CapturedArenas)
  | .fresh _ => []
  | .snoc h ev =>
    cutNamedRows h ++
    (ev.rows.rows.zipIdx).map fun ((k, d), pos) =>
      (k, { epoch := ev.epoch, eventIdx := ev.captured.eventIdx, rowInBlock := pos },
        d, ev.rows.postArenas)

/-- Exact physical resolution and reserved-spelling support equations `BindingTableAt`:
- `B.resolve slot = some occ` iff `occ` is an installed placement in `cutNamedRows h` whose
  structural name equals `slot`'s `NameKeyDenotes` in `sc.arenas`.
- `B.support k = some occ` iff `k ∈ fixedSpellings` and `occ` is an installed placement in
  `cutNamedRows h` whose exact structural name is `k` (never aliasing another name or non-fixed spelling).
(For M1–M3 there are no restricting module views, so `visible = True` and `route = id`.) -/
def BindingTableAt (h : HistoryCut) (sc : ReadScope) {ζ : Sigs} {E : Env ζ}
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre) : Prop :=
  (∀ (slot : U32) (occ : Occurrence),
    B.resolve slot = some occ ↔
      ∃ (rowKey : U32) (d : Kernel.env.Decl) (rowArenas : CapturedArenas),
        (rowKey, occ, d, rowArenas) ∈ cutNamedRows h ∧
        NameHandleEq sc.arenas.keys rowArenas.keys slot rowKey) ∧
  (∀ (k : Lean.Name) (occ : Occurrence),
    B.support k = some occ ↔
      k ∈ fixedSpellings ∧
      ∃ (rowKey : U32) (d : Kernel.env.Decl) (rowArenas : CapturedArenas),
        (rowKey, occ, d, rowArenas) ∈ cutNamedRows h ∧
        NameKeyDenotes rowArenas.keys rowKey k)

/-- `ScopeResolveEq h W`: every completed read scope of `W` satisfies `BindingTableAt h sc`. -/
def ScopeResolveEq (h : HistoryCut) (W : World) : Prop :=
  ∀ (sc : ReadScope), sc.stage = .completed → BindingTableAt h sc (W.atScope sc)

/-! ### Duplicate comparator (`sigEq`, `formerEq`, `ctorEq`, `single`, `duplicate`, lines 349–373) -/

/-- Safety `(unsafe, partial)` flag pair for a submitted `declaration.Safety`. -/
def safetyFlags : Kernel.declaration.Safety → Bool × Bool
  | .Safe    => (false, false)
  | .Unsafe  => (true, false)
  | .Partial => (false, true)

/-- Installed row `(unsafe, partial)` flag pair. -/
def declFlags (r : Kernel.env.Decl) : Bool × Bool :=
  (r.unsafe_, r.«partial»)

/-- Extract `(induct, nparams, nfields, unsafe)` for `ctorEq`:
from `r.identity` when it is `.Constructor`, otherwise from `r.kind` when `.Constructor` and `r.unsafe_`. -/
def constructorFields (r : Kernel.env.Decl) : Option (U32 × Usize × Usize × Bool) :=
  match r.identity with
  | some (.Constructor ind np nf u) => some (ind, np, nf, u)
  | _ =>
    match r.kind with
    | .Constructor ind np nf => some (ind, np, nf, r.unsafe_)
    | _ => none

/-- Exact `sigEq` for duplicate comparison. -/
def dupSigEq (arenas : CapturedArenas) (s : Kernel.declaration.Signature)
    (r : Kernel.env.Decl) : Prop :=
  s.«name» = r.«name» ∧
  s.params.val = r.params.val ∧
  ExprTreeEq arenas arenas s.ty r.ty

/-- Canonical quotient primitive signature formula matching `lab/ideas/kernel-soundness/inductive-admission.md:279-298`. -/
def QuotKindMatches : Kernel.declaration.QuotientKind → KQuotKind × String
  | .«Type»      => (.type, "type")
  | .Constructor => (.mk,   "ctor")
  | .Lift        => (.lift, "lift")
  | .Induction   => (.ind,  "ind")

/-- Exact `formerEq` for duplicate inductive comparison. -/
def dupFormerEq (arenas : CapturedArenas) (b : Kernel.declaration.InductiveBlock)
    (i : Kernel.declaration.Inductive) (r : Kernel.env.Decl) : Prop :=
  dupSigEq arenas i.signature r ∧
  r.«partial» = false ∧
  ∃ (np ni nested : Usize) (recursive reflexive : Bool) (ctorsVec allVec : alloc.vec.Vec U32),
    np.val = b.params.val ∧
    ni.val = i.indices.val ∧
    ctorsVec.val = (i.constructors.val.map fun c => c.signature.«name») ∧
    allVec.val = (b.types.val.map fun t => t.signature.«name») ∧
    r.identity = some (.Inductive np ni ctorsVec allVec nested recursive reflexive i.unsafe_)

/-- Exact `ctorEq` for duplicate inductive comparison. -/
def dupCtorEq (arenas : CapturedArenas) (b : Kernel.declaration.InductiveBlock)
    (i : Kernel.declaration.Inductive) (c : Kernel.declaration.Constructor)
    (r : Kernel.env.Decl) : Prop :=
  dupSigEq arenas c.signature r ∧
  r.«partial» = false ∧
  ∃ (np nf : Usize),
    np.val = b.params.val ∧
    nf.val = c.fields.val ∧
    constructorFields r = some (i.signature.«name», np, nf, c.unsafe_)

/-- Exact `single` comparator for non-block duplicate declarations. `fpRel v f` states that the
128-bit structural fingerprint of `v` in the pre-call
input equals `f`. -/
def dupSingle (arenas : CapturedArenas) (fpRel : U32 → U128 → Prop)
    (d : Kernel.declaration.Declaration) (r : Kernel.env.Decl) : Prop :=
  match d with
  | .Axiom sig u =>
    dupSigEq arenas sig r ∧
    r.kind = .Axiom ∧ r.identity = none ∧ declFlags r = (u, false)
  | .Definition sig v h s =>
    dupSigEq arenas sig r ∧
    ∃ w, r.kind = .Definition w h ∧ ExprTreeEq arenas arenas v w ∧ declFlags r = safetyFlags s
  | .Theorem sig v =>
    dupSigEq arenas sig r ∧
    r.kind = .Opaque ∧ declFlags r = (false, false) ∧
    ((∃ w, r.identity = some (.Body w true) ∧ ExprTreeEq arenas arenas v w) ∨
     (∃ f, r.identity = some (.Theorem f) ∧ fpRel v f))
  | .Opaque sig v u =>
    dupSigEq arenas sig r ∧
    r.kind = .Opaque ∧ declFlags r = (u, false) ∧
    ∃ w, r.identity = some (.Body w false) ∧ ExprTreeEq arenas arenas v w
  | .Quotient sig k =>
    dupSigEq arenas sig r ∧
    r.kind = .Quot (QuotKindMatches k).2 ∧ declFlags r = (false, false)
  | .Inductive _ | .MutualDefinitions _ _ => False

/-- Exact pre-call membership and pending/settled status check for one duplicate `InstalledEntry`
against settled history `H` and pending queue `Q`. -/
def EntryStatusInCut (H : HistoryCut) (Q : List SubmittedRecord) (e : InstalledEntry) : Prop :=
  if e.settled then
    ∃ arenas, (e.key, e.occ, e.decl, arenas) ∈ cutNamedRows H
  else
    ∃ sub ∈ Q, ∃ pos,
      sub.rows.rows[pos]? = some (e.key, e.decl) ∧
      e.occ = { epoch := sub.epoch, eventIdx := sub.captured.eventIdx, rowInBlock := pos }

/-- Exact `duplicate(P, d, os)` comparator:
- nonempty duplicate-free submitted member keys `ks = submittedPrimaryNames d`;
- exact ordered full membership `existing.map InstalledEntry.key = ks` (refuting partial overlaps
  and omissions);
- exact pre-call settled/pending status against `(H, Q)` (refuting flipping pending ↔ settled);
- kind-specific signature/flags/body/fingerprint agreement (`dupSingle` / `dupFormerEq` / `dupCtorEq`). -/
def DuplicateMatches (H : HistoryCut) (Q : List SubmittedRecord) (arenas : CapturedArenas)
    (fpRel : U32 → U128 → Prop) (d : Kernel.declaration.Declaration)
    (existing : List InstalledEntry) : Prop :=
  let ks := submittedPrimaryNames d
  ks ≠ [] ∧
  ks.Nodup ∧
  existing.map InstalledEntry.key = ks ∧
  (∀ e ∈ existing, EntryStatusInCut H Q e) ∧
  match d with
  | .MutualDefinitions defs s =>
    List.Forall₂ (fun a e =>
      dupSingle arenas fpRel (.Definition a.signature a.value a.hints s) e.decl) defs.val existing
  | .Inductive b =>
    (∀ i ∈ b.types.val,
      ∃ eI ∈ existing, eI.key = i.signature.«name» ∧ dupFormerEq arenas b i eI.decl ∧
      ∀ c ∈ i.constructors.val,
        ∃ eC ∈ existing, eC.key = c.signature.«name» ∧ dupCtorEq arenas b i c eC.decl)
  | _ =>
    ∃ e, existing = [e] ∧ dupSingle arenas fpRel d e.decl

/-- Exact signature-level metadata match between a submitted `Signature` and an installed `Decl`. -/
def InstalledSigMatches (preArenas postArenas : CapturedArenas)
    (sig : Kernel.declaration.Signature) (d : Kernel.env.Decl) : Prop :=
  NameHandleEq preArenas.keys postArenas.keys sig.«name» d.«name» ∧
  List.Forall₂ (NameHandleEq preArenas.keys postArenas.keys) sig.params.val d.params.val ∧
  ExprTreeEq preArenas postArenas sig.ty d.ty

/-- Exact structural fresh-row check `ExactFreshRows`: nonempty distinct submitted keys, empty
`removed`, unique canonical role order with every
expected public role occupied once (matching exact `Kind`, `Identity`, flags, and common `nested`
count read from retained former metadata) and zero extra keys. -/
def ExactFreshRows (preArenas : CapturedArenas) (fpRel : U32 → U128 → Prop)
    (d : Kernel.declaration.Declaration) (delta : RowDelta) : Prop :=
  let ks := submittedPrimaryNames d
  ks ≠ [] ∧
  ks.Nodup ∧
  delta.removed = [] ∧
  CanonicalDeltaOrder preArenas.keys delta.postArenas.keys d delta.rows ∧
  match d with
  | .Axiom sig u =>
    ∃ r, delta.rows = [(sig.«name», r)] ∧ r.kind = .Axiom ∧ r.identity = none ∧
      declFlags r = (u, false) ∧
      InstalledSigMatches preArenas delta.postArenas sig r
  | .Definition sig v h s =>
    ∃ r w, delta.rows = [(sig.«name», r)] ∧ r.kind = .Definition w h ∧ r.identity = none ∧
      declFlags r = safetyFlags s ∧
      InstalledSigMatches preArenas delta.postArenas sig r ∧
      ExprTreeEq preArenas delta.postArenas v w
  | .Theorem sig v =>
    ∃ r, delta.rows = [(sig.«name», r)] ∧ r.kind = .Opaque ∧
      declFlags r = (false, false) ∧
      InstalledSigMatches preArenas delta.postArenas sig r ∧
      ((∃ w, r.identity = some (.Body w true) ∧ ExprTreeEq preArenas delta.postArenas v w) ∨
       (∃ f, r.identity = some (.Theorem f) ∧ fpRel v f))
  | .Opaque sig v u =>
    ∃ r w, delta.rows = [(sig.«name», r)] ∧ r.kind = .Opaque ∧
      declFlags r = (u, false) ∧
      InstalledSigMatches preArenas delta.postArenas sig r ∧
      r.identity = some (.Body w false) ∧
      ExprTreeEq preArenas delta.postArenas v w
  | .Quotient sig k =>
    ∃ r, delta.rows = [(sig.«name», r)] ∧ r.kind = .Quot (QuotKindMatches k).2 ∧
      r.identity = none ∧
      declFlags r = (false, false) ∧
      InstalledSigMatches preArenas delta.postArenas sig r
  | .MutualDefinitions defs s =>
    s ≠ .Safe ∧
    defs.val.length = delta.rows.length ∧
    List.Forall₂ (fun a p =>
      ∃ w, p.1 = a.signature.«name» ∧ p.2.kind = .Definition w a.hints ∧
        p.2.identity = none ∧
        declFlags p.2 = safetyFlags s ∧
        InstalledSigMatches preArenas delta.postArenas a.signature p.2 ∧
        ExprTreeEq preArenas delta.postArenas a.value w)
      defs.val delta.rows
  | .Inductive blk =>
    let m := blk.types.val.length
    let C := indTotalCtors blk
    ∃ (hm : 0 < blk.types.val.length) (N : Nat) (recFlag reflFlag : Bool),
      let u0 := (blk.types.val[0]'hm).unsafe_
      delta.rows.length = m + C + m + N ∧
      -- Ordinals `0 .. m-1`: primary formers `T_s`, carrying common `nested = N`, exact `Kind.Inductive`
      -- and retained `Identity.Inductive`:
      (∀ (s : Fin m),
        let ind := blk.types.val[s.val]
        ind.unsafe_ = u0 ∧
        ∃ r pSz iSz ctorsV allV nSz resLvl idxLvl
          pSz' iSz' ctorsV' allV' nSz' rec' refl',
          delta.rows[indFormerOrd s.val]? = some (ind.signature.«name», r) ∧
          InstalledSigMatches preArenas delta.postArenas ind.signature r ∧
          r.unsafe_ = u0 ∧ r.«partial» = false ∧
          r.kind = .Inductive pSz iSz ctorsV recFlag reflFlag nSz allV resLvl idxLvl ∧
          pSz.val = blk.params.val ∧
          iSz.val = ind.indices.val ∧
          nSz.val = N ∧
          List.Forall₂ (NameHandleEq preArenas.keys delta.postArenas.keys)
            (ind.constructors.val.map fun ct => ct.signature.«name») ctorsV.val ∧
          List.Forall₂ (NameHandleEq preArenas.keys delta.postArenas.keys)
            (blk.types.val.map fun ty => ty.signature.«name») allV.val ∧
          r.identity = some (.Inductive pSz' iSz' ctorsV' allV' nSz' rec' refl' u0) ∧
          pSz'.val = blk.params.val ∧
          iSz'.val = ind.indices.val ∧
          nSz'.val = N ∧
          List.Forall₂ (NameHandleEq preArenas.keys delta.postArenas.keys)
            (ind.constructors.val.map fun ct => ct.signature.«name») ctorsV'.val ∧
          List.Forall₂ (NameHandleEq preArenas.keys delta.postArenas.keys)
            (blk.types.val.map fun ty => ty.signature.«name») allV'.val) ∧
      -- Ordinals `m .. m+C-1`: primary constructors `T_s.ctors[c]` with exact `Kind.Constructor`:
      (∀ (s : Fin m) (c : Fin blk.types.val[s.val].constructors.val.length),
        let ind := blk.types.val[s.val]
        let ct := ind.constructors.val[c.val]
        ct.unsafe_ = u0 ∧
        ∃ r indKey pSz fSz,
          delta.rows[indCtorOrd blk s.val c.val]? = some (ct.signature.«name», r) ∧
          InstalledSigMatches preArenas delta.postArenas ct.signature r ∧
          r.unsafe_ = u0 ∧ r.«partial» = false ∧
          r.kind = .Constructor indKey pSz fSz ∧
          NameHandleEq preArenas.keys delta.postArenas.keys ind.signature.«name» indKey ∧
          pSz.val = blk.params.val ∧
          fSz.val = ct.fields.val ∧
          (∀ id, r.identity = some id →
            ∃ indKey' pSz' fSz',
              id = .Constructor indKey' pSz' fSz' u0 ∧
              NameHandleEq preArenas.keys delta.postArenas.keys ind.signature.«name» indKey' ∧
              pSz'.val = blk.params.val ∧
              fSz'.val = ct.fields.val)) ∧
      -- Ordinals `m+C .. m+C+m-1`: primary recursors `T_s.rec`:
      (∀ (s : Fin m),
        let ind := blk.types.val[s.val]
        ∃ recKey recDecl famName nP nI nM nMin rules kF indNm,
          delta.rows[indRecrOrd blk s.val]? = some (recKey, recDecl) ∧
          NameKeyDenotes preArenas.keys ind.signature.«name» famName ∧
          NameKeyDenotes delta.postArenas.keys recKey (.str famName "rec") ∧
          recDecl.unsafe_ = u0 ∧ recDecl.«partial» = false ∧ recDecl.identity = none ∧
          recDecl.kind = .Recursor nP nI nM nMin rules kF indNm ∧
          nP.val = blk.params.val ∧
          nI.val = ind.indices.val ∧
          nM.val = m + N ∧
          NameHandleEq preArenas.keys delta.postArenas.keys ind.signature.«name» indNm) ∧
      -- Ordinals `m+C+m .. m+C+m+N-1`: auxiliary recursors `T_0.rec_(a+1)`:
      (∀ (a : Fin N),
        let ind0 := blk.types.val[0]'(by omega)
        ∃ recKey recDecl fam0Name nP nI nM nMin rules kF indNm,
          delta.rows[indAuxRecrOrd blk a.val]? = some (recKey, recDecl) ∧
          NameKeyDenotes preArenas.keys ind0.signature.«name» fam0Name ∧
          NameKeyDenotes delta.postArenas.keys recKey (.str fam0Name s!"rec_{a.val + 1}") ∧
          recDecl.unsafe_ = u0 ∧ recDecl.«partial» = false ∧ recDecl.identity = none ∧
          recDecl.kind = .Recursor nP nI nM nMin rules kF indNm ∧
          nP.val = blk.params.val ∧
          nM.val = m + N)

/-- Preservation of epoch seed, composed `aboveSeed` prefix arrow, old coordinates, and old
decorations across a world extension `W₀ → W₁` with prefix arrow `ext : W₀.E.as ⟶ W₁.E.as`,
uniformly across all read scopes. -/
def BindingsExtend (W₀ W₁ : World) (ext : W₀.E.as ⟶ W₁.E.as)
    (added : List (Occurrence × RoleCoord (ζ := W₁.ζ))) : Prop :=
  W₁.ζseed = W₀.ζseed ∧
  HEq W₁.seedEnv W₀.seedEnv ∧
  HEq (Env.Prefix.trans W₀.aboveSeed ext) W₁.aboveSeed ∧
  ∀ (sc₀ sc₁ : ReadScope),
    let B₀ := W₀.atScope sc₀
    let B₁ := W₁.atScope sc₁
    (∀ o rc₀, B₀.coord o = some rc₀ → B₁.coord o = some (rc₀.map ext.sigs)) ∧
    (∀ o rc₁, B₁.coord o = some rc₁ →
      (∃ rc₀, B₀.coord o = some rc₀ ∧ rc₁ = rc₀.map ext.sigs) ∨ (o, rc₁) ∈ added) ∧
    (∀ p ∈ added, B₀.coord p.1 = none ∧ B₁.coord p.1 = some p.2) ∧
    (∀ {ι} (η : Head W₀.ζ (.inductive ι)) (d : IndBlockDecor W₀.E η),
      B₀.indDecor η = some d → B₁.indDecor (η.map ext.sigs) = some (d.map ext))

/-- Exact family-stage binding table `FamilyStageTable`:
pins the single shared stage-`F` binding table `B_F` to `B₀` extended only
by the submitted primary families `T_0, ..., T_{m-1}` at their ordinals `0 .. m-1`. -/
def FamilyStageTable {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (block : Kernel.declaration.InductiveBlock)
    (hns : ι.nsorts = block.types.val.length)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (epoch eventIdx : Nat) (preArenas : CapturedArenas)
    (B_F : BindingTable (E₀.snoc (.«inductive» I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))) :
    Prop :=
  let famOcc (s : Fin ι.nsorts) : Occurrence := { epoch, eventIdx, rowInBlock := indFormerOrd s.val }
  let stepPre : E₀.as ⟶ (E₀.snoc (.«inductive» I)).as := Env.Prefix.step .refl
  B_F.indDecor .here = some decor ∧
  (∀ {ι'} (η' : Head ζ₀ (.«inductive» ι')),
    B_F.indDecor (.there η') = (B₀.indDecor η').map (IndBlockDecor.map stepPre)) ∧
  (∀ o rc, B_F.coord o = some rc ↔
    (∃ s : Fin ι.nsorts, o = famOcc s ∧ rc = .ind .here s) ∨
    (∃ rc₀, B₀.coord o = some rc₀ ∧ rc = rc₀.map stepPre.sigs)) ∧
  (∀ slot occ, B_F.resolve slot = some occ ↔
    (∃ s : Fin ι.nsorts,
      let ind := block.types.val[s.val]'(by omega)
      NameHandleEq preArenas.keys preArenas.keys slot ind.signature.«name» ∧ occ = famOcc s) ∨
    (¬ (∃ s : Fin ι.nsorts,
      let ind := block.types.val[s.val]'(by omega)
      NameHandleEq preArenas.keys preArenas.keys slot ind.signature.«name») ∧
      B₀.resolve slot = some occ)) ∧
  (∀ k occ, B_F.support k = some occ ↔
    k ∈ fixedSpellings ∧
    ((∃ s : Fin ι.nsorts,
      let ind := block.types.val[s.val]'(by omega)
      NameKeyDenotes preArenas.keys ind.signature.«name» k ∧ occ = famOcc s) ∨
     (¬ (∃ s : Fin ι.nsorts,
      let ind := block.types.val[s.val]'(by omega)
      NameKeyDenotes preArenas.keys ind.signature.«name» k) ∧
      B₀.support k = some occ)))


/-- Decoding relation from a raw `U32` level handle in `arenas` to `RawUniv`. -/
inductive RawUnivTreeDenotes (arenas : CapturedArenas) : U32 → RawUniv → Prop where
  | zero {l} : arenas.levels l.val = some .Zero → RawUnivTreeDenotes arenas l .zero
  | param {l p nm} :
      arenas.levels l.val = some (.Param p) →
      NameKeyDenotes arenas.keys p nm →
      RawUnivTreeDenotes arenas l (.param nm)
  | succ {l a ua} :
      arenas.levels l.val = some (.Succ a) →
      RawUnivTreeDenotes arenas a ua →
      RawUnivTreeDenotes arenas l (.succ ua)
  | max {l a b ua ub} :
      arenas.levels l.val = some (.Max a b) →
      RawUnivTreeDenotes arenas a ua →
      RawUnivTreeDenotes arenas b ub →
      RawUnivTreeDenotes arenas l (.max ua ub)
  | imax {l a b ua ub} :
      arenas.levels l.val = some (.IMax a b) →
      RawUnivTreeDenotes arenas a ua →
      RawUnivTreeDenotes arenas b ub →
      RawUnivTreeDenotes arenas l (.imax ua ub)

/-- Decoding relation from a raw `U32` node handle in `arenas` to `RawExpr`. -/
inductive RawExprTreeDenotes (arenas : CapturedArenas) : U32 → RawExpr → Prop where
  | bound {e i} : arenas.nodes e.val = some (.Bound i) → RawExprTreeDenotes arenas e (.bound i.val)
  | sort {e l u} :
      arenas.nodes e.val = some (.«Sort» l) →
      RawUnivTreeDenotes arenas l u →
      RawExprTreeDenotes arenas e (.sort u)
  | const {e c us nm rawUs} :
      arenas.nodes e.val = some (.Const c us) →
      NameKeyDenotes arenas.keys c nm →
      List.Forall₂ (RawUnivTreeDenotes arenas) (UniverseArgs.toList us) rawUs →
      RawExprTreeDenotes arenas e (.const nm rawUs)
  | app {e f a rf ra} :
      arenas.nodes e.val = some (.App f a) →
      RawExprTreeDenotes arenas f rf →
      RawExprTreeDenotes arenas a ra →
      RawExprTreeDenotes arenas e (.app rf ra)
  | lam {e t b rt rb} :
      arenas.nodes e.val = some (.Lam t b) →
      RawExprTreeDenotes arenas t rt →
      RawExprTreeDenotes arenas b rb →
      RawExprTreeDenotes arenas e (.lam rt rb)
  | pi {e t b rt rb} :
      arenas.nodes e.val = some (.Pi t b) →
      RawExprTreeDenotes arenas t rt →
      RawExprTreeDenotes arenas b rb →
      RawExprTreeDenotes arenas e (.pi rt rb)
  | letE {e t v b rt rv rb} :
      arenas.nodes e.val = some (.Let t v b) →
      RawExprTreeDenotes arenas t rt →
      RawExprTreeDenotes arenas v rv →
      RawExprTreeDenotes arenas b rb →
      RawExprTreeDenotes arenas e (.letE rt rv rb)
  | proj {e o i s nm rs} :
      arenas.nodes e.val = some (.Proj o i s) →
      NameKeyDenotes arenas.keys o nm →
      RawExprTreeDenotes arenas s rs →
      RawExprTreeDenotes arenas e (.proj nm i.val rs)
  | natLit {e k} :
      arenas.nodes e.val = some (.Nat k) →
      RawExprTreeDenotes arenas e (.natLit k.val)
  | strLit {e s} :
      arenas.nodes e.val = some (.Str s) →
      RawExprTreeDenotes arenas e (.strLit s)


/-- A name key denotes at most one structural name. -/
theorem nameKeyDenotes_functional {keys : Nat → Option Kernel.env.NameKey}
    {n : U32} {m₁ m₂ : Lean.Name}
    (h₁ : NameKeyDenotes keys n m₁) (h₂ : NameKeyDenotes keys n m₂) : m₁ = m₂ := by
  induction h₁ generalizing m₂ with
  | root hk =>
    cases h₂ with
    | root _ => rfl
    | str hk' _ _ | num hk' _ => rw [hk] at hk'; cases hk'
  | str hk hs _ ih =>
    cases h₂ with
    | str hk' hs' hp' =>
      rw [hk] at hk'; cases hk'
      rw [hs] at hs'; cases hs'
      rw [ih hp']
    | root hk' | num hk' _ => rw [hk] at hk'; cases hk'
  | num hk _ ih =>
    cases h₂ with
    | num hk' hp' =>
      rw [hk] at hk'; cases hk'
      rw [ih hp']
    | root hk' | str hk' _ _ => rw [hk] at hk'; cases hk'

/-- A level handle decodes to at most one raw universe tree. -/
theorem RawUnivTreeDenotes.functional {arenas : CapturedArenas} {l : U32} {u₁ u₂ : RawUniv}
    (h₁ : RawUnivTreeDenotes arenas l u₁) (h₂ : RawUnivTreeDenotes arenas l u₂) : u₁ = u₂ := by
  induction h₁ generalizing u₂ with
  | zero hl =>
    cases h₂ with
    | zero _ => rfl
    | param hl' _ | succ hl' _ | max hl' _ _ | imax hl' _ _ => rw [hl] at hl'; cases hl'
  | param hl hn =>
    cases h₂ with
    | param hl' hn' => rw [hl] at hl'; cases hl'; rw [nameKeyDenotes_functional hn hn']
    | zero hl' | succ hl' _ | max hl' _ _ | imax hl' _ _ => rw [hl] at hl'; cases hl'
  | succ hl _ ih =>
    cases h₂ with
    | succ hl' ha' => rw [hl] at hl'; cases hl'; rw [ih ha']
    | zero hl' | param hl' _ | max hl' _ _ | imax hl' _ _ => rw [hl] at hl'; cases hl'
  | max hl _ _ iha ihb =>
    cases h₂ with
    | max hl' ha' hb' => rw [hl] at hl'; cases hl'; rw [iha ha', ihb hb']
    | zero hl' | param hl' _ | succ hl' _ | imax hl' _ _ => rw [hl] at hl'; cases hl'
  | imax hl _ _ iha ihb =>
    cases h₂ with
    | imax hl' ha' hb' => rw [hl] at hl'; cases hl'; rw [iha ha', ihb hb']
    | zero hl' | param hl' _ | succ hl' _ | max hl' _ _ => rw [hl] at hl'; cases hl'

theorem RawUnivTreeDenotes.functional_list {arenas : CapturedArenas} :
    ∀ {ls : List U32} {us₁ us₂ : List RawUniv}, List.Forall₂ (RawUnivTreeDenotes arenas) ls us₁ →
      List.Forall₂ (RawUnivTreeDenotes arenas) ls us₂ → us₁ = us₂
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => by rw [h₁.functional h₂, functional_list t₁ t₂]

/-- A node handle decodes to at most one raw tree, so the decoding of a list of handles is determined
by the handles. -/
theorem RawExprTreeDenotes.functional {arenas : CapturedArenas} {e : U32} {r₁ r₂ : RawExpr}
    (h₁ : RawExprTreeDenotes arenas e r₁) (h₂ : RawExprTreeDenotes arenas e r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | bound hn => cases h₂ <;> simp_all
  | sort hn hu =>
    cases h₂ with
    | sort hn' hu' => rw [hn] at hn'; cases hn'; rw [hu.functional hu']
    | _ => simp_all
  | const hn hc hus =>
    cases h₂ with
    | const hn' hc' hus' =>
      rw [hn] at hn'; cases hn'; rw [nameKeyDenotes_functional hc hc', RawUnivTreeDenotes.functional_list hus hus']
    | _ => simp_all
  | app hn _ _ ih1 ih2 =>
    cases h₂ with
    | app hn' hf' ha' => rw [hn] at hn'; cases hn'; rw [ih1 hf', ih2 ha']
    | _ => simp_all
  | lam hn _ _ ih1 ih2 =>
    cases h₂ with
    | lam hn' ht' hb' => rw [hn] at hn'; cases hn'; rw [ih1 ht', ih2 hb']
    | _ => simp_all
  | pi hn _ _ ih1 ih2 =>
    cases h₂ with
    | pi hn' ht' hb' => rw [hn] at hn'; cases hn'; rw [ih1 ht', ih2 hb']
    | _ => simp_all
  | letE hn _ _ _ ih1 ih2 ih3 =>
    cases h₂ with
    | letE hn' ht' hv' hb' => rw [hn] at hn'; cases hn'; rw [ih1 ht', ih2 hv', ih3 hb']
    | _ => simp_all
  | proj hn ho _ ih =>
    cases h₂ with
    | proj hn' ho' hs' => rw [hn] at hn'; cases hn'; rw [nameKeyDenotes_functional ho ho', ih hs']
    | _ => simp_all
  | natLit hn => cases h₂ <;> simp_all
  | strLit hn => cases h₂ <;> simp_all

/-- A structural raw tree as a tree with the session's heads. -/
def sessionTree : RawExpr → SessionTheory.DExpr SessionTheory.SessionHead
  | .bound i => .bound i
  | .sort u => .sort u
  | .const n us => .const (.name n) us
  | .app f a => .app (sessionTree f) (sessionTree a)
  | .lam t b => .lam (sessionTree t) (sessionTree b)
  | .pi t b => .pi (sessionTree t) (sessionTree b)
  | .letE t v b => .letE (sessionTree t) (sessionTree v) (sessionTree b)
  | .proj o i x => .proj (.name o) i (sessionTree x)
  | .natLit n => .natLit n
  | .strLit t => .strLit t

/-- The cell tree at `e` decodes to `d` at the session's heads. -/
def SessionTreeAt (arenas : CapturedArenas) (e : U32) (d : SessionTheory.DExpr SessionTheory.SessionHead) : Prop :=
  ∃ r, RawExprTreeDenotes arenas e r ∧ d = sessionTree r

/-- The decoded trees of a list of handles at the session's heads, when every handle decodes. The decoding
is the unique one, by `RawExprTreeDenotes.functional`. -/
noncomputable def decodeSession (arenas : CapturedArenas) (hs : List U32) :
    Option (List (SessionTheory.DExpr SessionTheory.SessionHead)) :=
  open Classical in
  if h : ∃ rs, List.Forall₂ (RawExprTreeDenotes arenas) hs rs then some (h.choose.map sessionTree) else none

/-- An installed row of the cut whose key names `nm` structurally. On a well-formed cut the names and the
placements of its rows are distinct (`SessionTheory.CutWF.names`, `SessionTheory.CutWF.occs`), so at most
one row has a given name, the row the session's `find?`-based lookups return. -/
def NamedRowAt (h : HistoryCut) (nm : Lean.Name) (occ : Occurrence) (d : Kernel.env.Decl)
    (arenas : CapturedArenas) : Prop :=
  ∃ key, (key, occ, d, arenas) ∈ cutNamedRows h ∧ NameKeyDenotes arenas.keys key nm

/-- The resolution of a head in nested discovery: a structural name to the installed row of that name, as
the kernel looks containers up in the environment's declarations directly (`inductive.rs:2670-2672` at
`cec28afd62`) rather than through a binding table; a private family to no placement. -/
def sessionHdAtCut (h : HistoryCut) : SessionTheory.SessionHead → Occurrence → Prop
  | .name nm, occ => ∃ d arenas, NamedRowAt h nm occ d arenas
  | .priv _, _ => False

/-- Reading of a tree with session heads abstracted over the block parameters, each head resolved to a
placement by `HdAt`. -/
inductive SessionReadsIn {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ)
    {pre : punitEnv.as ⟶ E.as} (B : BindingTable E pre)
    (HdAt : SessionTheory.SessionHead → Occurrence → Prop) (psNames : List Lean.Name) :
    {n m : Nat} → LocalContext ζ psNames.length n m → SessionTheory.DExpr SessionTheory.SessionHead → Expr ζ psNames.length n →
      Prop where
  | bound {n m} {Ξ : LocalContext ζ psNames.length n m} {idx : Nat} (h : idx < n) :
      SessionReadsIn E K B HdAt psNames Ξ (.bound idx) (.var ⟨n - 1 - idx, by omega⟩)
  | sort {n m} {Ξ : LocalContext ζ psNames.length n m} {ru l} :
      rawUnivToLevel psNames ru = some l →
      SessionReadsIn E K B HdAt psNames Ξ (.sort ru) (.sort l)
  | const {n m} {Ξ : LocalContext ζ psNames.length n m} {hd rus occ rc ls e} :
      HdAt hd occ → B.coord occ = some rc →
      rus.mapM (rawUnivToLevel psNames) = some ls →
      denoteCoord E B rc ls = some e →
      SessionReadsIn E K B HdAt psNames Ξ (.const hd rus) e.wkClosed
  | app {n m} {Ξ : LocalContext ζ psNames.length n m} {rf ra ef ea} :
      SessionReadsIn E K B HdAt psNames Ξ rf ef → SessionReadsIn E K B HdAt psNames Ξ ra ea →
      SessionReadsIn E K B HdAt psNames Ξ (.app rf ra) (.app ef ea)
  | lam {n m} {Ξ : LocalContext ζ psNames.length n m} {rt rb et eb} :
      SessionReadsIn E K B HdAt psNames Ξ rt et →
      SessionReadsIn E K B HdAt psNames (Ξ.snocVar et) rb eb →
      SessionReadsIn E K B HdAt psNames Ξ (.lam rt rb) (.lam et eb)
  | pi {n m} {Ξ : LocalContext ζ psNames.length n m} {rt rb et eb} :
      SessionReadsIn E K B HdAt psNames Ξ rt et →
      SessionReadsIn E K B HdAt psNames (Ξ.snocVar et) rb eb →
      SessionReadsIn E K B HdAt psNames Ξ (.pi rt rb) (.forallE et eb)
  | letE {n m} {Ξ : LocalContext ζ psNames.length n m} {rt rv rb et ev eb} :
      SessionReadsIn E K B HdAt psNames Ξ rt et → SessionReadsIn E K B HdAt psNames Ξ rv ev →
      SessionReadsIn E K B HdAt psNames (Ξ.snocLet et ev) rb eb →
      SessionReadsIn E K B HdAt psNames Ξ (.letE rt rv rb) (.letE et ev eb)
  | natLit {n m} {Ξ : LocalContext ζ psNames.length n m} {k t} :
      litN E B k = some t → SessionReadsIn E K B HdAt psNames Ξ (.natLit k) t.wkClosed
  | strLit {n m} {Ξ : LocalContext ζ psNames.length n m} {s t} :
      litS E B s = some t → SessionReadsIn E K B HdAt psNames Ξ (.strLit s) t.wkClosed
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {n m}
      {Ξ : LocalContext ζ psNames.length n m}
      {o idx rs occ sSort c hi ls v ps_raw fieldIdx d es} :
      HdAt o occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) →
      SessionReadsIn E K B HdAt psNames Ξ rs es →
      E[Ξ.toCtx] ⊢[K] es.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK K η →
      TelescopeProjOK E η (Head.here.map pre.sigs) sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx, hlt⟩ →
      SessionReadsIn E K B HdAt psNames Ξ (.proj o idx rs)
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx es)

/-- The predecessor container catalogue at the session's heads: a head is a container when its row
is a former in `B₀`, whose sibling formers are rows of the cut; each sibling's constructors are matched
in order, the `k`-th constructor key of the former row naming the row of the `k`-th constructor, whose
type decodes at its own arenas to the catalogue's `k`-th constructor tree. -/
def PriorContainerCatalogue {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (h : HistoryCut) (B₀ : BindingTable E₀ pre₀)
    (containers : SessionTheory.SessionHead → Option (SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence)) :
    Prop :=
  ∀ hd,
    match containers hd with
    | some ci =>
      ∃ (ι_c : IndSig) (η_c : Head ζ₀ (.«inductive» ι_c)) (s_c : Fin ι_c.nsorts)
        (hso : ci.siblingOccs.length = ι_c.nsorts) (hsc : ci.siblingCtors.length = ι_c.nsorts),
        sessionHdAtCut h hd ci.occ ∧ B₀.coord ci.occ = some (.ind η_c s_c) ∧
        ci.sortIdx = s_c.val ∧ ci.nsorts = ι_c.nsorts ∧ ci.nlevels = ι_c.nlevels ∧ ci.nparams = ι_c.nparams ∧
        ci.levelParams.length = ι_c.nlevels ∧
        ∀ j : Fin ι_c.nsorts,
          let sibOcc := ci.siblingOccs[j.val]'(by omega)
          let ctorTrees := ci.siblingCtors[j.val]'(by omega)
          B₀.coord sibOcc = some (.ind η_c j) ∧
          ∃ sibKey sibDecl sibArenas pSz iSz ctorsV recF reflF nSz allV resL idxL,
            (sibKey, sibOcc, sibDecl, sibArenas) ∈ cutNamedRows h ∧
            sibDecl.kind = .Inductive pSz iSz ctorsV recF reflF nSz allV resL idxL ∧
            pSz.val = ι_c.nparams ∧
            List.Forall₂ (NameKeyDenotes sibArenas.keys) sibDecl.params.val ci.levelParams ∧
            ∃ (hcn : ctorsV.val.length = ι_c.nctors j) (hct : ctorTrees.length = ctorsV.val.length),
            ∀ (k : Nat) (hk : k < ctorsV.val.length),
              ∃ (ctorKey : U32) (ctorOcc : Occurrence) (ctorDecl : Kernel.env.Decl) (ctorArenas : CapturedArenas),
                (ctorKey, ctorOcc, ctorDecl, ctorArenas) ∈ cutNamedRows h ∧
                NameHandleEq sibArenas.keys ctorArenas.keys (ctorsV.val[k]'hk) ctorKey ∧
                B₀.coord ctorOcc = some (.ctor η_c j ⟨k, by omega⟩) ∧
                SessionTreeAt ctorArenas ctorDecl.ty (ctorTrees[k]'(by omega))
    | none =>
      ∀ occ (ι_c : IndSig) (η_c : Head ζ₀ (.«inductive» ι_c)) (s_c : Fin ι_c.nsorts),
        sessionHdAtCut h hd occ → B₀.coord occ ≠ some (.ind η_c s_c)

/-- Nested discovery of a submitted block on the run `w` at the session's heads: the decoded universe
names; the primary family heads; the container catalogue; each submitted constructor body below the
parameters; the run of replacement from those seeds to the final registry and expanded bodies, with
private families by allocation ordinal and the guard's literal observation by supporting names; and
per auxiliary sort its container coordinate, sort, levels and parameter trees, read at the stage table
`B_F` with a primary family head at its role placement. -/
def AuxDiscoverySpec {ζ₀ : Sigs} (h : HistoryCut) (E₀ : Env ζ₀) {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (B_F : BindingTable (E₀.snoc (.«inductive» I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
    (epoch eventIdx : Nat) (block : Kernel.declaration.InductiveBlock) (preArenas : CapturedArenas)
    (ps : List U32) (hnl : ι.nlevels = ps.length)
    (w : SessionTheory.DiscoveryAt SessionTheory.SessionHead Occurrence) : Prop :=
  let occ (i : Nat) : Occurrence := { epoch, eventIdx, rowInBlock := i }
  ∃ (psNames : List Lean.Name) (hpsNames : List.Forall₂ (NameKeyDenotes preArenas.keys) ps psNames)
    (hlen : w.registry.length = ι.nnested),
    List.Forall₂ (fun n hd => ∃ nm, NameKeyDenotes preArenas.keys n nm ∧ hd = .name nm)
      (block.types.val.map fun ty => ty.signature.«name») w.primary ∧
    PriorContainerCatalogue h B₀ w.containers ∧
    List.Forall₂ (fun ty item =>
      List.Forall₂ (fun ct body => ∃ d, SessionTreeAt preArenas ct.signature.ty d ∧
          d.peelPis block.params.val = some body)
        ty.constructors.val item)
      block.types.val w.seeds ∧
    SessionTheory.ReplaceQueueAt w.containers w.primary SessionTheory.SessionHead.priv
      SessionTheory.sessionLitSupport block.params.val (psNames.map .param) List.nil w.seeds w.outss w.registry ∧
    ∀ (a : Fin ι.nnested),
      let k := (w.registry[a.val]'(by omega)).key
      let aux := I.auxSorts a
      let hpsEq : ι.nlevels = psNames.length := by
        have := List.Forall₂.length_eq hpsNames; omega
      B₀.coord k.containerOcc = some (.ind aux.head aux.sort) ∧
      k.containerSort = aux.sort.val ∧
      (∃ (hrl : k.rawLevels.length = aux.containerSig.nlevels),
        ∀ (j : Fin aux.containerSig.nlevels),
          rawUnivToLevel psNames (k.rawLevels[j.val]'(by omega)) =
            some (hpsEq ▸ aux.levels j)) ∧
      (∃ (hap : k.abstractedParams.length = aux.containerSig.nparams),
        ∀ (q : Fin aux.containerSig.nparams),
          ∃ eParam,
            SessionReadsIn (E₀.snoc (.«inductive» I)) stageFRules B_F
              (fun hd o => (∃ s : Nat, w.primary[s]? = some hd ∧ o = occ s) ∨
                ((∀ s : Nat, w.primary[s]? ≠ some hd) ∧ sessionHdAtCut h hd o)) psNames
              (LocalContext.ofCtx (hpsEq ▸ (I.params.map (.step .refl))))
              (k.abstractedParams[q.val]'(by omega)) eParam ∧
            HEq eParam (aux.params q))

/-- The session's head tests on the run `w`: a primary family head is its member, a private family of
an allocated ordinal the member after the primaries; δ at the safe definitions of the cut's rows, named
by the head, with their decoded parameter names and values; the canonical gadgets; and literal support
by the supporting names. -/
def EndHeadTests (h : HistoryCut) (w : SessionTheory.DiscoveryAt SessionTheory.SessionHead Occurrence)
    (T : SessionTheory.HeadTests SessionTheory.SessionHead) : Prop :=
  let gadget (nm : Lean.Name) (v : Lean.Name → RawExpr) : Prop :=
    ∃ occ d arenas val hints p pn, NamedRowAt h nm occ d arenas ∧ SafeDecl d ∧ d.params.val = [p] ∧
      d.kind = .Definition val hints ∧ NameKeyDenotes arenas.keys p pn ∧ RawExprTreeDenotes arenas val (v pn)
  (∀ n, T.memberOf (.name n) = w.primary.idxOf? (.name n)) ∧
  (∀ a, T.memberOf (.priv a) = if a < w.registry.length then some (w.primary.length + a) else none) ∧
  (∀ n ps body, T.defs (.name n) = some (ps, body) ↔
    ∃ occ d arenas val hints, NamedRowAt h n occ d arenas ∧ SafeDecl d ∧ d.kind = .Definition val hints ∧
      List.Forall₂ (NameKeyDenotes arenas.keys) d.params.val ps ∧ SessionTreeAt arenas val body) ∧
  (∀ a, T.defs (.priv a) = none) ∧
  (∀ n, T.unary (.name n) = true ↔ (n = `outParam ∨ n = `semiOutParam) ∧
    gadget n fun pn => .lam (.sort (.param pn)) (.bound 0)) ∧
  (∀ n, T.binary (.name n) = true ↔ (n = `optParam ∨ n = `autoParam) ∧
    ∃ A, gadget n fun pn => .lam (.sort (.param pn)) (.lam A (.bound 1))) ∧
  (∀ a, T.unary (.priv a) = false ∧ T.binary (.priv a) = false) ∧
  T.natSupportActive = SessionTheory.natLiteralNames.any (fun n => decide (SessionTheory.SessionHead.name n ∈ w.primary)) ∧
  T.strSupportActive = SessionTheory.stringLiteralNames.any (fun n => decide (SessionTheory.SessionHead.name n ∈ w.primary))

/-- The source presentation of a submitted block on the run `w`: the decoded universe names, and the
field presentations of every expanded body of `w` at the session's head tests, with index arities
`arity` and field counts `nf`. -/
def EndPresentation (h : HistoryCut) (block : Kernel.declaration.InductiveBlock) (preArenas : CapturedArenas)
    (w : SessionTheory.DiscoveryAt SessionTheory.SessionHead Occurrence) (arity : Nat → Nat) (nf : Nat → Nat → Nat)
    (pres : SessionTheory.SourcePresentation SessionTheory.SessionHead) : Prop :=
  ∃ (universeNames : List Lean.Name) (T : SessionTheory.HeadTests SessionTheory.SessionHead),
    (∀ ty ∈ block.types.val, List.Forall₂ (NameKeyDenotes preArenas.keys) ty.signature.params.val universeNames) ∧
    EndHeadTests h w T ∧
    SessionTheory.SourceFieldPresentations T block.params.val (universeNames.map .param) arity nf w.outss pres

/-- Maximal raw `Node.App` spine `(hd, args)` in `nodes`, bounded by `fuel`. -/
def rawAppSpine (nodes : Nat → Option Kernel.expr_ast.Node) : Nat → U32 → U32 × List U32
  | 0, e => (e, [])
  | fuel + 1, e =>
    match nodes e.val with
    | some (.App f a) =>
      let (hd, args) := rawAppSpine nodes fuel f
      (hd, args ++ [a])
    | _ => (e, [])

/-- Peel exactly `k` consecutive raw `Node.Lam` binders in `nodes`, returning their body. -/
def peelRawLams (nodes : Nat → Option Kernel.expr_ast.Node) : Nat → U32 → Option U32
  | 0, e => some e
  | k + 1, e =>
    match nodes e.val with
    | some (.Lam _ b) => peelRawLams nodes k b
    | _ => none

/-- Peel exactly `k` consecutive raw `Node.Lam` binders in `nodes`, returning `(domains, body)`. -/
def peelRawLamsWithDoms (nodes : Nat → Option Kernel.expr_ast.Node) :
    Nat → U32 → Option (List U32 × U32)
  | 0, e => some ([], e)
  | k + 1, e =>
    match nodes e.val with
    | some (.Lam d b) =>
      (peelRawLamsWithDoms nodes k b).map fun (ds, body) => (d :: ds, body)
    | _ => none

/-- Submitted inductive block correspondence:
uses one pinned family-stage binding table `B_F` (`FamilyStageTable`) shared across all constructors,
`TypedFieldExchange`, and exact FIFO nested specialization closure `AuxDiscoverySpec`. -/
structure SubmittedIndCorresp {ζ₀ : Sigs} (h : HistoryCut) (E₀ : Env ζ₀)
    {pre₀ : punitEnv.as ⟶ E₀.as} (B₀ : BindingTable E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (decor : IndBlockDecor (E₀.snoc (.inductive I)) .here)
    (epoch eventIdx : Nat)
    (block : Kernel.declaration.InductiveBlock) (preArenas : CapturedArenas)
    (w : SessionTheory.DiscoveryAt SessionTheory.SessionHead Occurrence) : Prop where
  nsortsEq : ι.nsorts = block.types.val.length
  nparamsEq : ι.nparams = block.params.val
  levelsExist : ∃ (ps : List U32) (hnodup : ps.Nodup) (hnl : ι.nlevels = ps.length)
      (B_F : BindingTable (E₀.snoc (.«inductive» I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl))),
    FamilyStageTable B₀ I block nsortsEq decor epoch eventIdx preArenas B_F ∧
    AuxDiscoverySpec h E₀ B₀ I B_F epoch eventIdx block preArenas ps hnl w ∧
    ∀ (s : Fin ι.nsorts),
      let ind := block.types.val[s.val]'(by omega)
      ind.signature.params.val = ps ∧
      ι.nindices s = ind.indices.val ∧
      ∃ (hnc : ι.nctors s = ind.constructors.val.length),
        (∃ (A : Expr ζ₀ ps.length 0) (u : Level ps.length),
          TypedRead E₀ .all B₀ preArenas.nodes preArenas.levels ps hnodup .nil (fun _ => none)
            ind.signature.ty A (.sort u) ∧
          E₀[.nil] ⊢ (hnl.symm ▸ A) ≡ (I.argTele s).pi (.sort I.level) typ) ∧
        ∀ (c : Fin (ι.nctors s)),
          let ctor := ind.constructors.val[c.val]'(by omega)
          ctor.signature.params.val = ps ∧
          ι.allCtorArity (.inl s) c = ctor.fields.val ∧
          ∃ (C_ty : Expr (ζ₀.snoc (.«inductive» ι)) ι.nlevels 0) (uC : Level ι.nlevels),
            TypedRead (E₀.snoc (.«inductive» I)) stageFRules B_F preArenas.nodes preArenas.levels
              ps hnodup .nil (fun _ => none) ctor.signature.ty
              (hnl ▸ C_ty) (.sort (hnl ▸ uC)) ∧
            TypeEqR (E₀.snoc (.«inductive» I)) stageFRules .nil C_ty
              (ctorHeadSpec (E₀.snoc (.«inductive» I)) .here s c Level.param
                (decor.ctorPerm (.inl s) c) (decor.srcFields (.inl s) c)).type
  fieldExchanges : ∀ (s : ι.SortIdx) (c : Fin (ι.allNctors s)),
    TypedFieldExchange E₀ I decor s c

/-- Pre-conversion oriented recursor rule RHS syntax check (`inductive-admission.md` §10):
`genRhs[idx, c] := λ P M m f, m_{mi} f (λ x : Δ_1, r_{t_1}.{recLvls} P M m k_1(x) (f_{h_1} x)) ...`
Checked directly on raw post-arena trees BEFORE conversion or use of the new ι rule:
- Peels exact `nBinders = nparams + nMotives + nMinors + arity` `Node.Lam` binders (refutes `Sort 0`).
- Spine head of the body is `Node.Bound minorDeBruijnIdx` targeting THAT constructor's minor `m_{mi}`
  (refutes self-redex `λ P M m => U.rec P M m U.mk`!).
- First `arity` spine arguments are the exact public field variables `Bound (arity - 1) .. Bound 0`.
- Remaining `nIhs` spine arguments are the exact IH terms in `publicIhOrder` order, each peeling
  `ihArity` `Lam`s with binder domains structurally equal (`ExprTreeEq`) to `(ihSpecs q).1`, calling
  target recursor `r_{target}` at `psRec` on `P, M, m`, `allNindices target` index arguments
  structurally equal (`ExprTreeEq`, pre-conversion — refuting let-wrapped index aliases!) to
  `(ihSpecs q).2`, and major `f_{pubFieldIdx} x_0 .. x_{ihArity-1}` (refutes swapped IH slots!). -/
def OrientedRuleRhs {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (arenas : CapturedArenas)
    (recNameFor : ι.SortIdx → U32)
    (psRec : List U32)
    (idx : ι.SortIdx) (c : Fin (ι.allNctors idx))
    (ihSpecs : Fin (ι.allCtorNIhs idx c) → List U32 × List U32)
    (rhs : U32) : Prop :=
  let nMotives := ι.nsorts + ι.nnested
  let nMinors := Fin.sum ι.nctors + Fin.sum ι.auxNctors
  let arity := ι.allCtorArity idx c
  let nIhs := ι.allCtorNIhs idx c
  let nBinders := ι.nparams + nMotives + nMinors + arity
  let mi := globalMinorIdx idx c
  let minorDeBruijn := arity + (nMinors - 1 - mi)
  ∃ outerDoms body,
    peelRawLamsWithDoms arenas.nodes nBinders rhs = some (outerDoms, body) ∧
    let (hd, args) := rawAppSpine arenas.nodes arenas.nodeCount body
    -- Head must be THAT constructor's bound minor `m_{mi}` (refutes self-redex & `Sort 0`):
    (∃ idxVal, arenas.nodes hd.val = some (.Bound idxVal) ∧ idxVal.val = minorDeBruijn) ∧
    args.length = arity + nIhs ∧
    -- First `arity` arguments are the exact public field variables `f_0 .. f_{arity-1}` in order:
    (∀ k : Fin arity,
      ∃ aVal idxVal,
        args[k.val]? = some aVal ∧
        arenas.nodes aVal.val = some (.Bound idxVal) ∧
        idxVal.val = arity - 1 - k.val) ∧
    -- Next `nIhs` arguments are the exact IH terms in `publicIhOrder` order:
    (∀ q : Fin nIhs,
      let coreIdx := publicIhCoreIdx decor idx c q
      let ihArity := ι.allCtorIhArity idx c coreIdx
      let target := ι.allCtorIhTarget idx c coreIdx
      let pubFieldIdx := ((decor.ctorPerm idx c).toLean (ι.allCtorIhFieldPos idx c coreIdx)).val
      ∃ ihNode ihDoms ihBody,
        args[arity + q.val]? = some ihNode ∧
        peelRawLamsWithDoms arenas.nodes ihArity ihNode = some (ihDoms, ihBody) ∧
        -- Pre-conversion structural equality of IH binder domains `Δ_q`:
        List.Forall₂ (ExprTreeEq arenas arenas) ihDoms (ihSpecs q).1 ∧
        let (rHd, rArgs) := rawAppSpine arenas.nodes arenas.nodeCount ihBody
        (∃ rName us,
          arenas.nodes rHd.val = some (.Const rName us) ∧
          NameHandleEq arenas.keys arenas.keys rName (recNameFor target) ∧
          (UniverseArgs.toList us).length = psRec.length ∧
          (∀ j : Fin psRec.length,
            ∃ lHandle pName,
              (UniverseArgs.toList us)[j.val]? = some lHandle ∧
              arenas.levels lHandle.val = some (.Param pName) ∧
              NameHandleEq arenas.keys arenas.keys pName psRec[j])) ∧
        rArgs.length = ι.nparams + nMotives + nMinors + ι.allNindices target + 1 ∧
        -- Parameters, motives, minors forwarded in exact order under `ihArity` extra binders:
        (∀ b : Fin (ι.nparams + nMotives + nMinors),
          ∃ argNode idxVal,
            rArgs[b.val]? = some argNode ∧
            arenas.nodes argNode.val = some (.Bound idxVal) ∧
            idxVal.val = ihArity + arity + (ι.nparams + nMotives + nMinors - 1 - b.val)) ∧
        -- Middle index arguments `k_q(x)` match `(ihSpecs q).2` structurally (pre-conversion):
        List.Forall₂ (ExprTreeEq arenas arenas)
          ((rArgs.drop (ι.nparams + nMotives + nMinors)).take (ι.allNindices target))
          (ihSpecs q).2 ∧
        -- Final major argument is `f_{pubFieldIdx} x_0 .. x_{ihArity-1}`:
        (∃ majNode,
          rArgs[ι.nparams + nMotives + nMinors + ι.allNindices target]? = some majNode ∧
          let (mHd, mArgs) := rawAppSpine arenas.nodes arenas.nodeCount majNode
          (∃ idxVal, arenas.nodes mHd.val = some (.Bound idxVal) ∧
            idxVal.val = ihArity + (arity - 1 - pubFieldIdx)) ∧
          mArgs.length = ihArity ∧
          ∀ x : Fin ihArity,
            ∃ xNode idxVal,
              mArgs[x.val]? = some xNode ∧
              arenas.nodes xNode.val = some (.Bound idxVal) ∧
              idxVal.val = ihArity - 1 - x.val))

/-- Generated package correspondence:
- Exact public role ordinals `[T_0..T_{m-1}, ctors..., T_0.rec..T_{m-1}.rec, T_0.rec_1..T_0.rec_N]`
  matching decoded names (`NameKeyDenotes`), kinds, arities, owner (both primary and auxiliary
  containers), `kFlag`, metadata, and `SafeDecl`.
- Recursor signature checked in `stageCRules` and `.all`, matching `recrHeadSpecWithPerm`.
- Positionwise rule vector over `Fin (ι.allNctors idx)` matching constructor label (`rule.ctor` for
  both primary and auxiliary container constructors), `rule.nfields`, pre-conversion `OrientedRuleRhs`
  (including IH domains & index arguments), `stageR0Rules` typing at `publicRuleRedexPiType`, and
  completed `.all` equality with `publicRuleSaturatedRedex`. -/
structure GeneratedRecCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.«inductive» I)).as}
    (B₁ : BindingTable (E₀.snoc (.«inductive» I)) pre₁)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (block : Kernel.declaration.InductiveBlock) (preArenas : CapturedArenas)
    (installed : RowDelta) (pres : SessionTheory.SourcePresentation SessionTheory.SessionHead) : Prop where
  exactRoles : ExactFreshRows preArenas (fun _ _ => True) (.Inductive block) installed
  roleCountEq :
    installed.rows.length = ι.nsorts + indTotalCtors block + ι.nsorts + ι.nnested
  nsortsEq : ι.nsorts = block.types.val.length
  recursorsMatch :
    ∃ (recNameFor : ι.SortIdx → U32),
      (∀ (s : Fin ι.nsorts),
        ∃ recDecl, installed.rows[indRecrOrd block s.val]? = some (recNameFor (.inl s), recDecl)) ∧
      (∀ (a : Fin ι.nnested),
        ∃ recDecl, installed.rows[indAuxRecrOrd block a.val]? = some (recNameFor (.inr a), recDecl)) ∧
      ∀ (idx : ι.SortIdx),
        let rowPos := match idx with
          | .inl s => indRecrOrd block s.val
          | .inr a => indAuxRecrOrd block a.val
        ∃ (recDecl : Kernel.env.Decl)
          (nParams nIndices nMotives nMinors : Usize) (rules : alloc.vec.Vec Kernel.env.Rule)
          (kFlag : Bool) (indName : U32)
          (psRec : List U32) (hnodup : psRec.Nodup) (psNames : List Lean.Name)
          (hpsLen : psRec.length = (if decor.onlyProp then ι.nlevels else ι.nlevels + 1))
          (hrulesLen : rules.val.length = ι.allNctors idx),
          installed.rows[rowPos]? = some (recNameFor idx, recDecl) ∧
          SafeDecl recDecl ∧
          recDecl.params.val = psRec ∧ List.Forall₂ (NameKeyDenotes installed.postArenas.keys) psRec psNames ∧
          recDecl.kind = .Recursor nParams nIndices nMotives nMinors rules kFlag indName ∧
          nParams.val = ι.nparams ∧
          nIndices.val = ι.allNindices idx ∧
          nMotives.val = ι.nsorts + ι.nnested ∧
          nMinors.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
          (kFlag = true ↔
            ι.nsorts = 1 ∧ ι.nnested = 0 ∧ (∀ ν, I.level.eval ν = 0) ∧
            ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
              ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0) ∧
          -- Owner family name matches submitted primary former OR restored container former:
          (match idx with
           | .inl s =>
             let ind := block.types.val[s.val]'(by omega)
             NameHandleEq preArenas.keys installed.postArenas.keys ind.signature.«name» indName
           | .inr a =>
             ∃ auxOcc,
               B₁.resolve indName = some auxOcc ∧
               B₁.coord auxOcc = some (.ind (I.auxSorts a).head.there (I.auxSorts a).sort)) ∧
          let ls : Fin ι.nlevels → Level psRec.length := fun j =>
            if hop : decor.onlyProp then
              .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
            else
              .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          let l : Level psRec.length :=
            if hop : decor.onlyProp then .zero
            else .param ⟨0, by simp [hop] at hpsLen; omega⟩
          (∃ (R_ty : Expr (ζ₀.snoc (.«inductive» ι)) psRec.length 0) (uR : Level psRec.length),
            TypedRead (E₀.snoc (.«inductive» I)) stageCRules B₁ installed.postArenas.nodes
              installed.postArenas.levels psRec hnodup .nil (fun _ => none)
              recDecl.ty R_ty (.sort uR) ∧
            TypeEqR (E₀.snoc (.«inductive» I)) stageCRules .nil R_ty
              (recrHeadSpecWithPerm (E₀.snoc (.«inductive» I)) .here idx ls l decor).type ∧
            (E₀.snoc (.«inductive» I))[.nil] ⊢ R_ty ≡
              (recrHeadSpecWithPerm (E₀.snoc (.«inductive» I)) .here idx ls l decor).type typ) ∧
          ∀ (c : Fin (ι.allNctors idx)),
            let rule := rules.val[c.val]'(by omega)
            rule.nfields.val = ι.allCtorArity idx c ∧
            pres.nIhs (SessionTheory.sortMember ι idx) c.val = ι.allCtorNIhs idx c ∧
            (∀ q : Fin (ι.allCtorNIhs idx c), pres.targets (SessionTheory.sortMember ι idx) c.val q.val =
              SessionTheory.sortMember ι (ι.allCtorIhTarget idx c (publicIhCoreIdx decor idx c q))) ∧
            -- Positionwise constructor label match (primary ctor OR restored container ctor):
            (match idx, c with
             | .inl s, c =>
               let ind := block.types.val[s.val]'(by omega)
               ∃ hc : c.val < ind.constructors.val.length,
                 NameHandleEq preArenas.keys installed.postArenas.keys
                   (ind.constructors.val[c.val]'hc).signature.«name» rule.ctor
             | .inr a, c =>
               ∃ ctorOcc,
                 B₁.resolve rule.ctor = some ctorOcc ∧
                 B₁.coord ctorOcc =
                   some (.ctor (I.auxSorts a).head.there (I.auxSorts a).sort
                     (c.cast (I.auxSorts a).nctors_eq.symm))) ∧
            -- Pre-conversion oriented RHS syntax (refutes `Sort 0`, self-redex, swapped IHs,
            -- and non-structural index/domain aliases):
            (∃ ihSpecs,
              (∀ q : Fin (ι.allCtorNIhs idx c),
                let coreIdx := publicIhCoreIdx decor idx c q
                (ihSpecs q).1.length = ι.allCtorIhArity idx c coreIdx ∧
                (ihSpecs q).2.length = ι.allNindices (ι.allCtorIhTarget idx c coreIdx) ∧
                SessionTheory.TreesAtLevelsEq psNames (decodeSession installed.postArenas (ihSpecs q).1)
                  (pres.domains (SessionTheory.sortMember ι idx) c.val q.val) ∧
                SessionTheory.TreesAtLevelsEq psNames (decodeSession installed.postArenas (ihSpecs q).2)
                  (pres.indices (SessionTheory.sortMember ι idx) c.val q.val)) ∧
              OrientedRuleRhs decor installed.postArenas recNameFor psRec idx c ihSpecs rule.rhs) ∧
            -- Symbolic redex typing in `stageR0Rules` at `publicRuleRedexPiType` AND completed
            -- equality with `publicRuleSaturatedRedex`:
            let redexPi := publicRuleRedexPiType (E₀.snoc (.«inductive» I)) .here ls l decor idx c
            let redexCtx := publicRuleRedexCtx (E₀.snoc (.«inductive» I)) .here ls l decor idx c
            let redexRet := publicRuleRedexRet (E₀.snoc (.«inductive» I)) .here ls decor idx c
            let satRedex := publicRuleSaturatedRedex (E₀.snoc (.«inductive» I)) .here ls l decor idx c
            ∃ (rhsExpr : Expr (ζ₀.snoc (.«inductive» ι)) psRec.length 0),
              TypedRead (E₀.snoc (.«inductive» I)) stageR0Rules B₁ installed.postArenas.nodes
                installed.postArenas.levels psRec hnodup .nil (fun _ => none)
                rule.rhs rhsExpr redexPi ∧
              TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
                installed.postArenas.levels psRec hnodup .nil (fun _ => none)
                rule.rhs rhsExpr redexPi ∧
              let allVars : Fin (ι.casesEnd + ι.allCtorArity idx c) →
                  Expr (ζ₀.snoc (.«inductive» ι)) psRec.length (ι.casesEnd + ι.allCtorArity idx c) :=
                fun v => .var v
              (E₀.snoc (.«inductive» I))[redexCtx] ⊢
                (rhsExpr.wkClosed.apps allVars) ≡ satRedex : redexRet

/-- Named weaker positional inductive clause (`PositionalInductiveOnlySound`):
ties `kI : KInductive` to the installed package's arities/counts, binds each recursor at its
exact ordinal row (preventing row reuse across families), checks recursor signature formation,
and types every actual rule RHS at the public redex Π-type `publicRuleRedexPiType` of the installed
decoration. -/
structure PositionalIndCorresp {ζ₀ : Sigs} (E₀ : Env ζ₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.«inductive» I)).as}
    (B₁ : BindingTable (E₀.snoc (.«inductive» I)) pre₁)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (block : Kernel.declaration.InductiveBlock) (preArenas : CapturedArenas)
    (installed : RowDelta) : Prop where
  wf : InductiveBlockWF E₀ I
  exactRoles : ExactFreshRows preArenas (fun _ _ => True) (.Inductive block) installed
  nsortsEq : ι.nsorts = block.types.val.length
  nparamsEq : ι.nparams = block.params.val
  roleCountEq :
    installed.rows.length = ι.nsorts + indTotalCtors block + ι.nsorts + ι.nnested
  kIndDenotes :
    ∃ (kI : KInductive)
      (hctSz : kI.ctors.size = block.types.val.length)
      (hidxSz : kI.indices.size = block.types.val.length),
      KInductive.Denotes (E₀.snoc (.«inductive» I)) .here kI
        ((E₀.snoc (.«inductive» I)).get .here).block ∧
      kI.nlevels = ι.nlevels ∧
      kI.params.size = block.params.val ∧
      kI.auxSorts.size = ι.nnested ∧
      (∀ (s : Fin ι.nsorts),
        let ind := block.types.val[s.val]'(by omega)
        (kI.indices[s.val]'(by omega)).size = ind.indices.val ∧
        (kI.ctors[s.val]'(by omega)).size = ind.constructors.val.length)
  recursorRulesTyped :
    ∀ (idx : ι.SortIdx),
      let rowPos := match idx with
        | .inl s => indRecrOrd block s.val
        | .inr a => indAuxRecrOrd block a.val
      ∃ (recName : U32) (recDecl : Kernel.env.Decl)
        (nParams nIndices nMotives nMinors : Usize) (rules : alloc.vec.Vec Kernel.env.Rule)
        (kFlag : Bool) (indName : U32) (psRec : List U32) (hnodup : psRec.Nodup)
        (onlyProp : Bool)
        (hpsLen : psRec.length = (if onlyProp then ι.nlevels else ι.nlevels + 1))
        (hrulesLen : rules.val.length = ι.allNctors idx),
        installed.rows[rowPos]? = some (recName, recDecl) ∧
        SafeDecl recDecl ∧
        recDecl.params.val = psRec ∧
        recDecl.kind = .Recursor nParams nIndices nMotives nMinors rules kFlag indName ∧
        nParams.val = ι.nparams ∧
        nIndices.val = ι.allNindices idx ∧
        nMotives.val = ι.nsorts + ι.nnested ∧
        nMinors.val = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
        (∃ R_ty uR,
          TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
            installed.postArenas.levels psRec hnodup .nil (fun _ => none)
            recDecl.ty R_ty (.sort uR)) ∧
        let ls : Fin ι.nlevels → Level psRec.length := fun j =>
          if hop : onlyProp then
            .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          else
            .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        let l : Level psRec.length :=
          if hop : onlyProp then .zero
          else .param ⟨0, by simp [hop] at hpsLen; omega⟩
        ∀ (c : Fin (ι.allNctors idx)),
          let rule := rules.val[c.val]'(by omega)
          let redexPi := publicRuleRedexPiType (E₀.snoc (.«inductive» I)) .here ls l decor idx c
          rule.nfields.val = ι.allCtorArity idx c ∧
          ∃ rhsExpr,
            TypedRead (E₀.snoc (.«inductive» I)) .all B₁ installed.postArenas.nodes
              installed.postArenas.levels psRec hnodup .nil (fun _ => none)
              rule.rhs rhsExpr redexPi

/-! ### `StepDecl` (full vs positional-only inductive clause) -/

/-- Single-submission logical transition `StepDeclCore fullInd h ev W₀ W₁`:
- Ties both `W₀` and `W₁` to their exact physical resolution/support tables via `ScopeResolveEq`.
- Refuses fresh `MutualDefinitions _ .Safe` (`False`).
- Flagged branch preserves `W₁.E = W₀.E` AND `BindingsExtend W₀ W₁ ext []` (preventing seed reset
  or rebinding), structurally matches flagged installed rows, and allows generated recursors on
  `unsafe inductive` (`inductive.rs:573-589`).
- Safe ordinary branches enforce `InstalledSigMatches`, `TypedRead`, and `BindingsExtend`. -/
def StepDeclCore (fullInd : Bool) (h : HistoryCut) (ev : SubmittedRecord) (W₀ W₁ : World) : Prop :=
  let epoch := ev.epoch
  let captured := ev.captured
  let rows := ev.rows
  let scope₀ : ReadScope := {
    epoch := epoch, eventIdx := captured.eventIdx,
    arenas := captured.preArenas, stage := .completed
  }
  let scope₁ : ReadScope := {
    epoch := epoch, eventIdx := captured.eventIdx,
    arenas := rows.postArenas, stage := .completed
  }
  let B₀ := W₀.atScope scope₀
  let B₁ := W₁.atScope scope₁
  rows.removed = [] ∧
  ScopeResolveEq h W₀ ∧
  ScopeResolveEq (.snoc h ev) W₁ ∧
  if isRefusedSafeMutual captured.decl then
    False
  else if !captured.submittedSafe then
    -- Flagged rows: zero logical entries, preserve seed/aboveSeed/bindings/decorations,
    -- structurally match installed flagged rows (unsafe inductives also install generated recursors).
    ∃ (hζ : W₁.ζ = W₀.ζ) (hE : HEq W₁.E W₀.E) (ext : W₀.E.as ⟶ W₁.E.as),
      HEq (Env.Prefix.refl (E := W₀.E)) ext ∧
      BindingsExtend W₀ W₁ ext List.nil ∧
      (∀ p ∈ rows.rows, ¬ SafeDecl p.2) ∧
      match captured.decl with
      | .Axiom sig true =>
        ∃ d, rows.rows = [(sig.«name», d)] ∧ d.unsafe_ = true ∧ d.kind = .Axiom ∧
          InstalledSigMatches captured.preArenas rows.postArenas sig d
      | .Definition sig val hints .Unsafe =>
        ∃ d valInst, rows.rows = [(sig.«name», d)] ∧ d.unsafe_ = true ∧
          d.kind = .Definition valInst hints ∧
          InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
          ExprTreeEq captured.preArenas rows.postArenas val valInst
      | .Definition sig val hints .Partial =>
        ∃ d valInst, rows.rows = [(sig.«name», d)] ∧ d.«partial» = true ∧
          d.kind = .Definition valInst hints ∧
          InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
          ExprTreeEq captured.preArenas rows.postArenas val valInst
      | .Opaque sig _ true =>
        ∃ d, rows.rows = [(sig.«name», d)] ∧ d.unsafe_ = true ∧ d.kind = .Opaque ∧
          InstalledSigMatches captured.preArenas rows.postArenas sig d
      | .MutualDefinitions defs safety =>
        (safety = .Unsafe ∨ safety = .Partial) ∧
        rows.rows.length = defs.val.length ∧
        List.Forall₂ (fun md r =>
          ∃ valInst,
            r.1 = md.signature.«name» ∧
            r.2.kind = .Definition valInst md.hints ∧
            (safety = .Unsafe → r.2.unsafe_ = true) ∧
            (safety = .Partial → r.2.«partial» = true) ∧
            InstalledSigMatches captured.preArenas rows.postArenas md.signature r.2 ∧
            ExprTreeEq captured.preArenas rows.postArenas md.value valInst)
          defs.val rows.rows
      | .Inductive blk =>
        -- Unsafe inductive blocks install every submitted former, constructor, and generated recursor
        -- with exact role structure and `unsafe_ = true`.
        ExactFreshRows captured.preArenas (fun _ _ => True) (.Inductive blk) rows ∧
        (∀ r ∈ rows.rows, r.2.unsafe_ = true)
      | _ => False
  else
    match captured.decl with
    | .Axiom sig false =>
      ∃ (hnodup : sig.params.val.Nodup) (d : Kernel.env.Decl)
        (A : Expr W₀.ζ sig.params.val.length 0) (u : Level sig.params.val.length),
        rows.rows = [(sig.«name», d)] ∧
        SafeDecl d ∧ d.kind = .Axiom ∧
        InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) sig.ty A (.sort u) ∧
        W₀.E[.nil] ⊢ A : .sort u ∧
        ∃ (hζ : W₁.ζ = W₀.ζ.snoc (.const .axiom sig.params.val.length)),
          HEq W₁.E (W₀.E.snoc (.axiom A)) ∧
          ∃ (ext : W₀.E.as ⟶ W₁.E.as),
            BindingsExtend W₀ W₁ ext
              ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 },
                .const .axiom sig.params.val.length (hζ ▸ Head.here))])
    | .Definition sig val hints .Safe =>
      ∃ (hnodup : sig.params.val.Nodup) (d : Kernel.env.Decl) (valInst : U32)
        (A : Expr W₀.ζ sig.params.val.length 0) (v : Expr W₀.ζ sig.params.val.length 0)
        (u : Level sig.params.val.length),
        rows.rows = [(sig.«name», d)] ∧
        SafeDecl d ∧ d.kind = .Definition valInst hints ∧
        InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
        ExprTreeEq captured.preArenas rows.postArenas val valInst ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) sig.ty A (.sort u) ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) val v A ∧
        W₀.E[.nil] ⊢ A : .sort u ∧ W₀.E[.nil] ⊢ v : A ∧
        ∃ (hζ : W₁.ζ = W₀.ζ.snoc (.const .«def» sig.params.val.length)),
          HEq W₁.E (W₀.E.snoc (.«def» A v)) ∧
          ∃ (ext : W₀.E.as ⟶ W₁.E.as),
            BindingsExtend W₀ W₁ ext
              ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 },
                .const .«def» sig.params.val.length (hζ ▸ Head.here))])
    | .Theorem sig val =>
      ∃ (hnodup : sig.params.val.Nodup) (d : Kernel.env.Decl)
        (A : Expr W₀.ζ sig.params.val.length 0) (v : Expr W₀.ζ sig.params.val.length 0),
        rows.rows = [(sig.«name», d)] ∧
        SafeDecl d ∧ d.kind = .Opaque ∧
        InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) sig.ty A (.sort .zero) ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) val v A ∧
        W₀.E[.nil] ⊢ A : .sort .zero ∧ W₀.E[.nil] ⊢ v : A ∧
        ∃ (hζ : W₁.ζ = W₀.ζ.snoc (.const .«opaque» sig.params.val.length)),
          HEq W₁.E (W₀.E.snoc (.«opaque» A)) ∧
          ∃ (ext : W₀.E.as ⟶ W₁.E.as),
            BindingsExtend W₀ W₁ ext
              ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 },
                .const .«opaque» sig.params.val.length (hζ ▸ Head.here))])
    | .Opaque sig val false =>
      ∃ (hnodup : sig.params.val.Nodup) (d : Kernel.env.Decl)
        (A : Expr W₀.ζ sig.params.val.length 0) (v : Expr W₀.ζ sig.params.val.length 0)
        (u : Level sig.params.val.length),
        rows.rows = [(sig.«name», d)] ∧
        SafeDecl d ∧ d.kind = .Opaque ∧
        InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) sig.ty A (.sort u) ∧
        TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
          sig.params.val hnodup .nil (fun _ => none) val v A ∧
        W₀.E[.nil] ⊢ A : .sort u ∧ W₀.E[.nil] ⊢ v : A ∧
        ∃ (hζ : W₁.ζ = W₀.ζ.snoc (.const .«opaque» sig.params.val.length)),
          HEq W₁.E (W₀.E.snoc (.«opaque» A)) ∧
          ∃ (ext : W₀.E.as ⟶ W₁.E.as),
            BindingsExtend W₀ W₁ ext
              ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 },
                .const .«opaque» sig.params.val.length (hζ ▸ Head.here))])
    | .Quotient sig qkind =>
      let (kq, qstr) := QuotKindMatches qkind
      ∃ (hnodup : sig.params.val.Nodup) (d : Kernel.env.Decl),
        rows.rows = [(sig.«name», d)] ∧
        SafeDecl d ∧ d.kind = .Quot qstr ∧ d.identity = none ∧
        InstalledSigMatches captured.preArenas rows.postArenas sig d ∧
        match qkind with
        | .«Type» =>
          NameKeyDenotes captured.preArenas.keys sig.«name» `Quot ∧
          ∃ (ηEq : Head W₀.ζ (.«inductive» Eq.sig)) (occEq : Occurrence)
            (A₀ : Expr W₀.ζ sig.params.val.length 0) (u : Level sig.params.val.length)
            (Hspec : HeadSpec (W₀.ζ.snoc .quot) sig.params.val.length),
            B₀.support `Eq = some occEq ∧
            B₀.coord occEq = some (.ind ηEq ⟨0, by decide⟩) ∧
            (W₀.E.get ηEq).block = Eq.block ∧
            -- Read submitted `sig.ty` in predecessor `W₀`:
            TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
              sig.params.val hnodup .nil (fun _ => none) sig.ty A₀ (.sort u) ∧
            quotHeadSpec (W₀.E.snoc (.quot ηEq)) .here kq
              ((List.finRange sig.params.val.length).map Level.param) = some Hspec ∧
            let A : Expr (W₀.ζ.snoc .quot) sig.params.val.length 0 :=
              A₀.map (Env.Prefix.step (E₁ := W₀.E) (entry := .quot ηEq) .refl).sigs
            ∃ (hζ : W₁.ζ = W₀.ζ.snoc .quot),
              HEq W₁.E (W₀.E.snoc (.quot ηEq)) ∧
              (W₀.E.snoc (.quot ηEq))[.nil] ⊢ A ≡ Hspec.type typ ∧
              (W₀.E.snoc (.quot ηEq))[.nil] ⊢ A : .sort u ∧
              ∃ (ext : W₀.E.as ⟶ W₁.E.as),
                BindingsExtend W₀ W₁ ext
                  ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 },
                    .quotTy (hζ ▸ Head.here))])
        | .Constructor | .Lift | .Induction =>
          let expectedName : Lean.Name :=
            match qkind with
            | .Constructor => `Quot.mk
            | .Lift => `Quot.lift
            | .Induction => `Quot.ind
            | .«Type» => `Quot
          NameKeyDenotes captured.preArenas.keys sig.«name» expectedName ∧
          ∃ (ηQuot : Head W₀.ζ .quot) (occTy : Occurrence)
            (A : Expr W₀.ζ sig.params.val.length 0) (u : Level sig.params.val.length)
            (Hspec : HeadSpec W₀.ζ sig.params.val.length),
            B₀.support `Quot = some occTy ∧
            B₀.coord occTy = some (.quotTy ηQuot) ∧
            -- Constructor `Quot.mk` must precede either eliminator and be bound at `B₀.support `Quot.mk`:
            (qkind = .Lift ∨ qkind = .Induction →
              ∃ occMk, B₀.support `Quot.mk = some occMk ∧ B₀.coord occMk = some (.quotMk ηQuot)) ∧
            quotHeadSpec W₀.E ηQuot kq
              ((List.finRange sig.params.val.length).map Level.param) = some Hspec ∧
            TypedRead W₀.E .all B₀ captured.preArenas.nodes captured.preArenas.levels
              sig.params.val hnodup .nil (fun _ => none) sig.ty A (.sort u) ∧
            W₀.E[.nil] ⊢ A ≡ Hspec.type typ ∧
            W₁.ζ = W₀.ζ ∧ HEq W₁.E W₀.E ∧
            ∃ (ext : W₀.E.as ⟶ W₁.E.as),
              let newRc : RoleCoord (ζ := W₁.ζ) :=
                match qkind with
                | .Constructor => .quotMk (ηQuot.map ext.sigs)
                | .Lift => .quotLift (ηQuot.map ext.sigs)
                | .Induction => .quotInd (ηQuot.map ext.sigs)
                | .«Type» => .quotTy (ηQuot.map ext.sigs)
              BindingsExtend W₀ W₁ ext
                ([({ epoch, eventIdx := captured.eventIdx, rowInBlock := 0 }, newRc)])
    | .Inductive block =>
      ∃ (ι : IndSig) (I : Inductive W₀.ζ ι)
        (hζ : W₁.ζ = W₀.ζ.snoc (.«inductive» ι))
        (hE : HEq W₁.E (W₀.E.snoc (.«inductive» I)))
        (decor : IndBlockDecor (W₀.E.snoc (.«inductive» I)) .here)
        (ext : W₀.E.as ⟶ W₁.E.as),
        InductiveBlockWF W₀.E I ∧
        HEq (Env.Prefix.step (E₁ := W₀.E) (entry := .«inductive» I) .refl) ext ∧
        -- Bind all `m + C + m + N` installed public roles at their exact ordinals:
        let η₁ : Head W₁.ζ (.«inductive» ι) := hζ ▸ Head.here
        let formerAdded : List (Occurrence × RoleCoord (ζ := W₁.ζ)) :=
          (List.finRange ι.nsorts).map fun s =>
            ({ epoch, eventIdx := captured.eventIdx, rowInBlock := indFormerOrd s.val }, .ind η₁ s)
        let ctorAdded : List (Occurrence × RoleCoord (ζ := W₁.ζ)) :=
          (List.finRange ι.nsorts).flatMap fun s =>
            (List.finRange (ι.nctors s)).map fun c =>
              ({ epoch, eventIdx := captured.eventIdx, rowInBlock := indCtorOrd block s.val c.val },
                .ctor η₁ s c)
        let primRecAdded : List (Occurrence × RoleCoord (ζ := W₁.ζ)) :=
          (List.finRange ι.nsorts).map fun s =>
            ({ epoch, eventIdx := captured.eventIdx, rowInBlock := indRecrOrd block s.val },
              .recr η₁ (.inl s))
        let auxRecAdded : List (Occurrence × RoleCoord (ζ := W₁.ζ)) :=
          (List.finRange ι.nnested).map fun a =>
            ({ epoch, eventIdx := captured.eventIdx, rowInBlock := indAuxRecrOrd block a.val },
              .recr η₁ (.inr a))
        BindingsExtend W₀ W₁ ext (formerAdded ++ ctorAdded ++ primRecAdded ++ auxRecAdded) ∧
        ∃ (B₁' : BindingTable (W₀.E.snoc (.«inductive» I))
            (Env.Prefix.trans (Env.Prefix.trans W₀.seedFromPUnit W₀.aboveSeed) (Env.Prefix.step .refl))),
          HEq B₁ B₁' ∧
          B₁'.indDecor .here = some decor ∧
          (if fullInd then
            ∃ (w : SessionTheory.DiscoveryAt SessionTheory.SessionHead Occurrence)
              (pres : SessionTheory.SourcePresentation SessionTheory.SessionHead),
              EndPresentation h block captured.preArenas w (SessionTheory.memberArity ι)
                (SessionTheory.memberFields ι) pres ∧
              SubmittedIndCorresp h W₀.E B₀ I decor epoch captured.eventIdx block captured.preArenas w ∧
              GeneratedRecCorresp W₀.E I B₁' decor block captured.preArenas rows pres
          else
            PositionalIndCorresp W₀.E I B₁' decor block captured.preArenas rows)
    | _ => False

/-- Full single-submission transition `StepDecl`. -/
def StepDecl (h : HistoryCut) (ev : SubmittedRecord) (W₀ W₁ : World) : Prop :=
  StepDeclCore true h ev W₀ W₁

/-! ### `Diagram`, `Realizes`, `CatalogueEq`, `AxiomLedger`, and `CutOK` -/

/-- A `Diagram` assigns a `World` to each required M1–M3 `HistoryCut` in a predecessor-closed
domain `inDom` (carrying the membership proof, inherited on every recursive predecessor). -/
structure Diagram where
  inDom : HistoryCut → Prop
  closed : ∀ h, inDom h →
    match h with
    | .fresh _ => True
    | .snoc h' _ => inDom h'
  world : (h : HistoryCut) → inDom h → World

/-- Bracket-like total lookup returning a world when `h` is in `D`'s domain. -/
def Diagram.get (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : World :=
  D.world h hh

/-- `FreshSeedEq W`: `seedEnv = E = punitEnv`, reflexive arrows, and completely empty public
binding tables (`coord`, `resolve`, `support`, `indDecor` all `none` at every scope). -/
def FreshSeedEq (W : World) : Prop :=
  W.ζseed = punitSigs ∧
  W.ζ = punitSigs ∧
  HEq W.seedEnv punitEnv ∧
  HEq W.E punitEnv ∧
  ∀ sc,
    (∀ o, (W.atScope sc).coord o = none) ∧
    (∀ slot, (W.atScope sc).resolve slot = none) ∧
    (∀ k, (W.atScope sc).support k = none) ∧
    (∀ {ι} (η : Head W.ζ (.«inductive» ι)), (W.atScope sc).indDecor η = none)

/-- `RealizesCore` for M1–M3: structural recursion on
`HistoryCut` parameterized solely by `fullInd` (zero existential `baseWorld`/`replayRel`
predicates). -/
def RealizesCore (fullInd : Bool) (D : Diagram) : (h : HistoryCut) → D.inDom h → Prop
  | .fresh _, hh => FreshSeedEq (D.world _ hh)
  | .snoc h ev, hh =>
    have hh' : D.inDom h := D.closed (.snoc h ev) hh
    RealizesCore fullInd D h hh' ∧
    StepDeclCore fullInd h ev (D.world h hh') (D.world (.snoc h ev) hh)

/-- Full `Realizes` predicate. -/
def Realizes (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  RealizesCore true D h hh

/-- All safe installed occurrences introduced along a completed M1–M3 `HistoryCut`. -/
def safeOccurrences : HistoryCut → List Occurrence
  | .fresh _ => []
  | .snoc h ev =>
    let newOccs :=
      if ev.captured.submittedSafe then
        (ev.rows.rows.zipIdx).map fun (_, k) =>
          { epoch := ev.epoch, eventIdx := ev.captured.eventIdx, rowInBlock := k }
      else []
    safeOccurrences h ++ newOccs

/-- Safe axiom record retaining the exact introducing predecessor cut `introCut` and arenas so
`AxiomLedger` evaluates each axiom's type at its introduction scope rather than under `∀ sc`. -/
structure SafeAxiomEntry where
  occ : Occurrence
  introCut : HistoryCut
  decl : Kernel.env.Decl
  postArenas : CapturedArenas

/-- All safe axiom entries retained along a completed M1–M3 `HistoryCut`. -/
def safeAxiomOccurrences : HistoryCut → List SafeAxiomEntry
  | .fresh _ => []
  | .snoc h ev =>
    let newAxs :=
      if ev.captured.submittedSafe then
        (ev.rows.rows.zipIdx).filterMap fun (p, k) =>
          match p.2.kind with
          | .Axiom =>
            some {
              occ := { epoch := ev.epoch, eventIdx := ev.captured.eventIdx, rowInBlock := k }
              introCut := h
              decl := p.2
              postArenas := ev.rows.postArenas
            }
          | _ => none
      else []
    safeAxiomOccurrences h ++ newAxs

/-- `CatalogueEq D h`:
- Every `atScope` binding table at `D[h]` shares the same `coord` AND `indDecor` maps.
- `ScopeResolveEq h W`: `resolve` and `support` match the physical placements of `cutNamedRows h`.
- `dom(B.coord) = safeOccurrences h`.
- Full per-role surjectivity above the private `PUnit` seed: every `.const`, every primary sort,
  constructor, primary/auxiliary recursor of every non-`PUnit` `.inductive` head (with `indDecor`
  present on every public inductive and absent on `PUnit`), and every `.quot` type head is bound
  to an occurrence in `coord`. -/
def CatalogueEq (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  let W := D.world h hh
  let punitPos :=
    ((Head.here : Head punitSigs (.«inductive» PUnit.sig)).map
      (Env.Prefix.trans W.seedFromPUnit W.aboveSeed).sigs).position
  -- Scope invariance of `coord` AND `indDecor`:
  (∀ sc₁ sc₂ o, (W.atScope sc₁).coord o = (W.atScope sc₂).coord o) ∧
  (∀ sc₁ sc₂ {ι} (η : Head W.ζ (.«inductive» ι)),
    (W.atScope sc₁).indDecor η = (W.atScope sc₂).indDecor η) ∧
  -- Exact physical `resolve` and `support` graphs:
  ScopeResolveEq h W ∧
  -- Exact domain of `coord`:
  (∀ sc o, (∃ rc, (W.atScope sc).coord o = some rc) ↔ o ∈ safeOccurrences h) ∧
  -- Full per-role surjectivity and decoration presence above the private `PUnit` seed:
  (∀ sc (sig : Sig) (η : Head W.ζ sig),
    match sig, η with
    | .const kind nl, η =>
      ∃ o, (W.atScope sc).coord o = some (.const kind nl η)
    | .«inductive» ι, η =>
      if η.position = punitPos then
        (W.atScope sc).indDecor η = none
      else
        (∃ d, (W.atScope sc).indDecor η = some d) ∧
        (∀ s : Fin ι.nsorts, ∃ o, (W.atScope sc).coord o = some (.ind η s)) ∧
        (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)),
          ∃ o, (W.atScope sc).coord o = some (.ctor η s c)) ∧
        (∀ s : ι.SortIdx, ∃ o, (W.atScope sc).coord o = some (.recr η s))
    | .quot, η =>
      ∃ o, (W.atScope sc).coord o = some (.quotTy η))

/-- Bidirectional axiom ledger `AxiomLedger D h hh`:
- Forward: every retained safe axiom entry `entry ∈ safeAxiomOccurrences h` corresponds to an
  `Entry.axiom` head `η` in `W.E` with matching arity, whose type equals the transport along
  `preIntro : WIntro.E.as ⟶ W.E.as` of its reading at its introducing predecessor world `WIntro`.
- Backward: every `Entry.axiom` head in `W.E` comes from a retained safe axiom entry in `h`. -/
def AxiomLedger (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  let W := D.world h hh
  let axs := safeAxiomOccurrences h
  (∀ (entry : SafeAxiomEntry), entry ∈ axs →
    ∃ (hhIntro : D.inDom entry.introCut)
      (preIntro : (D.world entry.introCut hhIntro).E.as ⟶ W.E.as)
      (η : Head W.ζ (.const .axiom entry.decl.params.val.length))
      (hnodup : entry.decl.params.val.Nodup)
      (A₀ : Expr (D.world entry.introCut hhIntro).ζ entry.decl.params.val.length 0),
      (∀ sc, (W.atScope sc).coord entry.occ =
        some (.const .axiom entry.decl.params.val.length η)) ∧
      let WIntro := D.world entry.introCut hhIntro
      let scIntro : ReadScope := {
        epoch := entry.occ.epoch, eventIdx := entry.occ.eventIdx,
        arenas := entry.postArenas, stage := .completed
      }
      ExprDenotes WIntro.E .all (WIntro.atScope scIntro)
        entry.postArenas.nodes entry.postArenas.levels
        entry.decl.params.val hnodup .nil (fun _ => none) entry.decl.ty A₀ ∧
      (W.E.get η).constType = A₀.map preIntro.sigs) ∧
  (∀ (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
    ∃ entry ∈ axs,
      entry.decl.params.val.length = nl ∧
      ∀ sc, (W.atScope sc).coord entry.occ = some (.const .axiom nl η))

/-- `CutOK`:
a completed cut satisfies `Realizes`, `EnvWF`, `CatalogueEq`, and `AxiomLedger`. -/
def CutOKCore (fullInd : Bool) (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  RealizesCore fullInd D h hh ∧
  EnvWF (D.world h hh).E ∧
  CatalogueEq D h hh ∧
  AxiomLedger D h hh

/-- Full `CutOK` predicate. -/
def CutOK (D : Diagram) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  CutOKCore true D h hh

end Leap.EndStatement
