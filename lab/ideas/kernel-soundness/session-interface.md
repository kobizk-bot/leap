# Session theorem interface for M1–M3 and local M4

**Signed by the Astra reviewer and the Fable reviewer.**

2026-12-05 — The signatures cover the written constructor telescopes, the typed exchanges with positional fields, the projection-motive invariant indexed by the block decoration, and the discovery run over a head type and a placement type, `Placement` in the session.

2026-12-05 — The full arm of `StepBlock` binds one typed discovery run, shared by submission and the source presentation, with private families as heads of their own; the positional arm takes the decoration. The forms are those the inductive interface's statement amendments define.

This milestone concerns every live prefix of returned calls. The two existence claims about closed returning transcripts belong to the extraction and host milestone. Both standing reviewers own the interface. A worker proposes an amendment to them, and both approve the exact revision before either side uses the change.

## Pure cell views and the bridge to the signed statement

The theory imports Metalean and its Lean dependencies only. A slot stays an element of a parameter type `H`; `index : H → Nat` gives its numeric index when a constructor calls for one. The concrete instance takes `H := U32` and `index := fun h => h.val`. This preserves parameter vectors and all their dependent lengths literally. The theory works directly on finite cell readings. It never needs a second, recursively decoded expression language.

```lean
inductive LevelView (H : Type) where
  | zero
  | param (name : H)
  | succ (u : H)
  | max (u v : H)
  | imax (u v : H)

inductive NodeView (H : Type) where
  | bound (index : Nat)
  | free (id : H)
  | sort (level : H)
  | const (name : H) (levels : List H)
  | app (fn arg : H)
  | lam (domain body : H)
  | pi (domain body : H)
  | letE (type value body : H)
  | proj (owner : H) (field : Nat) (subject : H)
  | natLit (value : Nat)
  | strLit (text : String)

inductive KeyView (H : Type) where
  | root
  | str (parent : H) (component : String)
  | num (parent : H) (component : Nat)

structure Cells (H : Type) where
  nameCount : Nat
  levelCount : Nat
  nodeCount : Nat
  key : Nat → Option (KeyView H)
  level : Nat → Option (LevelView H)
  node : Nat → Option (NodeView H)
```

Project a captured node or level with `Option.map`. Map every constructor by its arguments, projecting bound indices, projection field indices and big naturals to their natural values. Flatten a constant's universe arguments with the signed `UniverseArgs.toList`. For names use `Option.bind`; an invalid UTF-8 string component maps to `none`. Key derivability is then equivalent even for an arbitrary scope whose key graph contains invalid UTF-8 or cycles. The pure finite-derivation relation has the root rule and the two extension rules following the parent edge. For the reverse implication, invert the matching projected lookup. For a string key, this yields the original key, a successful decode and the parent index; apply the induction hypothesis to the derivation for the parent. The root and numeral cases follow by the same constructor inversion with no decode. This proves an iff for every scope, including scopes outside well-formed histories.

Keep the three distinct judgments for levels: structural comparison across arenas retains operand order and compares parameter *names*, raw level reading uses a parameter's position in the supplied vector, and semantic reading interprets that raw tree. Translating a raw level derivation in either direction uses the corresponding constructor on the matching projected cell, the same parameter lookup at a `Fin ps.length` index, and the induction hypotheses on the children. The iff for semantic reading uses the same witness tree in both directions. Existing definitions are in `src/LeapRefinement/Decode.lean:52–98`.

For the reading of expressions, move the constructors at `src/LeapRefinement/EndStatement/Syntax.lean:613–676` verbatim up to the view substitutions. The pure binding table's domain for `resolve` is `H`, so the concrete instance can copy `resolve`, `coord`, `indDecor`, their proofs and `support` without changes. Terms, telescope, free map, head rules, `denoteCoord`, `litC`, `litN`, `litL`, `litS` and `TelescopeProjOK` have the same indices and definitions. Compare the concrete specialization with the pinned reading by induction on either derivation. For each cell premise, case on the original option and constructor, simplify its view and invert `some` equality. The constant case transports the universal argument list by induction on its `List.Forall₂` proof; both `none` and an empty vector project to the same argument list, as the old rule specifies. The binder cases recurse under the same extended telescope and free map. The projection case uses the same owner occurrence, field permutation, source telescope, subject typing, stage permission and projection-motive witness on both sides. The literal cases keep the same denoting expression. For `TypedRead`, carry the same positive witness and typing proof; convert each alternate reading in the *opposite* direction before invoking coherence. This proves an iff with identical expression and type, with no totality requirement on the supplied tables or cells.

The concrete adapter also owes equivalences for every relation the signed conclusion observes, including raw tree comparison, binder peeling, returned domains and the staged inductive clauses. Agreement on closed constants alone does not establish that bridge.

## Submissions and installed rows

Source signatures and installed row signatures contain the same three fields. A submitted theorem and opaque declaration remain separate. The installed identity retains either a body and its theorem tag, a 128-bit fingerprint, or inductive metadata. It is necessary for error accounting and duplicate receipts even when the theory creates zero logical entries. The following views live alongside `Cells`. `Export.Hints`, `Export.Safety` and `Export.QuotKind` are the pure enumerations in `Metalean/Export/Basic.lean:129–146`.

```lean
structure SignatureView (H : Type) where
  name : H
  params : List H
  ty : H

structure RuleView (H : Type) where
  ctor : H
  nfields : Nat
  rhs : H

inductive IdentityView (H : Type) where
  | body (v : H) (theoremTag : Bool)
  | theoremHash (fingerprint : Nat)
  | former (params indices : Nat) (ctors all : List H) (nested : Nat)
      (recursive reflexive unsafeFlag : Bool)
  | ctor (parent : H) (params fields : Nat) (unsafeFlag : Bool)

inductive KindView (H : Type) where
  | axiomRow
  | definition (value : H) (hints : Metalean.Export.Hints)
  | opaqueRow
  | former (params indices : Nat) (ctors : List H) (recursive reflexive : Bool)
      (nested : Nat) (all : List H) (resultLevel indexLevel : H)
  | ctor (parent : H) (params fields : Nat)
  | recursor (params indices motives minors : Nat) (rules : List (RuleView H))
      (k : Bool) (parent : H)
  | quotient (tag : String)

structure RowView (H : Type) extends SignatureView H where
  kind : KindView H
  unsafeFlag : Bool
  partialFlag : Bool
  identity : Option (IdentityView H)

structure SubmittedCtor (H : Type) where
  sig : SignatureView H
  fields : Nat
  unsafeFlag : Bool

structure SubmittedFormer (H : Type) where
  sig : SignatureView H
  indices : Nat
  constructors : List (SubmittedCtor H)
  unsafeFlag : Bool

structure SubmittedDef (H : Type) where
  sig : SignatureView H
  value : H
  hints : Metalean.Export.Hints

inductive DeclView (H : Type) where
  | axiomRow (sig : SignatureView H) (unsafeFlag : Bool)
  | definition (d : SubmittedDef H) (safety : Metalean.Export.Safety)
  | theoremRow (sig : SignatureView H) (value : H)
  | opaqueRow (sig : SignatureView H) (value : H) (unsafeFlag : Bool)
  | block (params : Nat) (types : List (SubmittedFormer H))
  | quotient (sig : SignatureView H) (kind : Metalean.Export.QuotKind)
  | mutualDefs (defs : List (SubmittedDef H)) (safety : Metalean.Export.Safety)

structure RecordView (H : Type) where
  epoch : Nat
  eventIdx : Nat
  submitted : DeclView H
  before : Cells H
  expectedNames : List H
  submittedSafe : Bool
  rows : List (H × RowView H)
  removed : List H
  after : Cells H

inductive Cut (H : Type) where
  | fresh (epoch : Nat)
  | snoc (pred : Cut H) (q : RecordView H)
```

Project concrete declarations into these views by constructor matching in `generated/Kernel/Types.lean:303–376,734–809`. Use unsigned values for counts, indices, heights and fingerprints. Preserve handles for names and expression or universe references. The stored quotient tag is a string; a submitted quotient kind is a four-way sum. Copy flags, removed keys, argument order, every rule and both retained inductive identity vectors. The refinement proves the `expectedNames` and `submittedSafe` fields equal the functions of the submitted declaration at creation of the record. The pure interface retains both fields so that mapping an arbitrary old record requires no reachability or well-formedness proof. Fresh row order and duplicate member order are separately computed functions.

## Cuts, names and the observer

A cut has an input-allocation identity and an ordered sequence of fresh accepted submissions that have settled on that history. Each row has an occurrence identity given by its input allocation, declaration event and index in the block. The index is in canonical role order for fresh declarations. A duplicate receipt instead uses submitted member order. Interned slot numbers can be reused after rollback. A theory-side name is a structural `Lean.Name`, and the map from a particular scope's name slots to names is a partial function. Different scopes can give the same slot number different meanings.

The following part of the interface is independent of expression reading. It uses only core Lean. Rows are listed in the canonical installation order at the cut. The refinement supplies the row list and proves both uniqueness properties from the cut's installation history. The caller supplies neither property to the final theorem.

```lean
structure Placement where
  epoch : Nat
  eventIdx : Nat
  rowInBlock : Nat
  deriving DecidableEq

structure NamedPlacement where
  name : Lean.Name
  occurrence : Placement
  safe : Bool

def atName (rows : List NamedPlacement) (n : Lean.Name) : Option Placement :=
  (rows.find? (fun r => r.name == n)).map NamedPlacement.occurrence

def resolveAt {H : Type} (rows : List NamedPlacement) (decode : H → Option Lean.Name)
    (slot : H) : Option Placement :=
  (decode slot).bind (atName rows)

def supportAt (rows : List NamedPlacement) (spellings : List Lean.Name)
    (n : Lean.Name) : Option Placement :=
  if n ∈ spellings then atName rows n else none

def onCoordinates {α : Type} (coord : Placement → Option α)
    (o : Option Placement) : Option Placement :=
  o.bind fun p => if (coord p).isSome then some p else none

theorem onCoordinates_bind {α : Type} (coord : Placement → Option α)
    (o : Option Placement) :
    (onCoordinates coord o).bind coord = o.bind coord
```

The theory fixes `spellings` to the signed spelling list. Its public table takes `resolveAt` and `supportAt` for every placement including flagged rows. Its checker table applies `onCoordinates` to both results. Both tables use the same coordinate map and inductive decorations. For the displayed theorem, split on `o`. At `none` both sides reduce to `none`. At `some p`, split on `coord p`. A missing coordinate gives `none` on both sides, and `some r` gives `some r` on both. For the lookup equation of `atName`, induct on the rows. If the head name matches, the tail contains no row of that name by the duplicate-free name list in `CutWF`. Otherwise drop the head and apply the induction hypothesis. Substitution yields the exact graph of either public lookup. For an arbitrary scope, `decode slot = some n` means the finite structural derivation of the slot's name is `n`. A scope with a cyclic or missing key can have `none`. This specification applies even to the arbitrary completed scopes quantified over by the end statement.

Source abbreviations in the statements below refer to the refinement sources at `835d327e5a`. E denotes `src/LeapRefinement/EndStatement`, MO denotes `layered/Layered/Nbe/Motives.lean`, IB denotes `layered/Layered/Check/InductiveBridge.lean` and FR denotes `layered/Layered/Check/FootprintRestrict.lean`. Numbered proof lemmas are in the theory paper.

## 1. Worlds, tables, well-formed cuts and coupling

Throughout, `variable {H : Type} [DecidableEq H] (index : H → Nat)`.

### 1.1 Rows of a cut

```lean
/-- An installed row with the name its key denotes, its placement and the cells at the end of the call that installed it. -/
structure PlacedRow (H : Type) where
  name : Lean.Name
  occ : Placement
  row : RowView H
  cells : Cells H
  safeRecord : Bool

def RowView.Safe (r : RowView H) : Prop := r.unsafeFlag = false ∧ r.partialFlag = false

inductive NameDenotes (index : H → Nat) (keys : Nat → Option (KeyView H)) :
    H → Lean.Name → Prop where
  | root {n} : keys (index n) = some .root → NameDenotes index keys n .anonymous
  | str {n p s nm} : keys (index n) = some (.str p s) → NameDenotes index keys p nm →
      NameDenotes index keys n (.str nm s)
  | num {n p k nm} : keys (index n) = some (.num p k) → NameDenotes index keys p nm →
      NameDenotes index keys n (.num nm k)

/-- The name a key slot denotes in `c`, when its finite derivation exists. -/
noncomputable def decodeName (c : Cells H) (s : H) : Option Lean.Name :=
  open Classical in if h : ∃ nm, NameDenotes index c.key s nm then some h.choose else none

noncomputable def RecordView.placed (q : RecordView H) : List (PlacedRow H) :=
  q.rows.zipIdx.filterMap fun ((k, r), i) =>
    (decodeName index q.after k).map fun nm =>
      ⟨nm, ⟨q.epoch, q.eventIdx, i⟩, r, q.after, q.submittedSafe⟩

noncomputable def Cut.rows : Cut H → List (PlacedRow H)
  | .fresh _ => []
  | .snoc h q => h.rows ++ q.placed index

noncomputable def Cut.named (h : Cut H) : List NamedPlacement :=
  (h.rows index).map fun r => ⟨r.name, r.occ, decide r.row.Safe⟩

def Cut.safeOccs (h : Cut H) : List Placement :=
  ((h.rows index).filter (·.safeRecord)).map (·.occ)

/-- A retained safe axiom row with the cut it was introduced at. -/
structure AxiomRow (H : Type) where
  occ : Placement
  intro : Cut H
  row : RowView H
  cells : Cells H

noncomputable def Cut.safeAxioms : Cut H → List (AxiomRow H)
  | .fresh _ => []
  | .snoc h q => h.safeAxioms ++
      (if q.submittedSafe then
        (q.placed index).filterMap fun r =>
          match r.row.kind with
          | .axiomRow => some ⟨r.occ, h, r.row, r.cells⟩
          | _ => none
      else [])
```

`NameDenotes` is the interface's finite derivation relation on key cells (E/Realizes.lean:25 context). `decodeName_eq_some : decodeName index c s = some nm ↔ NameDenotes index c.key s nm` holds because the relation is functional (root rule and one parent edge per cell). The lookups `atName`, `resolveAt`, `supportAt` of the interface are used on the plain list `h.named` (the interface's `Catalogue` without its two proof fields; the proofs are fields of `CutWF` below, so that definitions never depend on proofs).

### 1.2 Worlds and tables

A theory world has no scope-indexed tables. Its tables at a scope are computed from the cut's rows and the scope's key cells, so `resolve` and `support` are the catalogue's by construction and `coord`, `indDecor` do not depend on the scope.

```lean
structure TWorld where
  ζseed : Sigs
  ζ : Sigs
  seedEnv : Env ζseed
  E : Env ζ
  seedFromPUnit : Env.Prefix punitEnv seedEnv
  aboveSeed : Env.Prefix seedEnv E
  coord : Placement → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ o₁ o₂ rc, coord o₁ = some rc → coord o₂ = some rc → o₁ = o₂
  seedPriv : ∀ o rc, coord o = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map
      (Env.Prefix.trans seedFromPUnit aboveSeed).sigs).position

abbrev TWorld.pre (W : TWorld) : punitEnv.as ⟶ W.E.as := Env.Prefix.trans W.seedFromPUnit W.aboveSeed

/-- The public table: every installed row resolves, flagged rows included. The signed statement reads through it. -/
noncomputable def TWorld.pub (W : TWorld) (h : Cut H) (c : Cells H) : BindingTable H W.E W.pre where
  resolve s := resolveAt (h.named index) (decodeName index c) s
  coord := W.coord
  indDecor := W.indDecor
  coordInj := W.coordInj
  seedPriv := W.seedPriv
  support k := supportAt (h.named index) fixedSpellings k

/-- The checker table: the public table restricted to placements that have a coordinate. The checker's soundness reads through it. -/
noncomputable def TWorld.chk (W : TWorld) (h : Cut H) (c : Cells H) : BindingTable H W.E W.pre :=
  { W.pub index h c with
    resolve := fun s => onCoordinates W.coord ((W.pub index h c).resolve s)
    support := fun k => onCoordinates W.coord ((W.pub index h c).support k) }

/-- The logical world a row or a check reads in. -/
noncomputable def TWorld.logical (W : TWorld) (hE : EnvWF W.E) (h : Cut H) (c : Cells H)
    (ps : List H) (hnd : ps.Nodup) : LogicalWorld H :=
  ⟨W.ζ, W.E, hE, W.pre, W.chk index h c, c.node, c.level, ps, hnd, false, false⟩
```

`LogicalWorld H` is MO:65-76 under the views. The refinement's bridge defines the signed `World` of a cut as the pullback `atScope sc := W.pub index (view h) (view sc.arenas)` for every stage, so `ScopeResolveEq` and the two scope-invariance conjuncts of `CatalogueEq` hold by `atName`'s graph lemma and by definition; the theory states and proves only what is left of `CatalogueEq` (`CatOK` below).

### 1.3 Well-formed cuts

`CutWF` is pure and is proved by the refinement for every cut of a reachable prefix. The theory uses exactly these fields.

```lean
def CellsLe (a b : Cells H) : Prop :=
  (∀ i x, a.node i = some x → b.node i = some x) ∧
  (∀ i x, a.level i = some x → b.level i = some x) ∧
  (∀ i x, a.key i = some x → b.key i = some x)

/-- What the installed rows of a safe constant or quotient record are, relative to its submitted signature. -/
def SingleRowShape (q : RecordView H) (sig : SignatureView H) (kindOK : KindView H → Prop) : Prop :=
  ∃ r : RowView H, q.rows = [(sig.name, r)] ∧ r.name = sig.name ∧ r.params = sig.params ∧ r.ty = sig.ty ∧
    r.Safe ∧ kindOK r.kind ∧ ∃ nm, NameDenotes index q.before.key sig.name nm

def RecordShape (q : RecordView H) : Prop :=
  match q.submittedSafe, q.submitted with
  | _, .mutualDefs _ .safe => False
  | false, _ => ∀ p ∈ q.rows, ¬ p.2.Safe
  | true, .axiomRow sig false => SingleRowShape index q sig (· = .axiomRow)
  | true, .definition d .safe => SingleRowShape index q d.sig (fun k => ∃ hints, k = .definition d.value hints)
  | true, .theoremRow sig _ => SingleRowShape index q sig (· = .opaqueRow)
  | true, .opaqueRow sig _ false => SingleRowShape index q sig (· = .opaqueRow)
  | true, .quotient sig kind => SingleRowShape index q sig (· = .quotient (quotTag kind)) ∧
      NameDenotes index q.before.key sig.name (quotName kind)
  | true, .block _ _ => ∀ p ∈ q.rows, p.2.Safe
  | true, _ => False

inductive CutWF : Cut H → Prop
  | fresh (e : Nat) : CutWF (.fresh e)
  | snoc {h : Cut H} {q : RecordView H} :
      CutWF h →
      ((h.snoc q).rows index).map (·.name) |>.Nodup →
      ((h.snoc q).rows index).map (·.occ) |>.Nodup →
      (q.placed index).length = q.rows.length →
      CellsLe q.before q.after →
      (∀ r ∈ h.rows index, CellsLe r.cells q.before) →
      RecordShape index q →
      CutWF (h.snoc q)
```

`quotTag` maps the four submitted kinds to the stored tags `"type"`, `"ctor"`, `"lift"`, `"ind"` and `quotName` to `` `Quot ``, `` `Quot.mk ``, `` `Quot.lift ``, `` `Quot.ind `` (E/Realizes.lean:156-160, 1570-1576). The fourth premise says every installed key denotes a name in the cells after the call. `r.params = sig.params` and `r.ty = sig.ty` are stronger than the signed `InstalledSigMatches` and true of the kernel: `Signature::into_decl` copies the three fields (`kernel/src/declaration.rs:167-189` at pin `55f09f3508`), so no tree comparison across cells is needed on the theory side. Of a safe block record this states only that its rows are safe; the inductive milestone states the rest of its shape.

### 1.4 The coupling

```lean
/-- The reserved facts the checker's soundness uses, stated on the tables, not on a spelling context. `B` is any `W.chk index h c`; `support`, `coord` and `indDecor` do not depend on `c`. -/
structure Reserved (W : TWorld) (B : BindingTable H W.E W.pre) : Prop where
  nat : ∀ occ, B.support `Nat = some occ →
    ∃ natT : Expr W.ζ 0 0, litC W.E B `Nat [] = some natT ∧
      ∀ k : Nat, ∃ t : Expr W.ζ 0 0, litN W.E B k = some t ∧ (W.E[.nil] ⊢ t : natT)
  zero : ∀ occ, B.support `Nat.zero = some occ → ∃ t : Expr W.ζ 0 0, litC W.E B `Nat.zero [] = some t
  succ : ∀ occ, B.support `Nat.succ = some occ → ∃ t : Expr W.ζ 0 0, litC W.E B `Nat.succ [] = some t
  bool : ∀ occ, B.support `Bool = some occ →
    ∃ boolT bt bf : Expr W.ζ 0 0, litC W.E B `Bool [] = some boolT ∧
      litC W.E B `Bool.true [] = some bt ∧ litC W.E B `Bool.false [] = some bf ∧
      (W.E[.nil] ⊢ bt : boolT) ∧ (W.E[.nil] ⊢ bf : boolT)
  eq : ∀ occ rc, B.support `Eq = some occ → B.coord occ = some rc →
    ∃ ηEq : Head W.ζ (.inductive Eq.sig), rc = .ind ηEq ⟨0, by decide⟩ ∧ (W.E.get ηEq).block = Eq.block

structure CutSem (h : Cut H) (W : TWorld) : Prop where
  /-- Every safe row reads, in the cells it was installed in, as the entry its placement is bound to. -/
  rows : ∀ (hE : EnvWF W.E) (r : PlacedRow H), r ∈ h.rows index → r.safeRecord = true →
    RowReads (W.logical index hE h r.cells [] .nil) r.row r.occ
  ctorKind : ∀ (r : PlacedRow H) {ι} (η : Head W.ζ (.inductive ι)) s c, r ∈ h.rows index →
    W.coord r.occ = some (.ctor η s c) → ∃ parent np nf, r.row.kind = .ctor parent np nf
  /-- A quotient role is bound only at the row of the primitive's name. -/
  quotName : ∀ (r : PlacedRow H) (η : Head W.ζ .quot), r ∈ h.rows index →
    (W.coord r.occ = some (.quotTy η) → r.name = `Quot) ∧
    (W.coord r.occ = some (.quotMk η) → r.name = `Quot.mk) ∧
    (W.coord r.occ = some (.quotLift η) → r.name = `Quot.lift) ∧
    (W.coord r.occ = some (.quotInd η) → r.name = `Quot.ind)
  quotOne : ∀ η₁ η₂ : Head W.ζ .quot, η₁ = η₂
  /-- The quotient entry was formed over the head the name `Eq` is bound to. -/
  quotEq : ∀ (ηQ : Head W.ζ .quot) (c : Cells H) occ (ηEq : Head W.ζ (.inductive Eq.sig)),
    (W.chk index h c).support `Eq = some occ → W.coord occ = some (.ind ηEq ⟨0, by decide⟩) →
    (W.E.get ηQ).eqHead = ηEq
  reserved : ∀ c : Cells H, Reserved W (W.chk index h c)
  propProj : PropProjMotiveOKStable W.E W.pre W.indDecor

/-- Every public role of a head is bound to an occurrence; the private seed block has no decoration. -/
def RolesBound (W : TWorld) : (sig : Sig) → Head W.ζ sig → Prop
  | .const kind nl, η => ∃ o, W.coord o = some (.const kind nl η)
  | .inductive ι, η =>
    if η.position = ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W.pre.sigs).position then
      W.indDecor η = none
    else
      (∃ d, W.indDecor η = some d) ∧ (∀ s : Fin ι.nsorts, ∃ o, W.coord o = some (.ind η s)) ∧
      (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)), ∃ o, W.coord o = some (.ctor η s c)) ∧
      (∀ s : ι.SortIdx, ∃ o, W.coord o = some (.recr η s))
  | .quot, η => ∃ o, W.coord o = some (.quotTy η)

/-- What is left of the signed `CatalogueEq` once tables are computed: the exact domain of `coord` and a bound occurrence for every public role. -/
structure CatOK (h : Cut H) (W : TWorld) : Prop where
  dom : ∀ o, (∃ rc, W.coord o = some rc) ↔ o ∈ h.safeOccs index
  roles : ∀ (sig : Sig) (η : Head W.ζ sig), RolesBound W sig η
```

The pure `RowReads` uses MO:720–812 for the common reading and typing, definition, quotient and recursor clauses and the metadata of former and constructor rows. Its former field-exchange clause and the single-constructor Prop clause are defined below. `RolesBound` is the last conjunct of the signed `CatalogueEq` (E/Realizes.lean:1754–1770) with the scope-indexed tables replaced by the world's own maps. The `reserved` clauses are those of `WorldAgreesC.reservedBuiltins` (MO:890-905) with `g.resolve sp = some n` and the row's safety replaced by `support sp = some occ`; the refinement recovers the original form from `spellingsAgree`. The `String.ofList` clause is not part of the coupling and has no replacement: it is deleted from `WorldAgreesC` (theory paper, section 6). `CutSem` constrains only worlds this theory builds; no theorem here takes an arbitrary realization as input.

### Constructor telescopes and projection motives

For a primary constructor c of former s at head η in E, write `np` for the parameter count, `k` for its field count, `P` for the block parameter telescope, `F` for its positional field telescope at `Level.param` and the parameter variables, `W` for `dec.srcFields (.inl s) c`, and `p` for its field permutation. All four telescope endpoints use the casts in E/Realizes.lean:444–509. Choose W from the written field-domain readings, in declaration order, at the shared parameters. For an auxiliary member the public telescope is the older container constructor's public telescope, specialized at the entry's levels and parameter readings. A constructor presented to the checker can have parameter domains convertible to the shared parameters. Its exact reading retains those written parameter domains.

`RowFieldExchange E η dec s c` is the following completed form of `TypedFieldExchange`. Take its body at E, η and `I := (E.get η).block`, with K equal to `.all` and `paramsCtx := I.params`. Set `pubCtx := P ++ W` and `posCtx := P ++ F`. The two substitutions fix parameters and send field variable `np + j` to `np + p.toLean j` and `np + p.toMeta j`, respectively. Keep the two context well-formedness judgments, the two substitution typings, their pointwise inverse equations, the per-field conversions in both contexts, the two result-index judgments and the IH order clauses of the cited definition. The former row carries `∀ c, RowFieldExchange E η dec s c` in the field following the nonrecursive metadata. Instantiating levels and applying a typed substitution for P specializes the exchanges. Thus, for example, the canonical constructor body at positional variables can be typed at the public variables by substitution, with the result index conversions when needed.

For a constructor row at placement o with stored type handle t, let `RawUses o f := ∃ b, PiBodyAt cells.node t (np + f) b ∧ ¬ NodesAvoids cells.node b 0`, using that row's installation cells. In the constructor clause for a level-zero member with a unique constructor and no indices, transport to the row's universe parameters along the recorded arity equality. For its chosen type reading `ty₀`, require a written parameter telescope Pw and terminal expression w with the following properties.

- `ty₀ = (Pw ++ W).pi w`. Each binder is the reading of the corresponding literal Π in the stored type under its preceding written binders. Pw is entrywise convertible to P in their common prefix contexts. The variables for accepted fields have the same indices through these context conversions. Both full contexts are well formed. In the written context w is type-equal to `.ind η s Level.param ps hi.elim`, with ps the parameter variables. The terminal spine contains the shared parameters only.
- For every written field f, `RawUses o f ↔ SrcFieldMentioned W f`. For each remaining written domain after f and the terminal type, choose the reading in the prefix restricted to its raw local variables and the transitive dependencies of their earlier annotations and let values, with the parameters retained. Use its weakening as that entry in the assembled reading. Thus if a whole tail avoids f its semantic representative also omits f, including at the hidden parameters of projections. Literal occurrences in the stored fields give mentions in the written readings by induction on `ExprDenotes` (ProjTypeRules.lean:85). A hidden parameter from the support closure can mention f only when a later written annotation contains a use. These two implications establish the displayed equivalence.
- For each g let S be its strict prefix support from the preceding clause. Retain the written-to-positional domain conversion in this smaller **written** context: over P and the written entries indexed by S, the chosen domain of g converts to its positional domain at the corresponding field variables. Weakening along inclusion recovers the two representatives of the exchange in the public context. Every ordinary variable mentioned by that positional domain belongs to S, precedes g in written order and satisfies `RawUses`. At introduction the producer separately types the clean ordinary domain, or the recursive field's base type, over the parameters and the **ordinary** members of S at their clean types, by the constructor-context collapse. These latter judgments establish the map-stable motive clause.

Define `PropProjMotiveOKStable E pre indDecor` on each decorated head. At a level-zero, index-free, single-constructor member and a field at written position g, use the motive and sort conclusion of FR:389–413 at its positional field. The hypothesis supplies `GenericProjOK` for every earlier written ordinary field j with `SrcFieldMentioned W j`, at that positional field's ordinary level instantiated at ls. Quantify over all well-formed target environments and seed-preserving `EnvMap`s as in FR:415–427, using the mapped decoration and the same permutation. The seed has no decorated head. To prove the new-head clause, map the restricted-support positional typings into the target first. In support order substitute each retained ordinary variable by its canonical projection of the major. Its type agrees with its motive because the typed substitution and the canonical motive formula agree on every variable the clean domain mentions. The support implication supplies the required earlier certificates. Apply this substitution to the mapped field typing. For a recursive field use its base type with its argument telescope and terminal target. This proves the motive at the existing ordinary field level or the required recursive sort. The signed `TelescopeProjOK` and the private `PropProjTelescopeOK` both use the same W in their earlier-field test.

## 2. Evidence supplied to each settlement arm

### 2.1 Evidence the refinement supplies

Every item quantifies over all coupled worlds at the predecessor cut, so the producer chooses no world and supplies no global typing. `h` is the predecessor cut and `q` the record.

```lean
/-- Evidence for a safe axiom, definition, theorem or opaque record: the submitted type, and the submitted body when there is one, read coherently before the call. -/
def ConstEvidence (h : Cut H) (q : RecordView H) (sig : SignatureView H) (val : Option H) (isThm : Bool) : Prop :=
  ∀ (W : TWorld) (hE : EnvWF W.E), CatOK index h W → CutSem index h W →
    ∃ (hnd : sig.params.Nodup) (A : Expr W.ζ sig.params.length 0) (u : Level sig.params.length),
      TypedRead W.E .all (W.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
        (fun _ => none) sig.ty A (.sort u) ∧
      ProjTeleOK W.E (W.chk index h q.before) q.before.node sig.ty A ∧
      (isThm = true → u = .zero) ∧
      ∀ v, val = some v → ∃ v' : Expr W.ζ sig.params.length 0,
        TypedRead W.E .all (W.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
          (fun _ => none) v v' A ∧
        ProjTeleOK W.E (W.chk index h q.before) q.before.node v v'

/-- The names a constant record may not take: the reserved inductive, constructor and quotient names. -/
def ConstNameOK (q : RecordView H) (sig : SignatureView H) : Prop :=
  ∀ nm, NameDenotes index q.before.key sig.name nm →
    nm ∉ [`Nat, `Nat.zero, `Nat.succ, `Bool, `Bool.true, `Bool.false, `Eq, `Quot, `Quot.mk, `Quot.lift, `Quot.ind]

/-- Evidence for a quotient record: its submitted type is, cell for cell, the canonical signature of its kind, over the record's own universe parameters and the names of the primitives it mentions; and the primitives it builds on are safe rows of the predecessor cut. No world is mentioned. -/
def QuotEvidence (h : Cut H) (q : RecordView H) (sig : SignatureView H) (kq : KQuotKind) : Prop :=
  (∃ quot mk eq u v z : H,
    RawAt index q.before sig.ty (quotSigRaw kq quot mk eq u v z) ∧
    q.before.level (index z) = some .zero ∧
    (match kq with
     | .lift => ∃ pu pv, sig.params = [pu, pv] ∧ pu ≠ pv ∧
         q.before.level (index u) = some (.param pu) ∧ q.before.level (index v) = some (.param pv)
     | _ => ∃ pu, sig.params = [pu] ∧ q.before.level (index u) = some (.param pu)) ∧
    (kq ≠ .type → NameDenotes index q.before.key quot `Quot) ∧
    (kq = .ind → NameDenotes index q.before.key mk `Quot.mk) ∧
    (kq = .lift → NameDenotes index q.before.key eq `Eq)) ∧
  (∃ r ∈ h.rows index, r.name = `Eq ∧ r.safeRecord = true) ∧
  (kq ≠ .type → ∃ r ∈ h.rows index, r.name = `Quot ∧ r.safeRecord = true ∧ r.row.kind = .quotient "type") ∧
  ((kq = .lift ∨ kq = .ind) →
    ∃ r ∈ h.rows index, r.name = `Quot.mk ∧ r.safeRecord = true ∧ r.row.kind = .quotient "ctor")

/-- Evidence for a successful query at settled cut `h`: the signed postcondition in every coupled world. -/
def QueryEvidence (h : Cut H) (obs : QueryView H) : Prop :=
  ∀ (W : TWorld) (hE : EnvWF W.E), CatOK index h W → CutSem index h W → QueryPostT index h W obs
```

`RawT H` is the fragment of the layered `RawTerm` with constructors `bound`, `sort`, `const`, `app`, `pi`, and `RawAt index c e r` says the cell tree at slot `e` is `r` (`RawTermDenotes`, `src/LeapRefinement/Terms/Arena.lean:483-520`, restricted to those constructors). `QuotEvidence` is what `quotient_package_entry_sound` proves of the run (`layered/Layered/Check/EntryPointsSoundness.lean:7520-7560`: the signature, the two level cells, the arity, the three prerequisite rows); the existing step lemmas take the conversion to the primitive's type as a caller premise (`hHeadTy`, `layered/Layered/Check/ParseSoundness.lean:2572-2576` and every caller up to `M1EntryStep.declareQuotType`), so that conversion is proved in the theory paper, section 4.5. `QueryView` collects the fields of the signed query observation under the views and `QueryPostT` is the signed `QueryPost` (E/Statement.lean:215-262) with `W.atScope scPre` and `W.atScope scPost` replaced by `W.pub index h obs.before` and `W.pub index h obs.after`. A flagged record needs no evidence beyond `RecordShape`.

### 2.2 The step relation and what an arm returns

The pure step relation is the signed `StepDeclCore` (E/Realizes.lean:1414-1643) with the following conjuncts removed, because the bridge adds them back from facts that are not about Metalean: the installed-row shape (`rows.rows = …`, `SafeDecl d`, `d.kind = …`, `InstalledSigMatches`, `ExprTreeEq`, `ExactFreshRows`, `rows.removed = []`), the `exactRoles` field in both generated and positional correspondence structures (recover it from the declaration’s own signed fresh-row receipt), the two `ScopeResolveEq` conjuncts (tables are computed), and the `NameKeyDenotes` of a quotient's submitted name (it is `RecordShape`).

```lean
def BindingsExtendT (W₀ W₁ : TWorld) (ext : W₀.E.as ⟶ W₁.E.as)
    (added : List (Placement × RoleCoord (ζ := W₁.ζ))) : Prop :=
  W₁.ζseed = W₀.ζseed ∧ HEq W₁.seedEnv W₀.seedEnv ∧
  HEq (Env.Prefix.trans W₀.aboveSeed ext) W₁.aboveSeed ∧
  (∀ o rc₀, W₀.coord o = some rc₀ → W₁.coord o = some (rc₀.map ext.sigs)) ∧
  (∀ o rc₁, W₁.coord o = some rc₁ →
    (∃ rc₀, W₀.coord o = some rc₀ ∧ rc₁ = rc₀.map ext.sigs) ∨ (o, rc₁) ∈ added) ∧
  (∀ p ∈ added, W₀.coord p.1 = none ∧ W₁.coord p.1 = some p.2) ∧
  (∀ {ι} (η : Head W₀.ζ (.inductive ι)) (d : IndBlockDecor W₀.E η),
    W₀.indDecor η = some d → W₁.indDecor (η.map ext.sigs) = some (d.map ext))

/-- The step of a safe constant record that binds one head of kind `kind` with entry `mk A v`. -/
def StepConst (h : Cut H) (q : RecordView H) (sig : SignatureView H) (val : Option H) (isThm : Bool)
    (kind : ConstKind) (W₀ W₁ : TWorld) : Prop :=
  ∃ (hnd : sig.params.Nodup) (A : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length)
    (entry : Entry W₀.ζ (.const kind sig.params.length)),
    TypedRead W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
      (fun _ => none) sig.ty A (.sort u) ∧
    (W₀.E[.nil] ⊢ A : .sort u) ∧ (isThm = true → u = .zero) ∧
    (match val with
     | none => kind = .axiom ∧ HEq entry (Entry.axiom A)
     | some v => ∃ v' : Expr W₀.ζ sig.params.length 0,
         TypedRead W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
           (fun _ => none) v v' A ∧ (W₀.E[.nil] ⊢ v' : A) ∧
         ((kind = .def ∧ HEq entry (Entry.def A v')) ∨ (kind = .opaque ∧ HEq entry (Entry.opaque A)))) ∧
    ∃ hζ : W₁.ζ = W₀.ζ.snoc (.const kind sig.params.length), HEq W₁.E (W₀.E.snoc entry) ∧
      ∃ ext : W₀.E.as ⟶ W₁.E.as,
        BindingsExtendT W₀ W₁ ext
          [(⟨q.epoch, q.eventIdx, 0⟩, .const kind sig.params.length (hζ ▸ Head.here))]

def StepFlagged (W₀ W₁ : TWorld) : Prop :=
  ∃ (_ : W₁.ζ = W₀.ζ) (_ : HEq W₁.E W₀.E) (ext : W₀.E.as ⟶ W₁.E.as),
    HEq (Env.Prefix.refl (E := W₀.E)) ext ∧ BindingsExtendT W₀ W₁ ext []
```

```lean
def StepQuotType (h : Cut H) (q : RecordView H) (sig : SignatureView H) (W₀ W₁ : TWorld) : Prop :=
  ∃ (hnd : sig.params.Nodup) (ηEq : Head W₀.ζ (.inductive Eq.sig)) (occEq : Placement)
    (A₀ : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length)
    (Hspec : HeadSpec (W₀.ζ.snoc .quot) sig.params.length),
    (W₀.pub index h q.before).support `Eq = some occEq ∧
    W₀.coord occEq = some (.ind ηEq ⟨0, by decide⟩) ∧ (W₀.E.get ηEq).block = Eq.block ∧
    TypedRead W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
      (fun _ => none) sig.ty A₀ (.sort u) ∧
    quotHeadSpec (W₀.E.snoc (.quot ηEq)) .here .type
      ((List.finRange sig.params.length).map Level.param) = some Hspec ∧
    ∃ hζ : W₁.ζ = W₀.ζ.snoc .quot, HEq W₁.E (W₀.E.snoc (.quot ηEq)) ∧
      ((W₀.E.snoc (.quot ηEq))[.nil] ⊢ A₀.map (Env.Prefix.step .refl).sigs ≡ Hspec.type typ) ∧
      ((W₀.E.snoc (.quot ηEq))[.nil] ⊢ A₀.map (Env.Prefix.step .refl).sigs : .sort u) ∧
      ∃ ext : W₀.E.as ⟶ W₁.E.as,
        BindingsExtendT W₀ W₁ ext [(⟨q.epoch, q.eventIdx, 0⟩, .quotTy (hζ ▸ Head.here))]

def quotRole (kq : KQuotKind) {ζ : Sigs} (η : Head ζ .quot) : RoleCoord (ζ := ζ) :=
  match kq with | .type => .quotTy η | .mk => .quotMk η | .lift => .quotLift η | .ind => .quotInd η

def StepQuotMember (h : Cut H) (q : RecordView H) (sig : SignatureView H) (kq : KQuotKind)
    (W₀ W₁ : TWorld) : Prop :=
  ∃ (hnd : sig.params.Nodup) (ηQ : Head W₀.ζ .quot) (occTy : Placement)
    (A : Expr W₀.ζ sig.params.length 0) (u : Level sig.params.length) (Hspec : HeadSpec W₀.ζ sig.params.length),
    (W₀.pub index h q.before).support `Quot = some occTy ∧ W₀.coord occTy = some (.quotTy ηQ) ∧
    (kq ≠ .mk → ∃ occMk, (W₀.pub index h q.before).support `Quot.mk = some occMk ∧
      W₀.coord occMk = some (.quotMk ηQ)) ∧
    quotHeadSpec W₀.E ηQ kq ((List.finRange sig.params.length).map Level.param) = some Hspec ∧
    TypedRead W₀.E .all (W₀.pub index h q.before) q.before.node q.before.level sig.params hnd .nil
      (fun _ => none) sig.ty A (.sort u) ∧
    (W₀.E[.nil] ⊢ A ≡ Hspec.type typ) ∧ W₁.ζ = W₀.ζ ∧ HEq W₁.E W₀.E ∧
    ∃ ext : W₀.E.as ⟶ W₁.E.as,
      BindingsExtendT W₀ W₁ ext [(⟨q.epoch, q.eventIdx, 0⟩, (quotRole kq ηQ).map ext.sigs)]
```

These are the two quotient arms of the signed text (E/Realizes.lean:1547-1602) under these removals. Milestone 1 owns the following pure definition of the signed inductive arm and all the pure correspondence predicates in it. Milestone 2 supplies evidence that a fresh block satisfies this definition. `StepT fullInd h q W₀ W₁` dispatches on `q.submittedSafe` and `q.submitted` exactly as the signed definition does, with `False` at a safe `mutualDefs`. `TDiagram H` is the signed `Diagram` over `Cut H` and `TWorld` with `Le`, `extend`, `extend_le`, `extend_self` (`src/LeapRefinement/Session/Diagram.lean:20-63`, copied). `RealizesT fullInd D h hh` is the signed recursion (E/Realizes.lean:1681-1686) with `FreshSeedEq` reduced to its first four conjuncts and `∀ o, W.coord o = none`, `∀ η, W.indDecor η = none`.

The pure copies of `FamilyStageTable`, `AuxDiscoverySpec`, `OrientedRuleRhs`, `SubmittedIndCorresp`, `GeneratedRecCorresp` and `PositionalIndCorresp` take the fields of the signed definitions of the same names in E/Realizes.lean in their existing order. Replace the single block argument by `(params : Nat) (types : List (SubmittedFormer H))`, and the final installation delta argument by `(installed : List (H × RowView H)) (after : Cells H)`. Read the parameter count and family vector directly from the first two arguments, and row lookups and post-call cells directly from the last two. Substitute `Cut`, `Placement`, `Cells`, the pure reading judgments and the typed discovery run displayed below for their signed counterparts. `SubmittedIndCorresp` takes the run as its last argument and passes it to `AuxDiscoverySpec`; `GeneratedRecCorresp` takes the head reading of its rules and the block's source presentation as its last two. Drop only the field `exactRoles` from the generated and positional structures. The other fields, including auxiliary discovery order, telescope order, rule body orientation, finite index bounds and positional rule typings, retain the signed quantifiers. The refinement paper gives both directions of these transports and the physical premise that restores `exactRoles`, for the fields the pure copies share with the signed definitions. For discovery, its ordering and the rule clause both sides are instances of the one typed run and source presentation displayed below, the end statement at `SessionHead` and its own `Occurrence`; their transport relates the cut, placement and captured-arena readings of the two instances and is owed.

```lean
noncomputable def StepBlock (fullInd : Bool) (h : Cut H) (q : RecordView H)
    (params : Nat) (types : List (SubmittedFormer H)) (W₀ W₁ : TWorld) : Prop :=
  let occ (i : Nat) : Placement := ⟨q.epoch, q.eventIdx, i⟩
  let count (ts : List (SubmittedFormer H)) := ts.foldl (fun k t => k + t.constructors.length) 0
  let m := types.length
  let total := count types
  ∃ (ι : IndSig) (I : Inductive W₀.ζ ι) (hζ : W₁.ζ = W₀.ζ.snoc (.inductive ι))
    (_ : HEq W₁.E (W₀.E.snoc (.inductive I)))
    (decor : IndBlockDecor (W₀.E.snoc (.inductive I)) .here) (ext : W₀.E.as ⟶ W₁.E.as),
    InductiveBlockWF W₀.E I ∧ HEq (Env.Prefix.step (E₁ := W₀.E) (entry := .inductive I) .refl) ext ∧
    let η : Head W₁.ζ (.inductive ι) := hζ ▸ Head.here
    let formers := (List.finRange ι.nsorts).map fun s => (occ s.val, RoleCoord.ind η s)
    let ctors := (List.finRange ι.nsorts).flatMap fun s =>
      (List.finRange (ι.nctors s)).map fun c => (occ (m + count (types.take s.val) + c.val), RoleCoord.ctor η s c)
    let primary := (List.finRange ι.nsorts).map fun s => (occ (m + total + s.val), RoleCoord.recr η (.inl s))
    let aux := (List.finRange ι.nnested).map fun a => (occ (m + total + m + a.val), RoleCoord.recr η (.inr a))
    BindingsExtendT W₀ W₁ ext (formers ++ ctors ++ primary ++ aux) ∧
    ∃ B : BindingTable H (W₀.E.snoc (.inductive I)) (Env.Prefix.trans W₀.pre (Env.Prefix.step .refl)),
      HEq (W₁.pub index (h.snoc q) q.after) B ∧ B.indDecor .here = some decor ∧
      (if fullInd then
        ∃ (w : DiscoveryAt SessionHead Placement) (pres : SourcePresentation SessionHead),
          SessionPresentation index h q.before params types w (memberArity ι) (memberFields ι) pres ∧
          SubmittedIndCorresp index h W₀.E (W₀.pub index h q.before) I decor q.epoch q.eventIdx
            params types q.before w ∧
          GeneratedRecCorresp index W₀.E I B decor params types q.before q.rows q.after
            (sessionHead index q.after) pres
       else PositionalIndCorresp index W₀.E I B decor params types q.before q.rows q.after)
```

The full arm binds one discovery run `w` and one source presentation `pres` of the block before the two correspondences. Submission's nested discovery is a statement about `w`, the presentation is computed from the expanded bodies `w.outss` of that same run, and the generated package is bound to that presentation, so the three share one catalogue, one seed queue and one registry. `PositionalIndCorresp` takes the installed decoration, at which it types each installed rule at the public redex.

```lean
inductive SessionHead where
  | name (n : Lean.Name)
  | priv (a : Nat)

structure DiscoveryAt (Hd Pl : Type) where
  primary : List Hd
  containers : Hd → Option (ContainerAt Hd Pl)
  seeds : List (List (DExpr Hd))
  registry : List (AuxEntryAt Hd Pl)
  outss : List (List (DExpr Hd))

def sessionHead (C : Cells H) (slot : H) (hd : SessionHead) : Prop :=
  ∃ n, NameDenotes index C.key slot n ∧ hd = .name n

def AuxDiscoverySpec … (w : DiscoveryAt SessionHead Placement) : Prop :=
  AuxDiscoveryAt index E₀ B₀ I B_F (fun i => ⟨epoch, eventIdx, i⟩) params types before ps hnl w
    (sessionHdAt index h) (sessionHead index before) (fun _ _ => sessionHead index before) SessionHead.priv
    sessionLitSupport (rowsAt index h) (sessionRowKey index h) (fun r => sessionHead index r.cells)
```

A declaration head of the session is a structural name or the private family of an allocation ordinal of the block, so a public predecessor whose name looks like a private one is a different head. `DExpr Hd` is the decoded tree with heads in `Hd` at constants and projection owners, raw universe trees and literals. `ContainerAt`, `AuxKeyAt` and `AuxEntryAt` are the predecessor container, the registry key and the registry entry over the head type `Hd` and the placement type `Pl`: a key is the container's placement and sort, its raw levels and its abstracted parameter trees. The session takes `Pl := Placement`; the end statement takes the same run at its own occurrences. `AuxDiscoveryAt` is the discovery predicate of the [inductive interface](inductive-interface.md) over any head type and per-site readings: the primary heads, `ContainerCatalogueAt` for `w.containers`, each submitted constructor body below the parameters decoded into `w.seeds`, the run `ReplaceQueueAt` from `[]` and `w.seeds` to `w.outss` and `w.registry` with the nested level copy, and for each auxiliary sort its container coordinate, sort, levels and parameter trees read at the stage table. The session's readings are the ones displayed: a head resolves by its structural name among the named rows of the cut (`sessionHdAt`, and a private head resolves to no predecessor), every tree is decoded by structural names in its own cells, the `k`-th constructor key of an older former resolves by its name at that former's row (`sessionRowKey`, which takes the ordinal `k` and ignores it; a module reads the key as that row's `k`-th constructor operand), a primary family head stands at its role placement of the record, and the guard reads a literal as mentioning the structural names of its supporting spellings (`sessionLitSupport`, the three names of a natural-number literal and the ten of a string literal). `GeneratedRecCorresp` requires for each rule that the presentation's IH count is the rule's and that its IH targets are the rule's in public order. Where the module and theory plans say `PriorContainerSpec`, `AuxSpecKey`, `DiscoverAuxEntry`, `PriorContainerCatalogue`, `DiscoverExprStep`, `DiscoverCtorsStep`, `DiscoverQueueRun` and `RawExprReadsIn`, they mean `ContainerAt`, `AuxKeyAt`, `AuxEntryAt`, `ContainerCatalogueAt`, `ReplaceBodyAt`, `ReplaceCtorsAt`, `ReplaceQueueAt` and `DExprReadsIn`. In a session these are taken at `SessionHead` and the readings above. In a module they are taken at resolved occurrences and block-private role labels, with each operand read at its own capture and stage and the guard's literal observation taken from the slot the guard actually looked up. The end statement's definitions in E/Realizes.lean keep their names and take this same run at `SessionHead` and `Occurrence`: `AuxDiscoverySpec` runs `ReplaceQueueAt` from `[]` with `SessionHead.priv` and `sessionLitSupport`, a head resolves among the named rows of the cut (`sessionHdAtCut`), every tree is decoded in its captured arenas (`SessionTreeAt`), and `PriorContainerCatalogue`, `EndHeadTests` and `EndPresentation` are the catalogue, the head tests and the source presentation at those readings. The transport between the two instances relates their cut, placement and captured-arena readings and is not claimed here. The definitions of the presentation, the rule clause bound to it and the positional rule typing are in the inductive interface, "Statement amendments".

```lean
/-- The signed `AxiomLedger` over theory worlds. `Cut.safeAxioms` lists, for every row of kind `axiomRow` of a safe record, its placement, the predecessor cut it was introduced at, the row and its cells. -/
def LedgerT (D : TDiagram H) (h : Cut H) (hh : D.inDom h) : Prop :=
  let W := D.world h hh
  (∀ a ∈ h.safeAxioms index, ∃ (hhI : D.inDom a.intro)
      (preI : (D.world a.intro hhI).E.as ⟶ W.E.as) (η : Head W.ζ (.const .axiom a.row.params.length))
      (hnd : a.row.params.Nodup) (A₀ : Expr (D.world a.intro hhI).ζ a.row.params.length 0),
      W.coord a.occ = some (.const .axiom a.row.params.length η) ∧
      ExprDenotes (D.world a.intro hhI).E .all ((D.world a.intro hhI).pub index a.intro a.cells)
        a.cells.node a.cells.level a.row.params hnd .nil (fun _ => none) a.row.ty A₀ ∧
      (W.E.get η).constType = A₀.map preI.sigs) ∧
  (∀ (nl : Nat) (η : Head W.ζ (.const .axiom nl)),
    ∃ a ∈ h.safeAxioms index, a.row.params.length = nl ∧ W.coord a.occ = some (.const .axiom nl η))

def CutOKT (fullInd : Bool) (D : TDiagram H) (h : Cut H) (hh : D.inDom h) : Prop :=
  RealizesT index fullInd D h hh ∧ EnvWF (D.world h hh).E ∧ CatOK index h (D.world h hh) ∧ LedgerT index D h hh

/-- What every arm proves: the next cut is realized, catalogued, ledgered and coupled. -/
def ArmGoal (fullInd : Bool) (D : TDiagram H) (h : Cut H) (q : RecordView H) (hh : D.inDom h) : Prop :=
  ∃ W₁ : TWorld,
    CutOKT index fullInd (D.extend (h.snoc q) W₁ hh) (h.snoc q) (D.extend_self _ _ _) ∧
    CutSem index (h.snoc q) W₁

/-- What the inductive milestone delivers for a safe block record `q` after cut `h`: the arm itself, for every coupled diagram that does not yet hold the new cut. -/
def BlockArm (fullInd : Bool) (h : Cut H) (q : RecordView H) : Prop :=
  ∀ (D : TDiagram H) (hh : D.inDom h),
    (∀ h' hh', CutOKT index fullInd D h' hh') → (∀ h' hh', CutSem index h' (D.world h' hh')) →
    ¬ D.inDom (h.snoc q) → ArmGoal index fullInd D h q hh
```

`BlockArm` quantifies over every coupled diagram, so its producer chooses no world. How the inductive milestone splits it into its own evidence and theory is that milestone's interface; this milestone needs nothing finer. It must also establish the `Reserved` clauses when a reserved block settles, which `ArmGoal`'s `CutSem` conjunct already demands.

## 3. Definitions written out

The statements above name these definitions; they are fixed here.

```lean
/-- The fragment of cell trees the canonical quotient signatures use. -/
inductive RawT (H : Type) where
  | bound (i : Nat)
  | sort (l : H)
  | const (n : H) (us : List H)
  | app (f a : RawT H)
  | pi (a b : RawT H)

/-- The cell tree at slot `e` of `c` is `r`. -/
inductive RawAt (c : Cells H) : H → RawT H → Prop where
  | bound {e i} : c.node (index e) = some (.bound i) → RawAt c e (.bound i)
  | sort {e l} : c.node (index e) = some (.sort l) → RawAt c e (.sort l)
  | const {e n us} : c.node (index e) = some (.const n us) → RawAt c e (.const n us)
  | app {e f a rf ra} : c.node (index e) = some (.app f a) → RawAt c f rf → RawAt c a ra →
      RawAt c e (.app rf ra)
  | pi {e a b ra rb} : c.node (index e) = some (.pi a b) → RawAt c a ra → RawAt c b rb →
      RawAt c e (.pi ra rb)

/-- `α → α → Prop` below `α`; `z` is the zero level's slot. -/
def quotRelRaw (z : H) : RawT H := .pi (.bound 0) (.pi (.bound 1) (.sort z))

def quotSigRaw (kind : KQuotKind) (quot mk eq u v z : H) : RawT H :=
  let Q (a r : RawT H) : RawT H := .app (.app (.const quot [u]) a) r
  match kind with
  | .type => .pi (.sort u) (.pi (quotRelRaw z) (.sort u))
  | .mk => .pi (.sort u) (.pi (quotRelRaw z) (.pi (.bound 1) (Q (.bound 2) (.bound 1))))
  | .lift =>
    .pi (.sort u) (.pi (quotRelRaw z) (.pi (.sort v) (.pi (.pi (.bound 2) (.bound 1))
      (.pi (.pi (.bound 3) (.pi (.bound 4) (.pi (.app (.app (.bound 4) (.bound 1)) (.bound 0))
        (.app (.app (.app (.const eq [v]) (.bound 4)) (.app (.bound 3) (.bound 2)))
          (.app (.bound 3) (.bound 1))))))
        (.pi (Q (.bound 4) (.bound 3)) (.bound 3))))))
  | .ind =>
    .pi (.sort u) (.pi (quotRelRaw z) (.pi (.pi (Q (.bound 1) (.bound 0)) (.sort z))
      (.pi (.pi (.bound 2) (.app (.bound 1)
          (.app (.app (.app (.const mk [u]) (.bound 3)) (.bound 2)) (.bound 0))))
        (.pi (Q (.bound 3) (.bound 2)) (.app (.bound 2) (.bound 0))))))
```

These are `quotRelRaw`, `quotTypeRaw`, `quotCtorRaw`, `quotLiftRaw`, `quotIndRaw` of `layered/Layered/Check/Quotient.lean:19-44`, constructor for constructor, with the literal level slot `0#u32` replaced by `z`.

```lean
/-- The signed `Diagram` over pure cuts and worlds. -/
structure TDiagram (H : Type) where
  inDom : Cut H → Prop
  closed : ∀ h, inDom h → match h with | .fresh _ => True | .snoc h' _ => inDom h'
  world : (h : Cut H) → inDom h → TWorld

def quotKind : Metalean.Export.QuotKind → KQuotKind
  | .type => .type
  | .ctor => .mk
  | .lift => .lift
  | .ind => .ind

/-- The step of one record, by kind, as the signed definition dispatches. -/
def StepT (fullInd : Bool) (h : Cut H) (q : RecordView H) (W₀ W₁ : TWorld) : Prop :=
  match q.submittedSafe, q.submitted with
  | _, .mutualDefs _ .safe => False
  | false, _ => StepFlagged W₀ W₁
  | true, .axiomRow sig false => StepConst index h q sig none false .axiom W₀ W₁
  | true, .definition d .safe => StepConst index h q d.sig (some d.value) false .def W₀ W₁
  | true, .theoremRow sig v => StepConst index h q sig (some v) true .opaque W₀ W₁
  | true, .opaqueRow sig v false => StepConst index h q sig (some v) false .opaque W₀ W₁
  | true, .quotient sig .type => StepQuotType index h q sig W₀ W₁
  | true, .quotient sig k => StepQuotMember index h q sig (quotKind k) W₀ W₁
  | true, .block params types => StepBlock index fullInd h q params types W₀ W₁
  | true, _ => False

def RealizesT (fullInd : Bool) (D : TDiagram H) : (h : Cut H) → D.inDom h → Prop
  | .fresh _, hh =>
    let W := D.world _ hh
    W.ζseed = punitSigs ∧ W.ζ = punitSigs ∧ HEq W.seedEnv punitEnv ∧ HEq W.E punitEnv ∧
      (∀ o, W.coord o = none) ∧ ∀ {ι} (η : Head W.ζ (.inductive ι)), W.indDecor η = none
  | .snoc h q, hh =>
    have hh' : D.inDom h := D.closed (.snoc h q) hh
    RealizesT fullInd D h hh' ∧ StepT index fullInd h q (D.world h hh') (D.world (.snoc h q) hh)
```

The type receipt uses `QuotEvidence … .type` and dispatches to `StepQuotType`. Each member receipt uses the corresponding `quotKind` and dispatches to `StepQuotMember`. Milestone 1 proves the bridge for `StepBlock` as defined in section 2. Milestone 2 proves `BlockArm` against it. Both dispatches refuse a fresh safe mutual before inspecting the safety flag. A successful identical duplicate appends no record. `Le`, `extend`, `extend_le`, `extend_self` on `TDiagram` are those of `src/LeapRefinement/Session/Diagram.lean:20-63`.

`QueryView H` has the fields of the signed query observation: `kind : QueryKind`, `params : List H`, `arg1 : H`, `arg2 : Option H`, `n : Nat`, `result` (an expression slot or a flag), `before after : Cells H`. `QueryPostT index h W obs` is the body of the signed `QueryPost` (E/Statement.lean:215-262) under exactly these substitutions: `BPre := W.pub index h obs.before`, `BPost := W.pub index h obs.after`, `preArenas.nodes`, `preArenas.levels` become `obs.before.node`, `obs.before.level` and the `postArenas` ones `obs.after.node`, `obs.after.level`; `SafeScopedExpr`, `PeelTeleDenotes`, `ReturnedDomainsMatch`, `peelWrittenBinders`, `peelWrittenPis`, `peelWrittenLams` are their pure counterparts under the views (E/Statement.lean:69-212).

## Literal checking at the refinement boundary

The proof source at `835d327e5a` requires a property of stages with a safe zero-universe definition named `String.ofList`. In `layered/Layered/Nbe/Motives.lean:906–910`, any denotation of this name entails a denotation of `String` and a function type with that codomain. A fresh input admits the ordinary closed definition `String.ofList : Sort 1 := Sort 0` before any declaration of `String`. The name prefix is interned, but has no declaration row. The former name has a coordinate and denotes the definition head; the latter has no placement in the catalogue. The two support equations therefore give a direct contradiction to that invariant.

At Rust `55f09f3508`, `kernel/src/builtins.rs:68–74` passes unreserved declarations, and `kernel/src/parse.rs:1361–1369` queues this ordinary safe definition. The source test at `kernel/src/parse/query.rs:141–157` checks the same type and body under an ordinary name. The relevant zero-argument denotation and support composition are in `src/LeapRefinement/EndStatement/Syntax.lean:487–492,518–521`. At the engine boundary both successful string typing judgments require `W.StringTypeSchema e`. A successful canonical-package test and the concrete value’s string node supply it. The physical query guard runs before the first checker attempt. The constructor-form reduction of a string still uses the expansion machinery. The engine proof below the bridge derives the literal’s type from the ten schema rows, with the four remaining reserved-builtin clauses. The false fifth clause is removed. Ordinary declarations may use either name before the canonical package exists.
