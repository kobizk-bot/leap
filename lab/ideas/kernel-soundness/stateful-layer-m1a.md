# Stateful layer: milestone 1a, the model

This file is the paper plan of milestone 1a of the [stateful layer plan](stateful-layer-plan.md): the Lean text of the model `K`, of what a declaration installs (`RowsOf`), of what the kernel establishes before it accepts (`Checks`), of the model's steps (`Step`) and of its soundness (`Sound`). The model's checks are typing judgments; it has no evaluator. It does not depend on which end statement is chosen: it ends at a theorem about `K` alone.

Lean line references are to the revision `4a07cef17c`: `M/` is `kernel/verification/metalean/Metalean/`, `E/` is `kernel/verification/refinement/src/LeapRefinement/EndStatement/`, `T/` is `kernel/verification/refinement/theory/SessionTheory/`. Rust references are to `kernel/src` at `fd7185ea7f` and are evidence for what the model must say. No theorem here takes a hypothesis about the kernel's runs.

This milestone is proved in Lean ([stateful-layer-plan.md](stateful-layer-plan.md) §4). The Lean text below is the plan the proof followed; where the two differ, the Lean stands. Scope of the text: sections 1 to 5, and `RowsOf`, `CheckEv` and the extension lemma for every kind.

## 1. Syntax

Names are structural names. Terms are trees; a tree has no handle and no sharing. A universe parameter is a name.

```lean
namespace Model
abbrev Name := Lean.Name

inductive ULevel
  | zero | succ (l : ULevel) | max (a b : ULevel) | imax (a b : ULevel) | param (n : Name)

/-- The kernel's `expr_ast::Node` (`expr_ast.rs`) as a tree. `free` occurs only in a query. -/
inductive Term
  | bound (i : Nat) | free (i : Nat)
  | sort (l : ULevel) | const (n : Name) (us : List ULevel)
  | app (f a : Term) | lam (dom body : Term) | pi (dom body : Term) | letE (ty val body : Term)
  | proj (owner : Name) (idx : Nat) (subject : Term)
  | natLit (k : Nat) | strLit (s : String)

inductive Hints | opaque | abbrev | regular (height : Nat)          -- `env.rs:14-18`
structure Rule where ctor : Name; nfields : Nat; rhs : Term         -- `env.rs:8-12`
inductive QuotKind | type | ctor | lift | ind                       -- `declaration.rs:44-49`

/-- What a row of each kind holds: the kernel's `env::Kind` (`env.rs:20-55`). -/
inductive Kind
  | axiom
  | definition (value : Term) (hints : Hints)
  | opaque
  | former (params indices : Nat) (ctors : List Name) (recursive reflexive : Bool) (nested : Nat)
      (all : List Name) (result index : ULevel)
  | ctor (induct : Name) (params fields : Nat)
  | recursor (params indices motives minors : Nat) (rules : List Rule) (k : Bool) (induct : Name)
  | quotient (q : QuotKind) (family eqName : Name)

/-- One installed row: the kernel's `env::Decl` (`env.rs:85-93`) without its identity field. -/
structure Row where
  name : Name
  params : List Name
  type : Term
  kind : Kind
  unsafeFlag : Bool
  partialFlag : Bool

/-- A declaration as the caller submits it: `declaration::Declaration` (`declaration.rs:28-134`). -/
structure Signature where name : Name; params : List Name; type : Term
inductive Safety | safe | unsafe | partial
structure CtorDecl where sig : Signature; fields : Nat; unsafeFlag : Bool
structure IndDecl where sig : Signature; indices : Nat; ctors : List CtorDecl; unsafeFlag : Bool
structure MutualDef where sig : Signature; value : Term; hints : Hints
inductive Decl
  | axiom (sig : Signature) (unsafeFlag : Bool)
  | definition (sig : Signature) (value : Term) (hints : Hints) (safety : Safety)
  | theorem (sig : Signature) (value : Term)
  | opaque (sig : Signature) (value : Term) (unsafeFlag : Bool)
  | inductive (params : Nat) (types : List IndDecl)
  | quotient (sig : Signature) (kind : QuotKind)
  | mutualDefs (defs : List MutualDef) (safety : Safety)
```

## 2. State

```lean
/-- One accepted declaration, the rows it installed, and whether its checks are established. -/
structure Entry where
  decl : Decl
  rows : List Row
  checked : Bool
  spelled : List Name       -- the spelling seeds of the dependency cone (section 5)

structure K where
  entries : List Entry      -- in the order accepted
  marks : List Nat          -- open checkpoints, innermost first: lengths of `entries`
  failed : Bool             -- set by a refused declare or flush, cleared only by rollback

def K.init : K := ⟨[], [], false⟩

/-- The rows that belong to the logical environment: the safe ones. A flagged row is installed and
seen by duplicate tests and by flagged declarations, and denotes nothing. -/
def logical (es : List Entry) : List Row :=
  (es.flatMap (·.rows)).filter (fun r => !r.unsafeFlag && !r.partialFlag)

def checkedPrefix (es : List Entry) : List Entry := es.takeWhile (·.checked)
```

## 3. Reading a tree in an environment

A reading turns a tree into an expression of a calculus environment. It is `ExprDenotes` of the end statement (`E/Syntax.lean:152-218`) with the captured cells replaced by the tree itself and the table keyed by names. The role coordinates and the block decoration are the existing ones (`RoleCoord`, `IndBlockDecor`, `T/Heads.lean:25-52`), which speak of the environment only.

```lean
/-- Which head and role each row name has, and each inductive head's public decoration. -/
structure Roles {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) where
  coord : Name → Option (RoleCoord (ζ := ζ))
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  coordInj : ∀ n₁ n₂ rc, coord n₁ = some rc → coord n₂ = some rc → n₁ = n₂
  seedPriv : ∀ n rc, coord n = some rc →
    rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position

/-- `denoteCoord` (`E/Syntax.lean:75-101`) with the decoration read from `ρ`. -/
noncomputable def Roles.denote (ρ : Roles E pre) {ℓ} (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) :
    Option (Expr ζ ℓ 0)

/-- The head term of the row named `n` at levels `us`. -/
noncomputable def Roles.head (ρ : Roles E pre) {ℓ} (n : Name) (us : List (Level ℓ)) : Option (Expr ζ ℓ 0) :=
  ρ.coord n >>= fun rc => ρ.denote rc us

/-- `litN`, `litS` (`E/Syntax.lean:112-140`) with `B.support k >>= B.coord` replaced by `ρ.coord k`:
a literal is read through the rows named `Nat.zero`, `Nat.succ`, `List.nil`, `List.cons`, `Char`,
`Char.ofNat`, `String.ofList`. -/
noncomputable def Roles.litN (ρ : Roles E pre) {ℓ} : Nat → Option (Expr ζ ℓ 0)
noncomputable def Roles.litS (ρ : Roles E pre) {ℓ} : String → Option (Expr ζ ℓ 0)

/-- A level tree over the ordered parameters `ps` is the level `u`. -/
inductive ULevel.Denotes (ps : List Name) : ULevel → Level ps.length → Prop
  | zero : Denotes ps .zero .zero
  | succ : Denotes ps l u → Denotes ps (.succ l) (.succ u)
  | max : Denotes ps a u → Denotes ps b v → Denotes ps (.max a b) (.max u v)
  | imax : Denotes ps a u → Denotes ps b v → Denotes ps (.imax a b) (.imax u v)
  | param (i : Fin ps.length) : Denotes ps (.param ps[i]) (.param i)

/-- The tree `t` reads as `e`, under universe parameters `ps`, the local telescope `Ξ`, and the
query's free-variable map `φ` (empty for a declaration), at the rule set `R`. -/
inductive Reads (E : Env ζ) (R : HeadRuleSet ζ) (ρ : Roles E pre) (ps : List Name) (hnd : ps.Nodup) :
    {n m : Nat} → LocalTele ζ ps.length n m → (Nat → Option (Var n)) → Term → Expr ζ ps.length n → Prop
  | bound (h : i < n) : Reads E R ρ ps hnd Ξ φ (.bound i) (.var ⟨n - 1 - i, by omega⟩)
  | free : φ i = some v → Reads E R ρ ps hnd Ξ φ (.free i) (.var v)
  | sort : ULevel.Denotes ps l u → Reads E R ρ ps hnd Ξ φ (.sort l) (.sort u)
  | const : List.Forall₂ (ULevel.Denotes ps) us ls → ρ.head c ls = some t →
      Reads E R ρ ps hnd Ξ φ (.const c us) t.wkClosed
  | app : Reads E R ρ ps hnd Ξ φ f f' → Reads E R ρ ps hnd Ξ φ a a' →
      Reads E R ρ ps hnd Ξ φ (.app f a) (.app f' a')
  | lam : Reads E R ρ ps hnd Ξ φ d d' → Reads E R ρ ps hnd (Ξ.snocVar d') (liftFree φ) b b' →
      Reads E R ρ ps hnd Ξ φ (.lam d b) (.lam d' b')
  | pi : Reads E R ρ ps hnd Ξ φ d d' → Reads E R ρ ps hnd (Ξ.snocVar d') (liftFree φ) b b' →
      Reads E R ρ ps hnd Ξ φ (.pi d b) (.forallE d' b')
  | letE : Reads E R ρ ps hnd Ξ φ ty ty' → Reads E R ρ ps hnd Ξ φ v v' →
      Reads E R ρ ps hnd (Ξ.snocLet ty' v') (liftFree φ) b b' →
      Reads E R ρ ps hnd Ξ φ (.letE ty v b) (.letE ty' v' b')
  | natLit : ρ.litN k = some t → Reads E R ρ ps hnd Ξ φ (.natLit k) t.wkClosed
  | strLit : ρ.litS s = some t → Reads E R ρ ps hnd Ξ φ (.strLit s) t.wkClosed
  | proj : -- the `proj` constructor of `ExprDenotes` (`E/Syntax.lean:201-218`) verbatim, with
           -- `B.resolve owner = some occ → B.coord occ = some (.ind η sSort)` replaced by
           -- `ρ.coord owner = some (.ind η sSort)` and `B.indDecor` by `ρ.indDecor`
      Reads E R ρ ps hnd Ξ φ (.proj owner idx s)
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s')

/-- `TypedRead` (`E/Syntax.lean:223-232`) on `Reads`: `t` reads as `r`, `r` has type `T`, and every
other reading of `t` is convertible to `r` at `T`. -/
def TypedReads (E : Env ζ) (R : HeadRuleSet ζ) (ρ : Roles E pre) (ps : List Name) (hnd : ps.Nodup)
    {n m} (Ξ : LocalTele ζ ps.length n m) (φ : Nat → Option (Var n))
    (t : Term) (r : Expr ζ ps.length n) (T : Expr ζ ps.length m) : Prop
```

**Spelling resolution.** A kernel job captures the resolution of the 25 slots of `synthetic::SPELLINGS` before inserting its row. Each successful resolution names an earlier declaration at the exact spelling. The model uses structural names, with at most one row per name (§6.3). The simulation connects the captured handles to these names and proves that the check can use the rows in the model's cone.

## 4. What it means for rows to denote an environment

```lean
/-- A well-formed environment that the rows denote, with model support at every entry. -/
structure Pred where
  ζ : Sigs
  E : Env ζ
  pre : Env.Prefix punitEnv E
  wf : EnvWF E
  rows : List Row
  ρ : Roles E pre.hom
  denotes : RowsDenote E ρ rows
  supported : Env.Prefix.ForallEnv (fun E e => e.SetSupported E) pre    -- `M/SetSemantics/Consistency/Extension.lean:67-76`
```

`RowsDenote E ρ rows` is the conjunction of the following clauses. Each is an existing clause of the session theory's cut semantics with a row's cells replaced by its trees; the Lean text is the cited definition with `ExprDenotes index L.E K tbl nodes levels` replaced by `Reads E K ρ` and `tbl.resolve n = some occ ∧ L.B.coord occ = some rc` by `ρ.coord n = some rc`.

| Clause | Statement | Source |
|---|---|---|
| `nodup` | `(rows.map (·.name)).Nodup` | new; the kernel's duplicate test |
| `safe` | every row has both flags false | new; `logical` filters |
| `dom` | `ρ.coord n` is defined exactly for the names of `rows` | `CatOK.dom`, `T/Interface.lean` |
| `bound` | every public role of every head other than the seed is the role of a row, and every such inductive head has a decoration | `RolesBound`, `T/Interface.lean` |
| `reads` | for each row `r`, `RowReadsT E ρ r`: its type has a typed reading at `.all`, its head term is typed at that reading, and by kind: a definition's value reads and is typed and convertible to the head term; a former, a constructor and a recursor are bound to the roles of one inductive head with the counts, the field exchanges, the level reading and, for each rule, the typed right-hand side and the computation equation; a quotient member is bound to its role | `RowReadsWith`, `T/Rows.lean:240-406` |
| `ctorKind`, `quotName`, `quotOne`, `quotEq`, `canonicalEq`, `reserved`, `propProj` | as in `CutSem` (`T/Interface.lean:39-62`), with `reserved` extended to all seven reserved inductives (adding `iff` and `nonempty`) plus `quot`/`quotMk` (binding `` `Quot `` to `.quotTy ηQ` and `` `Quot.mk `` to `.quotMk ηQ` of the same `ηQ`), `canonicalEq` stating that any row `rEq ∈ rows` satisfying `HasCanonicalEqAt rEq.name rows` has an inductive head `ηEq : Head ζ (.inductive Eq.sig)` with `(E.get ηEq).block = Eq.block` (subsuming `reserved.eq` at `Eq`), and `quotName`/`quotOne`/`quotEq` in family form (§6.4): each `.quotient .type fam eqName` row bound to `.quotTy ηQ` has its equality name bound to the equality head that quotient entry records, `ρ.coord eqName = some (.ind (E.get ηQ).eqHead ⟨0, _⟩)` (`theory/Model/Pred.lean:310-313` at `kernel-metatheory` `3ae6d6ce1e`; the field asserts the binding, it does not presuppose one), each `.ctor`/`.lift`/`.ind` row binds its name to the corresponding role of its family's `ηQ`, and each `ηQ` has at most one member of each kind | `CutSem`, `T/Interface.lean:39-62` |
| `axioms` | every axiom head `η : Head ζ (.const .axiom ℓ)` of `E` above the seed is the role of a row `r ∈ rows` of kind `axiom`, together with `r.params.Nodup`, `hlen : r.params.length = ℓ`, and a syntactic reading witness `Reads E .all ρ r.params hnd .nil (fun _ => none) r.type (hlen.symm ▸ (E.get η).constType)` | the ledger, T14 (strengthened for §7) |

`reserved` gives, for rows named `Nat.zero`, `Nat.succ`, `Bool`, `Bool.true`, `Bool.false`, `Eq`, `Iff`, `Nonempty`, the typed heads and canonical blocks that milestone 1b's `reserved_nat_typed`, the quotient step, and section 7's axiom validity lemmas (`propext_valid`, `classicalChoice_valid`, `quotSound_valid`, `M/SetSemantics/Consistency/Axioms.lean:55, 95, 122`) use.

## 5. Steps, the invariant, and soundness

```lean
/-- The names the kernel resolves by spelling: `synthetic::SPELLINGS` (`synthetic.rs:29-33`), 25 names. -/
def spelledNames : List Name
/-- The names an artifact may not relocate: `builtins::fixed_artifact_name` (`builtins.rs:55-60`): the 19
reserved shapes and 4 quotient names of 6.5, the 10 literal-support names (`term.rs:70-74`),
`eagerReduce` and the native operations (`nbe.rs:1294-1296`). -/
def fixedNames : List Name

/-- The names a row refers to: the constants and projection owners of its type and of the terms of its
kind (a definition's value, a recursor's rule right-hand sides), and the names its kind lists
(constructors, `all`, `induct`, rule constructors, `family`, `eqName`). -/
def Row.refs (r : Row) : List Name
/-- The rows `d` depends on, when its check resolved the spelled names `spelled`: the least sublist
of `logical before` that contains every row named in `d.mentions`, in `spelled` or in
`rs.flatMap Row.refs`, and with a row every row it refers to and every row of its inductive block. -/
def cone (spelled : List Name) (before : List Entry) (d : Decl) (rs : List Row) : List Row

/-- An injective renaming of constant names that fixes `fixedNames`. Universe parameter names are
not renamed. -/
structure Renaming where
  f : Name → Name
  inj : Function.Injective f
  fixed : ∀ n ∈ fixedNames, f n = n
def Renaming.id : Renaming
def Term.rename (ν : Renaming) : Term → Term      -- `const` names and `proj` owners
def Row.rename (ν : Renaming) : Row → Row         -- its name, its type, and every name and term of its kind
def Decl.rename (ν : Renaming) : Decl → Decl      -- every signature name, type and value

/-- `ν` sends each recursor row of `rs` to the recursor name generated from its image: the rows of
kind `recursor` are the generated ones, named `T.rec` and `T₀.rec_k` (6.3). -/
def RecStable (ν : Renaming) (rs : List Row) : Prop :=
  ∀ r ∈ rs, (∃ p i m mi rules k T, r.kind = .recursor p i m mi rules k T) →
    ∀ base s, r.name = .str base s → ν.f r.name = .str (ν.f base) s

/-- `P` holds the rows `C` under `ν`. -/
def Hosts (P : Pred) (ν : Renaming) (C : List Row) : Prop := ∀ r ∈ C, r.rename ν ∈ P.rows

/-- What the kernel establishes before it accepts `d` with rows `rs` after the entries `before`:
the evidence of its checks, in every well-formed environment that holds the rows `d` depends on,
under any renaming of them. -/
def Checks (spelled : List Name) (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  ∀ (P : Pred) (ν : Renaming), Hosts P ν (cone spelled before d rs) → RecStable ν rs →
    Nonempty (CheckEv P (d.rename ν) (rs.map (·.rename ν)))

inductive Call
  | declare (d : Decl) | flush | query (q : Query) | checkpoint | commit | rollback
  | other                    -- creation of names, levels and nodes; inspections; naming; memory calls

def K.flushed (k : K) : K := { k with entries := k.entries.map (fun e => { e with checked := true }) }

/-- The unchecked entries pass their checks, each at its own position. -/
def K.FlushOK (k : K) : Prop :=
  ∀ i e, k.entries[i]? = some e → e.checked = false → Checks e.spelled (k.entries.take i) e.decl e.rows

/-- What a call returned, as far as the model is concerned. -/
inductive Outcome | ok | err | answer (a : QueryAnswer)

/-- Every constant referenced by a row of `rs` is a sibling row name, mentioned by `d`, in `sp`,
or already named in `cone sp before d []`. Used on `declareNow` and `Inv` for safe inductive blocks
so `Statement.DepClosed` (which closes over `d.mentions` and `spelledNames`) implies `Model.cone`
closure for generated recursors; proved in M3 from engine-level `footprintClosed`
(`Layered/Nbe/Sound/PreLemmas.lean:260`) plus block generation/restoration. -/
def RefsInCone (sp : List Name) (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  ∀ r ∈ rs, ∀ n ∈ r.refs,
    n ∈ rs.map (·.name) ∨ n ∈ d.mentions ∨ n ∈ sp ∨
    ∃ row ∈ cone sp before d [], row.name = n

/-- `Step k c o k'`: the call `c` in state `k` may return with outcome `o`, leaving `k'`. A query that
succeeds returns `answer a`; every other success is `ok`. -/
inductive Step : K → Call → Outcome → K → Prop
  | other : Step k .other o k
  -- declare
  | declareIdentical : k.failed = false → Identical k.entries d → Step k (.declare d) .ok k
  | declareNow : k.failed = false → Immediate d → sp ⊆ spelledNames → RowsOf k.entries d rs →
      Checks sp k.entries d rs →
      (∀ np types, d = .inductive np types → d.safe = true → RefsInCone sp k.entries d rs) →
      Step k (.declare d) .ok { k with entries := k.entries ++ [⟨d, rs, true, sp⟩] }
  | declareDeferred : k.failed = false → ¬ Immediate d → sp ⊆ spelledNames → RowsOf k.entries d rs →
      Step k (.declare d) .ok { k with entries := k.entries ++ [⟨d, rs, false, sp⟩] }
  | declareRefused : Step k (.declare d) .err { k with failed := true }
  -- flush
  | flush : k.failed = false → k.FlushOK → Step k .flush .ok k.flushed
  | flushRefused : Step k .flush .err { k with failed := true }
  -- the three calls that flush first and do not poison when they refuse afterwards
  | query : k.failed = false → k.FlushOK → Answers k.flushed.entries q a → Step k (.query q) (.answer a) k.flushed
  | checkpoint : k.failed = false → k.FlushOK →
      Step k .checkpoint .ok { k.flushed with marks := k.entries.length :: k.marks }
  | commit : k.failed = false → k.FlushOK → k.marks = m :: ms →
      Step k .commit .ok { k.flushed with marks := ms }
  | refusedBefore (c) : c = .query q ∨ c = .checkpoint ∨ c = .commit → Step k c .err k
  | refusedInFlush (c) : c = .query q ∨ c = .checkpoint ∨ c = .commit →
      Step k c .err { k with failed := true }
  | refusedAfter (c) : c = .query q ∨ c = .checkpoint → k.failed = false → k.FlushOK →
      Step k c .err k.flushed
  -- rollback
  | rollback : k.marks = m :: ms → Step k .rollback .ok ⟨k.entries.take m, ms, false⟩
  | rollbackRefused : Step k .rollback .err k
```

`Immediate d` holds of an inductive block, a quotient member, a mutual definition block and a flagged declaration; a safe constant is deferred. `RowsOf`, `CheckEv`, `Identical` and `Answers` are section 6. A refused step claims nothing about why the kernel refused; it says only what the state is afterwards, which is what the simulation has to match (`parse/transaction.rs:492-504` for the two poisoning calls; the plan's 3.4 for the others).

**The spelled names of an entry.** `e.spelled` seeds the cone with names a check can use without an explicit mention, including literal support and the heads of special reductions. A step can choose a sublist of `spelledNames`. A smaller cone strengthens `Checks`, since more hosts can satisfy its premise. For deferred declarations the session simulation can take every resolved spelling. The module simulation takes the resolved spellings in `fixedNames`, which every artifact renaming fixes. A module view can hide an earlier declaration or route its display name to a copy. In both cases the corresponding slot is empty. The shared job relation requires positive resolutions for the support the worker needs. [Pending jobs](stateful-layer-rep.md#4-part-4-pending-jobs) · [Module views](stateful-layer-m6.md)

**Why `Checks` speaks of every host.** `Decl.mentions` is the constants and projection owners of a declaration's types and values. Three later steps use a declaration's checks in an environment other than the one its run had: the consistency of a dependency-closed part ([stateful-layer-end.md](stateful-layer-end.md) 2.5), where the host is the part's environment and `ν` is `Renaming.id`; the import of a module section (milestone 6), where the host is the importing input's environment and `ν` is the relocation of the section's names; and `sound_of_inv` below, where the host has exactly the rows before the declaration. The evidence `CheckEv` is a set of judgments about the trees of `d` and of the rows it depends on, and a row is found by its name only, so it holds wherever those rows are, whatever they are called there, as long as the names the kernel itself spells stay (`Renaming.fixed`) and a renamed block's recursors are still the generated ones (`RecStable`). `RecStable` is a condition on the declaration's own recursor rows and not a field of `Renaming` or a condition on every name of the shape `T.rec_k`, because a relocation can move a name `T` and leave where it is an unrelated constant named `T.rec`, or `T.rec_5` when the block of `T` has fewer auxiliaries. The kernel's side of this is milestones 3 and 4: the engine's soundness motives are stated for every logical world that agrees with the run on the judgment's footprint (`L/Nbe/Motives.lean`, `MotiveEval`, `MotiveConv`: `∀ L : LogicalWorld, WorldAgreesC W g (Form.inputNames …) L → …`; *read*), and a logical world holds no names, so the hosts differ only in the map from the kernel's ids to model names.

```lean
theorem rename_id : (r : Row).rename .id = r            -- and for `Term`, `Decl`
theorem cone_sublist : (cone sp before d rs).Sublist (logical before)
```

```lean
/-- The invariant of reachable states. -/
structure Inv (k : K) : Prop where
  rows : ∀ i e, k.entries[i]? = some e → RowsOf (k.entries.take i) e.decl e.rows
  checks : ∀ i e, k.entries[i]? = some e → e.checked = true → Checks e.spelled (k.entries.take i) e.decl e.rows
  spelled : ∀ i e, k.entries[i]? = some e → e.spelled ⊆ spelledNames
  refsInCone : ∀ i e, k.entries[i]? = some e →
    ∀ np types, e.decl = .inductive np types → e.decl.safe = true →
      RefsInCone e.spelled (k.entries.take i) e.decl e.rows
  marks : k.marks.Pairwise (· ≥ ·) ∧ ∀ m ∈ k.marks, m ≤ k.entries.length

/-- The checked prefix denotes a well-formed, supported environment. -/
def Sound (k : K) : Prop := ∃ P : Pred, P.rows = logical (checkedPrefix k.entries)

/-- The predecessor after `d`, built structurally from its rows layout and check evidence
(exported for milestone 5's `trace_sim_core` and `realizes_step`). -/
noncomputable def extendPred (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} (hrows : RowsOf before d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance) : Pred

theorem extendPred_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} {sp : List Name}
    (hrows : RowsOf before d rs) (ev : CheckEv P d rs) (hprov : P.Provenance) :
    (extendPred P hP hrows ev hprov).rows = P.rows ++ logical [⟨d, rs, true, sp⟩]

theorem inv_init : Inv K.init
theorem inv_step : Inv k → Step k c o k' → Inv k'
theorem sound_of_inv : Inv k → Sound k
```

**`inv_step`.** By cases on the step. A declare appends one entry whose `RowsOf` and, when checked, `Checks` are the step's premises at `k.entries = (k.entries ++ [e]).take k.entries.length`; earlier positions are unchanged because `take i` of the longer list is `take i` of the shorter for `i ≤ length`. A flush changes no declaration and no rows, so `rows` is kept and `checks` at an entry that was unchecked is `FlushOK`. A rollback truncates: for `i < m` the entry and `take i` are those of `k`. The other steps leave `entries` alone or are a flush followed by a change of `marks`.

**`extendPred` and `sound_of_inv`.** `extendPred` is defined structurally (exposed, never `Classical.choose` over an existence theorem) by cases on `d`:

| Kind of `d` | Definition of `extendPred P hP hrows ev hprov` | Shape by `rfl` | Where |
|---|---|---|---|
| flagged declaration, flagged mutual block | `P` | `extendPred … = P` (`logical [e] = []`) | 6.3 |
| safe axiom, definition, theorem, opaque | `extendAxiom`, `extendDef`, `extendOpaque` | `.ζ = P.ζ.snoc _`, `.E = P.E.snoc entry`, `.pre = P.pre.step`, `.ρ = P.ρ.snocConst entry sig.name _` | 6.2 |
| quotient `.type` | `extendQuot` (`.type` arm) | `.ζ = P.ζ.snoc .quot`, `.E = P.E.snoc (.quot ηEq)`, `.pre = P.pre.step`, `.ρ = P.ρ.snocQuotTy ηEq sig.name _` | 6.4 |
| quotient `.ctor`, `.lift`, `.ind` | `extendQuot` (member arms) | `.ζ = P.ζ`, `.E = P.E`, `.pre = P.pre`, `.ρ = P.ρ.addCoord sig.name rc _ _ _` | 6.4 |
| inductive block | `extendBlock P (hP ▸ hrows) ev hprov` | `P` for an unsafe block, one inductive entry with the block’s roles for a safe block | 6.1, [stateful-layer-m1c.md](stateful-layer-m1c.md) |

Each per-kind constructor builds all fields of `Pred` explicitly: `wf` by `EnvWF.snoc`, `denotes` at the longer list, and `supported` by `ForallEnv.step` with the new entry's `SetSupported`, which is `True` for every kind but a block (`Extension.lean:67-69`). `sound_of_inv` folds `extendPred` along `es := checkedPrefix k.entries` (`k.entries.take j` for some `j`, every entry checked):
- `i = 0`: `Pred.seed`, the environment `punitEnv` with no row: `EnvWF punitEnv`, the empty `Roles`, `RowsDenote` at `[]` (every clause is empty; `bound` holds because the only head is the seed), `ForallEnv` at the reflexive prefix.
- `i + 1`: the entry `e` at `i` is checked, so `Inv.checks` gives `Checks e.spelled (take i) e.decl e.rows`, and at `P_i` and `Renaming.id` it gives `CheckEv P_i e.decl e.rows`: `Hosts P_i .id (cone …)` because the cone is a sublist of `logical (take i) = P_i.rows` (`cone_sublist`) and `Row.rename .id` is the identity (`rename_id`), and `RecStable .id` holds by `rfl`. The fold starts with `provenance_seed` and carries `hprov : P_i.Provenance`. For `P_{i+1} := extendPred P_i hP_i (Inv.rows …) ev hprov`, `extendPred_rows` gives `P_{i+1}.rows = P_i.rows ++ logical [e]` and `extendPred_provenance` supplies the next provenance proof.

**The native operations are not in `Sound`.** The model has no evaluator, so it never computes a native result. Where a kernel check used one, the simulation produces the judgment of `CheckEv` from the engine's soundness, and that proof calls milestone 1b's `native_row_sound` at the `Pred` of the check. This departs from the plan's 3.2, which listed the native equations as a clause of `Sound`; with judgments the clause has no reader in the model.

## 6. What each kind of declaration installs and establishes

For each kind: `RowsOf before d rs` (syntax only), `CheckEv P d rs` (judgments at one predecessor), and the extension lemma.

### 6.1 Inductive block

To keep `Model.Step` invariant when milestone 1c lands, the inductive arm is encapsulated behind four unexposed definitions in `Model.Inductive` (no `@[expose]`):

```lean
public def BlockRows (rows₀ : List Row) (flagged : List Name) (b : BlockDecl) (rs : List Row) : Prop
public def BlockCheckEv (P : Pred) (b : BlockDecl) (rs : List Row) : Type
public noncomputable def extendBlock (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs) : Pred
public theorem extendBlock_rows (P : Pred) {flagged : List Name} {b : BlockDecl} {rs : List Row}
    (hrows : BlockRows P.rows flagged b rs) (ev : BlockCheckEv P b rs) :
    (extendBlock P hrows ev).rows = P.rows ++ rs.filter (fun r => !r.unsafeFlag && !r.partialFlag)
```

- `RowsOf before (.inductive np types) rs` is `BlockRows (logical before) (flaggedNames before) ⟨np, types⟩ rs`.
- `CheckEv P (.inductive np types) rs` is `BlockCheckEv P ⟨np, types⟩ rs`.
- `extendPred` on `.inductive np types` calls `extendBlock P (hP ▸ hrows) ev`.

In milestone 1a, `BlockRows := False`, `BlockCheckEv := PEmpty`, and `extendBlock` eliminates `hrows` via `False.elim`. In milestone 1c ([stateful-layer-m1c.md](stateful-layer-m1c.md)), `Model.Inductive` is replaced in place without editing `Model.Step`:
- `BlockRows rows₀ flagged b rs` is `∃ reg, BlockLayout rows₀ flagged b reg rs` (full syntactic layout including freshness against `rows₀` and `flagged`, `ReservedOK` for all seven reserved inductives, nested registry, replacement, field walks, generated recursor rows, uniform occurrences, group order, zero check, and flagged rows for unsafe blocks, whose recursor rules have the generated shape (`UnsafeRulesShaped`: binders for the parameters, motives, minors and fields around one minor applied to field variables and to induction hypotheses, each hypothesis binders `xs` around a recursor row of the same block, with the rule's parameter, motive and minor counts and an index count equal to its number of index arguments, applied to the rule's own parameters, motives and minors, to its indices, and to a field applied to `xs`, so that the field application is at that recursor's major slot; binder domains and index expressions unconstrained), supplied by generation (`inductive.rs:1926-1955`), nested restoration (`restore_binders`, which renames auxiliary recursor heads and keeps the bound prefix) and `verify_recs`, and used for an ι step through a flagged recursor in the provenance argument of [stateful-layer-m3-inductive.md](stateful-layer-m3-inductive.md) §2.9);
- `BlockCheckEv P b rs` is `PUnit` for an unsafe block, and `Σ reg, PLift (BlockLayoutPos P.rows b reg rs) × BlockEv P b reg` for a safe block — strictly **positive** in `P.rows` (no freshness or other negative clauses on `P.rows`, since host-parametric `Checks` quantifies over every host `P` hosting the cone, which may already contain unrelated rows of the block's names; freshness stays in `BlockRows` / `RowsOf`, supplied to `extendBlock` via `hP ▸ hrows`);
- `extendBlock` returns `P` for an unsafe block (whose rows are all flagged) and constructs the extended `Pred` from `block_wf` and `block_supported` for a safe block (with the step shape of §5 used by [milestone 5](stateful-layer-end.md) §2.3).

One change to m1c follows from section 4: `Pred` there is this file's `Pred` (it has `pre` and `supported`), and `extendBlock` returns the whole extended `Pred` directly.

### 6.2 Axiom, definition, theorem, opaque constant

Safe ordinary declarations (`declaration.rs:260-292`, `parse.rs:1756-1823`, `check.rs:83-111`) are deferred (`Immediate d = false`) and install one safe row each. A fresh name must be non-anonymous, absent from all previously installed rows (safe and flagged alike), and not a generated recursor name of any installed inductive block (`Environment::taken`, `env.rs:721-756`):

```lean
def allRows (es : List Entry) : List Row := es.flatMap (·.rows)

/-- `n` is a generated recursor name (`T.rec` or `T₀.rec_k` for `1 ≤ k ≤ nested`) of an installed
inductive row (`Environment::recursor_family`, `env.rs:721-751`). -/
def IsGeneratedRecName (rows : List Row) (n : Name) : Prop :=
  ∃ r ∈ rows, ∃ np ni ctors rec refl nst all res idx,
    r.kind = .former np ni ctors rec refl nst all res idx ∧
    (n = .str r.name "rec" ∨
      (all.head? = some r.name ∧ ∃ k : Nat, 1 ≤ k ∧ k ≤ nst ∧ n = .str r.name s!"rec_{k}"))

def FreshName (before : List Entry) (n : Name) : Prop :=
  n ≠ .anonymous ∧
  n ∉ (allRows before).map (·.name) ∧
  ¬ IsGeneratedRecName (allRows before) n
```

For a safe constant `d` with signature `sig` and optional value `val`, `RowsOf before d rs` holds when:
- `sig.params.Nodup`, `FreshName before sig.name`, and `rs = [r]` where `r = ⟨sig.name, sig.params, sig.type, k, false, false⟩` with `k = .axiom` (for `.axiom sig false`), `k = .definition v hints` (for `.definition sig v hints .safe`), or `k = .opaque` (for `.theorem sig v` and `.opaque sig v false`);
- `ReservedOK (allRows before) r` holds (§6.5: refuses any reserved inductive, constructor, or quotient name, and enforces the canonical signature for the four reserved axioms `propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`; enforced at `install` by `validate_signature`, `parse.rs:1812, 3676-3683`).

`CheckEv P d rs` (`PLift`-wrapped into `Type`, mirroring `ConstEvidence`, `T/Interface.lean:82-92`) is:

```lean
structure ConstCheckEv (P : Pred) (sig : Signature) (val : Option Term) (isThm : Bool) : Prop where
  hnd  : sig.params.Nodup
  A    : Expr P.ζ sig.params.length 0
  u    : Level sig.params.length
  tyOk : TypedReads P.E .all P.ρ sig.params hnd .nil (fun _ => none) sig.type A (.sort u)
  prop : isThm = true → u = .zero
  valOk : ∀ vTree, val = some vTree →
    ∃ v : Expr P.ζ sig.params.length 0,
      TypedReads P.E .all P.ρ sig.params hnd .nil (fun _ => none) vTree v A
```

**Structural extension definitions (`extendAxiom`, `extendDef`, `extendOpaque`).** Given `P : Pred` with `hP : P.rows = logical before`, `hrows : RowsOfSafeConst before sig k rs`, and `ev : ConstCheckEv P sig val isThm`, define `@[expose] public noncomputable def`s `extendAxiom`, `extendDef`, `extendOpaque : Pred` structurally by writing out every field of `Pred` (using `Classical.choose` only for the inner value witness `v` of `ev.valOk` in `extendDef`, never `Classical.choose` over an existence theorem). Let `entry : Entry P.ζ (.const ck sig.params.length)` be `.axiom ev.A` (for `extendAxiom`), `.def ev.A (Classical.choose (ev.valOk vTree rfl))` (for `extendDef`), or `.opaque ev.A` (for `extendOpaque`, justified by `ev.valOk`).
1. `EntryWF P.E entry` follows directly from `ev.tyOk` (and `ev.valOk` for `def`/`opaque`) by `EntryWF.axiom`/`def`/`opaque` (`M/Typing/Env/Defs.lean:22-34`), giving `EnvWF (P.E.snoc entry)` via `EnvWF.snoc P.wf`.
2. `Entry.SetSupported P.E entry = True` (`M/SetSemantics/Consistency/Extension.lean:67-69`), giving `P'.supported := P.supported.step trivial`.
3. Define `ρ' := P.ρ.snocConst entry sig.name hfresh` by mapping `P.ρ.coord` and `P.ρ.indDecor` along `Env.Prefix.step .refl` and binding `sig.name ↦ .const ck sig.params.length .here`. `FreshName` ensures `sig.name ∉ P.rows.map (·.name)`, so `nodup`, `dom`, `coordInj`, `seedPriv`, and `bound` hold.
4. Old rows' `RowReadsT` lift along `Env.Prefix.step .refl` by `Defeq.map` / `Reads.map`; the new row's `RowReadsT` holds by `Defeq.constDF` (and `Defeq.deltaDF` for `.def`, `T/NewRows.lean`).
5. `axioms`: for `.axiom`, `.here` is matched by `r` with reading witness `ev.tyOk.1`; for `.def`/`.opaque`, no new axiom head is added.
6. `ctorKind`, `quotName`, `quotOne`, `quotEq`, `propProj`, and `reserved` (including `quot`/`quotMk`) lift immediately: `ReservedOK` prevents an ordinary constant from taking any of `Nat`, `Nat.zero`, `Nat.succ`, `Bool`, `Bool.false`, `Bool.true`, `Eq`, `Iff`, `Nonempty`, or the four quotient names.
7. **Definitional (`rfl`) shape lemmas** exported for each of `extendAxiom`, `extendDef`, `extendOpaque`: `P'.ζ = P.ζ.snoc (.const ck sig.params.length)`, `P'.E = P.E.snoc entry`, `P'.pre = P.pre.step`, `P'.ρ = P.ρ.snocConst entry sig.name _`, and `P'.rows = P.rows ++ rs` all hold by `rfl`. ∎

### 6.3 Flagged declarations, duplicates and identical redeclaration

**Flagged declarations** (`declaration.rs:260-338`, `parse.rs:1756-1853`). The flagged cases of `Decl` are `.axiom sig true`, `.definition sig v hints s` with `s ∈ {.unsafe, .partial}`, `.opaque sig v true`, and `.mutualDefs defs s` with `defs ≠ [] ∧ s ∈ {.unsafe, .partial}` (`.mutualDefs _ .safe` is always refused, `declaration.rs:319-321`). All of them are immediate (`Immediate d = true`).
- `RowsOf before d rs`:
  - For a single flagged declaration: `sig.params.Nodup`, `FreshName before sig.name`, `ReservedOK (allRows before) r` (which is **false** for every reserved name because `builtins::validate` rejects any reserved name with `unsafe_ || partial`, `builtins.rs:75-77`), and `rs = [r]` with `r.unsafeFlag = true ∨ r.partialFlag = true`.
  - For `.mutualDefs defs s`: `defs ≠ []`, `s ∈ {.unsafe, .partial}`, `(defs.map (·.sig.name)).Nodup`, and for every `m ∈ defs`, `m.sig.params.Nodup`, `FreshName before m.sig.name`, and `ReservedOK (allRows before) r_m` where `r_m = ⟨m.sig.name, m.sig.params, m.sig.type, .definition m.value m.hints, s = .unsafe, s = .partial⟩`; `rs` is the list of those rows in submitted order.
- `CheckEv P d rs := PUnit`: the kernel validates closedness, universe scope, and visibility structurally (`parse.rs:1775-1791, 1841-1846`) and runs no typing check.
- **Extension lemma:** Every row in `rs` has `unsafeFlag = true ∨ partialFlag = true`, so `logical [⟨d, rs, true, sp⟩] = []` and `P' := P` unchanged.

**Duplicates and identical redeclaration (`Identical before d`).** Matches `declaration/identical.rs:377-612` (*read*; cf. `kernel-end-statement.md` §3.1). Write `findRow before n` for the unique row of name `n` in `allRows before`, and `origEntry before n` for the entry in `before` that installed it.

```lean
def SigEq (s : Signature) (r : Row) : Prop :=
  s.name = r.name ∧ s.params = r.params ∧ s.type = r.type

def SingleIdentical (before : List Entry) (d : Decl) (r : Row) : Prop :=
  match d with
  | .axiom sig u =>
      SigEq sig r ∧ r.kind = .axiom ∧ r.unsafeFlag = u ∧ r.partialFlag = false
  | .definition sig v h s =>
      SigEq sig r ∧ r.kind = .definition v h ∧
      r.unsafeFlag = (s == .unsafe) ∧ r.partialFlag = (s == .partial)
  | .theorem sig v =>
      SigEq sig r ∧ r.kind = .opaque ∧ r.unsafeFlag = false ∧ r.partialFlag = false ∧
      ∃ e ∈ before, ∃ v', e.decl = .theorem sig v'
  | .opaque sig v u =>
      SigEq sig r ∧ r.kind = .opaque ∧ r.unsafeFlag = u ∧ r.partialFlag = false ∧
      ∃ e ∈ before, e.decl = .opaque sig v u
  | .quotient sig qk =>
      SigEq sig r ∧ (∃ fam eqName, r.kind = .quotient qk fam eqName) ∧
      r.unsafeFlag = false ∧ r.partialFlag = false
  | _ => False

def Identical (before : List Entry) : Decl → Prop
  | .mutualDefs defs s =>
      defs ≠ [] ∧ (defs.map (·.sig.name)).Nodup ∧
      ∀ m ∈ defs, ∃ r, findRow before m.sig.name = some r ∧
        SingleIdentical before (.definition m.sig m.value m.hints s) r
  | .inductive np types =>
      let names := types.map (·.sig.name)
      let allSubmitted := types.flatMap fun i => i.sig.name :: i.ctors.map (·.sig.name)
      allSubmitted ≠ [] ∧ allSubmitted.Nodup ∧
      ∀ i ∈ types, ∃ r, findRow before i.sig.name = some r ∧
        SigEq i.sig r ∧ r.partialFlag = false ∧ r.unsafeFlag = i.unsafeFlag ∧
        (∃ rec refl nst res idx,
          r.kind = .former np i.indices (i.ctors.map (·.sig.name)) rec refl nst names res idx) ∧
        ∀ c ∈ i.ctors, ∃ rc, findRow before c.sig.name = some rc ∧
          SigEq c.sig rc ∧ rc.partialFlag = false ∧ rc.unsafeFlag = c.unsafeFlag ∧
          rc.kind = .ctor i.sig.name np c.fields
  | d =>
      ∃ n r, declName d = some n ∧ findRow before n = some r ∧ SingleIdentical before d r
```

For a redeclared theorem, `SingleIdentical` checks the statement (`SigEq sig r`), `.opaque` kind, safety flags, and that an earlier `.theorem sig v'` entry exists, without duplicating the kernel's 128-bit structural body fold (`declaration/identical.rs:129-160, 432-434`): `Step.declareIdentical` is a no-op (`k' = k`), so `inv_step` preserves `Inv` and `Sound` unconditionally (and [milestone 5](stateful-layer-end.md) §2.2 distinguishes an identical redeclaration from a fresh one by `allPresent_of_identical` and `not_allPresent_of_rowsOf`), while avoiding a SplitMix64 simulation in milestone 3. Partial overlap (some submitted names present in `allRows before` and some absent) satisfies neither `FreshName` nor `Identical`, so only `Step.declareRefused` applies (`declaration/identical.rs:481-483, 523-525`).

### 6.4 Quotient members (family form)

Quotient declarations (`declaration.rs:297-302`, `quotient.rs:39-347`) are immediate (`Immediate (.quotient _ _) = true`) and always safe. Outside an import root they use the exact names `` `Quot ``, `` `Quot.mk ``, `` `Quot.lift ``, `` `Quot.ind `` over `` `Eq ``; inside an import root (`quotient.rs:44-70, 245-248`) they may be declared under copied names (e.g. `Quot._leap_copy.1` over `Eq._leap_copy.1`), forming one quotient family per `.type` row (`Entry.quot ηEq`), with at most one member of each other kind per family (`check_quotient_member`, `parse/views.rs:957-965`). Writing 6.4 directly in family form covers both sessions and import roots without reopening 1a in milestone 6.

| `QuotKind` | Universe params | Prerequisites in `logical before` | Canonical signature `canonicalQuotTypeAt qk fam mkName eqName ps` |
|---|---|---|---|
| `.type` | `[u]` | `HasCanonicalEqAt eqName` | `Π (α : Sort u) (r : α → α → Prop), Sort u` |
| `.ctor` | `[u]` | `HasCanonicalEqAt eqName`, `.type` row `fam` (same `eqName`), no prior `.ctor` for `fam` | `Π (α : Sort u) (r : α → α → Prop) (a : α), fam.{u} α r` |
| `.lift` | `[u, v]` | `HasCanonicalEqAt eqName`, `.type` row `fam` and `.ctor` row `mkName` (same `eqName`), no prior `.lift` for `fam` | `Π (α : Sort u) (r : α → α → Prop) (β : Sort v) (f : α → β), (∀ a b, r a b → eqName.{v} β (f a) (f b)) → fam.{u} α r → β` |
| `.ind` | `[u]` | `HasCanonicalEqAt eqName`, `.type` row `fam` and `.ctor` row `mkName` (same `eqName`), no prior `.ind` for `fam` | `Π (α : Sort u) (r : α → α → Prop) (β : fam.{u} α r → Prop), (∀ a, β (mkName.{u} α r a)) → ∀ q, β q` |

```lean
def quotName : QuotKind → Name
  | .type => `Quot | .ctor => `Quot.mk | .lift => `Quot.lift | .ind => `Quot.ind

def quotArity : QuotKind → Nat
  | .lift => 2 | _ => 1

/-- Canonical `Eq` block prerequisite at name `eqName` (`quotient.rs:193-231, 256-283`). -/
def HasCanonicalEqAt (eqName : Name) (rows : List Row) : Prop :=
  ∃ rEq rRefl, rEq ∈ rows ∧ rRefl ∈ rows ∧
    rEq.name = eqName ∧ rEq.params.length = 1 ∧
    (∃ rec refl res idx, rEq.kind = .former 2 1 [rRefl.name] rec refl 0 [eqName] res idx) ∧
    rRefl.params.length = 1 ∧ rRefl.kind = .ctor eqName 2 0 ∧
    rEq.type = expectedEqType eqName rEq.params ∧
    rRefl.type = expectedEqReflType eqName rRefl.params
```

Here `expectedEqType eqName [u]` is `Π (α : Sort u), α → α → Prop` and `expectedEqReflType eqName [u]` is `Π (α : Sort u) (x : α), eqName.{u} α x x` (agreeing with `expectedType `Eq` and `expectedType `Eq.refl` when `eqName = `Eq`).

- `RowsOf before (.quotient sig qk) rs` holds iff there exist `fam eqName : Name` and (for `qk ∈ {.lift, .ind}`) `mkName : Name` such that:
  - `sig.params.length = quotArity qk`, `sig.params.Nodup`, `FreshName before sig.name`, and `ReservedOK (allRows before) r` (so `sig.name` cannot take any of the 19 non-quotient reserved names);
  - `HasCanonicalEqAt eqName (logical before)`;
  - `(sig.name ∈ [`Quot, `Quot.mk, `Quot.lift, `Quot.ind] → sig.name = quotName qk ∧ fam = `Quot ∧ eqName = `Eq)` (holds in every Rust run: non-root sessions match exact `primitive_name(kind)` and exact `Quot`/`Eq`, modules never relocate `fixed_artifact_name`, and import roots mint copies for the four names; equivariant under `Renaming` since all five names are in `fixedNames`, ensuring `standardAxioms_to_pred` for `Quot.sound` sees `Quot`, `Quot.mk`, and `Eq` as one family);
  - for `qk = .type`: `fam = sig.name`;
  - for `qk ≠ .type`: `∃ rQ ∈ logical before, rQ.name = fam ∧ rQ.kind = .quotient .type fam eqName`, and `¬ ∃ r' ∈ logical before, ∃ eq', r'.kind = .quotient qk fam eq'` (per-family uniqueness, `check_quotient_member`);
  - for `qk ∈ {.lift, .ind}`: `∃ rMk ∈ logical before, rMk.name = mkName ∧ rMk.kind = .quotient .ctor fam eqName`;
  - `sig.type = canonicalQuotTypeAt qk fam mkName eqName sig.params` (ignoring `mkName` for `.type`/`.ctor`);
  - `rs = [⟨sig.name, sig.params, sig.type, .quotient qk fam eqName, false, false⟩]`.
- `CheckEv P (.quotient sig qk) rs`: `PLift`-wrapped `ConstCheckEv P sig none false` (matching `ck.infer_sort(d.ty, true)?` at `quotient.rs:345`).

**Structural extension definition (`extendQuot`).** Given `P : Pred` with `hP : P.rows = logical before`, `hrows : RowsOfQuot before sig qk rs`, and `ev : ConstCheckEv P sig none false`, define `@[expose] public noncomputable def extendQuot : Pred` structurally by cases on `qk`, writing out every field of `Pred` (using `Classical.choose` only for the inner existential witnesses `fam`, `mkName`, `eqName` from `hrows`, `ηEq` from `P.denotes.canonicalEq`, and `ηQ` from the prior `.type` row, never `Classical.choose` over an existence theorem; direct family-form generalization of `arm_quot_type` and `arm_quot_member`, `T/ArmQuot.lean:100, 319`, using `Q1`–`Q4` of `T/QuotSig.lean:64-240`, *read*).
- **Case `qk = .type`:** `r.kind = .quotient .type sig.name eqName`, and `HasCanonicalEqAt eqName P.rows` with `P.denotes.canonicalEq` yields `ηEq : Head P.ζ (.inductive Eq.sig)` with `P.ρ.coord eqName = some (.ind ηEq ⟨0, _⟩)` and `(P.E.get ηEq).block = Eq.block`. By `EntryWF.quot` (`M/Typing/Env/Defs.lean:36-38`), `P.E.snoc (.quot ηEq)` is well-formed (`EnvWF.snoc`) and `Entry.SetSupported P.E (.quot ηEq) = True` (`Extension.lean:67-69`). Define `ρ' := P.ρ.snocQuotTy ηEq sig.name hfresh` by mapping `P.ρ` along `.step .refl` and binding `sig.name ↦ .quotTy .here`. `FreshName` preserves `nodup`, `dom`, `coordInj`, `seedPriv`, and `bound`; `quotName` and `quotOne` hold because `.here` is a fresh `.quot` head with only `sig.name` mapped to `.quotTy .here` and no other member yet; `quotEq` holds for the new row because `eqName` keeps its coordinate along `.step .refl`, which is `.ind (.there ηEq) ⟨0, _⟩`, and `((P.E.snoc (.quot ηEq)).get .here).eqHead = .there ηEq`; for all earlier quotient families it lifts along `.step .refl` the same way; `reserved.quot` holds by the 4-name guard. `T/QuotSig.lean` Q1–Q4 reads `canonicalQuotTypeAt .type … [u]` uniquely and proves `quotHeadSpec` is typed at it. **Definitional (`rfl`) shape lemmas:** `P'.ζ = P.ζ.snoc .quot`, `P'.E = P.E.snoc (.quot ηEq)`, `P'.pre = P.pre.step`, `P'.ρ = P.ρ.snocQuotTy ηEq sig.name _`, and `P'.rows = P.rows ++ rs` all hold by `rfl`.
- **Case `qk ∈ {.ctor, .lift, .ind}`:** **The calculus environment does not grow (`ζ' = P.ζ`, `E' = P.E`, `pre' = P.pre`, `wf' = P.wf`, `supported' = P.supported`).** The prerequisite `.type` row `rQ ∈ P.rows` (`rQ.name = fam`, `rQ.kind = .quotient .type fam eqName`), together with `P.denotes.quotName` and `P.denotes.quotEq`, gives the unique `ηQ : Head P.ζ .quot` with `P.ρ.coord fam = some (.quotTy ηQ)` and `P.ρ.coord eqName = some (.ind (P.E.get ηQ).eqHead ⟨0, _⟩)`; for the `ηEq` of `eqName`'s coordinate this is `(P.E.get ηQ).eqHead = ηEq` (`RowsDenote.quotEq_head`, `theory/Model/Pred.lean:324` at `3ae6d6ce1e`). Because `RowsOf` forbids a prior row of kind `.quotient qk fam _`, `P.denotes.quotName` ensures no existing name maps to `.quotMk ηQ` / `.quotLift ηQ` / `.quotInd ηQ`. Define `ρ' := P.ρ.addCoord sig.name rc …` binding `sig.name` to that role of `ηQ`. `FreshName` and per-family uniqueness preserve `nodup`, `dom`, `coordInj`, `seedPriv`, `quotName`, `quotOne`, `quotEq`, and `reserved.quotMk`; `T/QuotSig.lean` Q1–Q4 (parametric in `fam`, `mkName`, `eqName` via `P.ρ.coord`) reads `canonicalQuotTypeAt qk fam mkName eqName sig.params` uniquely and proves `quotHeadSpec` has that type (`quotHeadTy`, `T/ArmQuot.lean:31`). **Definitional (`rfl`) shape lemmas:** `P'.ζ = P.ζ`, `P'.E = P.E`, `P'.pre = P.pre`, `P'.ρ = P.ρ.addCoord sig.name rc _ _ _`, and `P'.rows = P.rows ++ rs` all hold by `rfl`. ∎

### 6.5 Reserved names and `reserved_nat_typed`

The kernel reserves exactly 23 names (`builtins.rs:50-52, 164-276, 296-301`, *read*):
- **4 quotient names:** `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` (must be safe, `Kind.quotient _`).
- **7 reserved inductives and their 8 constructors:**
  - `False` (`0` univ, `0` params, `0` indices, `[]`, `: Prop`);
  - `True` (`0`, `0`, `0`, `[True.intro]`, `: Prop`), `True.intro` (`: True`);
  - `Eq` (`1` univ `[u]`, `2` params, `1` index, `[Eq.refl]`, `: Π (α : Sort u), α → α → Prop`), `Eq.refl` (`: Π (α : Sort u) (x : α), Eq.{u} α x x`);
  - `Nat` (`0`, `0`, `0`, `[Nat.zero, Nat.succ]`, `: Type 0`), `Nat.zero` (`: Nat`), `Nat.succ` (`: Nat → Nat`);
  - `Bool` (`0`, `0`, `0`, `[Bool.false, Bool.true]`, `: Type 0`), `Bool.false` (`: Bool`), `Bool.true` (`: Bool`);
  - `Nonempty` (`1` univ `[u]`, `1` param, `0` indices, `[Nonempty.intro]`, `: Π (α : Sort u), Prop`), `Nonempty.intro` (`: Π (α : Sort u), α → Nonempty.{u} α`);
  - `Iff` (`0`, `2` params, `0` indices, `[Iff.intro]`, `: Prop → Prop → Prop`), `Iff.intro` (`: Π (a b : Prop), (a → b) → (b → a) → Iff a b`).
- **4 reserved axioms:**
  - `propext` (`0` univ, `: Π (a b : Prop), Iff a b → Eq.{1} Prop a b`);
  - `Classical.choice` (`1` univ `[u]`, `: Π (α : Sort u), Nonempty.{u} α → α`);
  - `Quot.sound` (`1` univ `[u]`, `: Π (α : Sort u) (r : α → α → Prop) (x y : α), r x y → Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r x) (Quot.mk.{u} α r y)`);
  - `Lean.trustCompiler` (`0` univ, `: True`).

`ReservedOK (rows : List Row) (r : Row) : Prop` holds when either `r.name` is not among these 23 names, or else:
1. `r.unsafeFlag = false ∧ r.partialFlag = false` (enforcing Finding C: no reserved name may be declared unsafe or partial, so every installed reserved row belongs to `logical` and to `P.E`);
2. for the 4 quotient names, `∃ qk fam eqName, r.kind = .quotient qk fam eqName`;
3. for the other 19 names, `r.params.length` and `r.kind` match the shape table above (`all = [r.name]` and exact constructor list for inductives; exact parent, `params`, and `fields` for constructors; `.axiom` for the 4 axioms), every prerequisite name referenced by `expectedType r.name r.params` is in `rows` (or in the same inductive block), and `r.type = expectedType r.name r.params` as a `Term` tree (`builtins.rs:141-145, 188-276`).

`ReservedOK` is enforced in `RowsOf` for every declaration kind (§6.1–§6.4). Consequently, `RowsDenote.reserved` (the tree-level counterpart of `Reserved`, `T/Interface.lean:26-37`) is maintained by every step: ordinary constants and quotients cannot introduce `Nat`, `Bool`, or `Eq`, and an inductive block introducing one of them has its exact canonical block shape and types, so `block_wf` (IT 11 item 5) gives the constructor head typing and `(E.get ηEq).block = Eq.block`.

**Lemma `reserved_nat_typed` (owed to milestone 1b, `stateful-layer-m1b.md` §1.3).**

```lean
theorem reserved_nat_typed (P : Pred)
    {rNat rZero rSucc : Row}
    (hNat  : rNat ∈ P.rows ∧ rNat.name = `Nat)
    (hZero : rZero ∈ P.rows ∧ rZero.name = `Nat.zero)
    (hSucc : rSucc ∈ P.rows ∧ rSucc.name = `Nat.succ)
    (hBool : Option { p : Row × Row × Row //
      p.1 ∈ P.rows ∧ p.1.name = `Bool ∧
      p.2.1 ∈ P.rows ∧ p.2.1.name = `Bool.false ∧
      p.2.2 ∈ P.rows ∧ p.2.2.name = `Bool.true }) :
    Model.Native.ReservedNatBool P
```

*Paper proof.* From `P.denotes.reserved` (and `P.denotes.reads` at `rNat`, `rZero`, `rSucc`), `P.ρ.head `Nat [] = some nat`, `P.ρ.head `Nat.zero [] = some zero`, and `P.ρ.head `Nat.succ [] = some succ`. Because `rZero.type = .const `Nat []` and `rSucc.type = .pi (.const `Nat []) (.const `Nat [])` (enforced by `ReservedOK` on the block that installed `Nat`), unique reading of projection-free trees (`T/QuotSig.lean:64`) identifies their readings as `nat` and `.forallE nat nat.wk`. The head-typing clause of `RowReadsT` (`T/Rows.lean:287-290`, proved via `Defeq.ctorDF` in IT 11 item 5) gives `P.E[.nil] ⊢ zero : nat` and `P.E[.nil] ⊢ succ : .forallE nat nat.wk`, discharging `ReservedNatBool.natTyped`. When `hBool = some ⟨(rB, rF, rT), …⟩`, `P.denotes.reads` at `rB`, `rF`, `rT` similarly gives `P.ρ.head` at `[]` for `Bool`, `Bool.false`, `Bool.true`, discharging `ReservedNatBool.boolHeads`. ∎

*(Note on milestone 1b/1c interface alignment: `ReservedNatBool` is defined in milestone 1a over §4's `Pred` (with `pre` and `supported`) and `roleHead P.E P.ρ r ls := P.ρ.head r.name ls`, so 1a exports `reserved_nat_typed` directly and 1b imports `ReservedNatBool` from 1a without circularity.)*

### 6.6 Queries

Queries (`parse/query.rs:13-170`, *read*; `T/Query.lean:20-213`, *read*) flush first, then answer a reduction, type inference, or definitional equality question under the first `n` leading `lam`/`letE` binders of the input term(s). As in stock Lean, the kernel does not type-check the caller's local context (`parse/query.rs:3`); the judgment holds for every well-formed reading of that local telescope.

```lean
inductive Query
  | whnf  (params : List Name) (e : Term) (n : Nat)
  | infer (params : List Name) (e : Term) (n : Nat)
  | defEq (params : List Name) (a b : Term) (n : Nat)

inductive QueryAnswer
  | term (t : Term)
  | flag (eq : Bool)
```

The answer is part of what the call returned: `Step.query` has the outcome `.answer a` (section 5).

Define the tree-level peeling helpers as direct simplifications of `T/Query.lean:42-159` (with arena cells removed):
- `peelBinders : Nat → Term → Option (List (Term ⊕ (Term × Term)) × Term)` peels `n` leading `.lam`/`.letE` binders; `peelPis` and `peelLams` peel `n` leading `.pi`/`.lam` binders.
- `PeelTeleReads P ps hnd bs Ξ` reads each peeled binder in `bs` sequentially into `Ξ : LocalTele P.ζ ps.length n m` via `Reads P.E .all P.ρ ps hnd`; `LocalTeleWF P.E Ξ` requires at each prefix `A[σ] typ` and (for `snocLet`) `v[σ] : A[σ]` with `σ = Ξ.letSubst`.
- `ReturnedDomainsMatch P ps hnd Ξ doms` requires each returned domain `d ∈ doms` to have a `TypedReads` reading `D` at some `.sort u` convertible to the corresponding binder domain `A` of `Ξ` under `Ξ.letSubst` (`T/Query.lean:140-158`).

```lean
/-- What a successful query `(q, ans)` establishes after entries `es` (all checked in `Step.query`):
in every well-formed environment `P` denoted by `logical es`, under any well-formed reading `Ξ`
of the first `n` binders (and, for `whnf`/`defEq`, for well-typed input term(s)), the answer is
a derivable `Metalean` judgment. `SafeScopedTerm` is not a hypothesis: for `whnf` and `defEq` it
is already implied by `Reads`, and for `infer` it is established as a conclusion of `TypedReads`. -/
def Answers (es : List Entry) (q : Query) (ans : QueryAnswer) : Prop :=
  ∀ (P : Pred), P.rows = logical es →
    let ps := q.params; let n := q.n
    ∃ hnd : ps.Nodup,
      ∀ bs₁ body₁, peelBinders n q.arg1 = some (bs₁, body₁) →
      ∀ m (Ξ : LocalTele P.ζ ps.length n m),
        PeelTeleReads P ps hnd bs₁ Ξ → LocalTeleWF P.E Ξ →
        match q, ans with
        | .infer _ _ _, .term res =>
            ∃ piDoms resBody (e T : Expr P.ζ ps.length n) (uT : Level ps.length),
              peelPis n res = some (piDoms, resBody) ∧
              ReturnedDomainsMatch P ps hnd Ξ piDoms ∧
              TypedReads P.E .all P.ρ ps hnd Ξ (fun _ => none) resBody T (.sort uT) ∧
              TypedReads P.E .all P.ρ ps hnd Ξ (fun _ => none) body₁ e (T.subst Ξ.letSubst) ∧
              (P.E[Ξ.toCtx] ⊢ T.subst Ξ.letSubst : .sort uT) ∧
              (P.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T.subst Ξ.letSubst)
        | .whnf _ _ _, .term res =>
            ∀ (e : Expr P.ζ ps.length n) (T : Expr P.ζ ps.length m),
              Reads P.E .all P.ρ ps hnd Ξ (fun _ => none) body₁ e →
              (P.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst : T) →
              ∃ lamDoms resBody (w : Expr P.ζ ps.length n),
                peelLams n res = some (lamDoms, resBody) ∧
                ReturnedDomainsMatch P ps hnd Ξ lamDoms ∧
                TypedReads P.E .all P.ρ ps hnd Ξ (fun _ => none) resBody w T ∧
                (P.E[Ξ.toCtx] ⊢ e.subst Ξ.letSubst ≡ w.subst Ξ.letSubst : T)
        | .defEq _ _ b _, .flag true =>
            ∀ bs₂ body₂, peelBinders n b = some (bs₂, body₂) →
            ∀ (e₁ e₂ : Expr P.ζ ps.length n) (T : Expr P.ζ ps.length m),
              Reads P.E .all P.ρ ps hnd Ξ (fun _ => none) body₁ e₁ →
              Reads P.E .all P.ρ ps hnd Ξ (fun _ => none) body₂ e₂ →
              (P.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst : T) →
              (P.E[Ξ.toCtx] ⊢ e₂.subst Ξ.letSubst : T) →
              (P.E[Ξ.toCtx] ⊢ e₁.subst Ξ.letSubst ≡ e₂.subst Ξ.letSubst : T)
        | .defEq _ _ _ _, .flag false => True
        | _, _ => False
```

**Why `SafeScopedTerm` is dropped.** For `whnf` and `defEq`, `Reads P.E .all P.ρ ps hnd Ξ (fun _ => none) body e` already forces every bound variable `< n`, no `.free`, every universe parameter in `ps`, every `.const`/`.proj` in `P.rows`, and all literal support in `P.rows`. For `infer`, `Input::query` checks `!has_duplicates(&params)` (`parse/query.rs:56-58`), rejects raw `Node::Free` in the input term(s) via `has_free_at` (`parse/query.rs:61-63, 67-69`), and checks string literals via `check_string_literals` (`parse/query.rs:64, 70-71`), while `nbe::Engine::infer(true, …)` (`nbe.rs:5303-5411`) checks every constant declared and safe (`check_constant`, `:5003-5041`), every universe level allowed (`:5028-5039, 5329-5337`), every bound index in scope (`:5310`), every projection (`:4994-4996`), and `Nat` (which is reserved so `Nat.zero`/`Nat.succ` are present). Thus `inferUnder` returning `Ok` establishes `ps.Nodup` and `TypedReads` of `body₁` with no term-scoping hypothesis on the caller, matching `kernel-end-statement-leap.md` §1.4 clause 3.

Combining `K_sound` (`Sound k.flushed`) with `Answers k.flushed.entries q ans` immediately yields the derivable `Metalean` judgment in the environment `P.E` denoted by `k.flushed`'s safe rows — matching `QueryPostWith` (`T/Query.lean:162-209`) with zero reference to handles, cells, or `BindingTable`.

## 7. Consistency

`sound_of_inv` gives a well-formed environment with support at every entry, and `RowsDenote.axioms` says its axioms are exactly the safe axiom rows. Two statements follow, neither with a hypothesis about the kernel.

```lean
/-- Whatever the kernel accepted is derivable in the calculus from the declared safe axioms. -/
theorem K_sound (h : Inv k) : ∃ P : Pred, P.rows = logical (checkedPrefix k.entries)

/-- If every safe axiom row of the checked prefix is one of the three standard axioms at its
canonical statement, no closed term of the environment has type `∀ P : Prop, P` (which implies `P.E.Con`). -/
theorem K_consistent (h : Inv k) (P : Pred) (hP : P.rows = logical (checkedPrefix k.entries))
    (hax : StandardAxioms P) : ¬ ∃ e : Expr P.ζ 0 0, P.E[.nil] ⊢ e : .falseTy
```

`StandardAxioms P` is a property of the rows, stated in the model: each row of kind `axiom` is named `propext`, `Quot.sound` or `Classical.choice`, and its type reads as the formula the validity lemmas are stated for (`quotSound_valid`, `propext_valid`, `classicalChoice_valid`, `M/SetSemantics/Consistency/Axioms.lean`), at the roles of `Eq`, `Iff`, `Nonempty` and the quotient. It is a hypothesis about what the user declared, not about the kernel. The proof is the model fold: `Env.Model.extend`-style induction along `P.pre` from the seed's model, using `P.supported` at each non-axiom entry (`Extend.setSupported`, `Extension.lean:152`) and the validity lemma at each axiom entry; then `E.Con` from the model (`M/SetSemantics/Soundness.lean`). It uses the metatheory's axiom of inaccessible cardinals and nothing else outside Lean's three.

## 8. What this milestone owes the others

| Owed to | Item |
|---|---|
| 1b | `reserved_nat_typed`: from `RowsDenote.reserved` and `reads` at the rows named `Nat`, `Nat.zero`, `Nat.succ`, the typed numerals (6.5) |
| 1c | `Pred` with `supported`; the container rows' field exchanges and projection certificates in `RowsDenote.reads` and `propProj`; the encapsulated `Model.Inductive` boundary (`BlockRows`, `BlockCheckEv`, `extendBlock`, `extendBlock_rows`, 6.1) |
| milestones 3, 4 | `Step` as the target of each call's simulation; `Checks` as the form in which an engine run's result is recorded |
| milestone 5 | exposed structural `extendPred`, `extendPred_rows`, and the `rfl` step-shape lemmas for flagged, constant, and quotient declarations (5, 6.2, 6.4) |
