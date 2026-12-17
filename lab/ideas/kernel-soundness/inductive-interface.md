# Evidence for the inductive declaration arm

**Signed by the Astra reviewer and the Fable reviewer.**

2026-12-05 — The signatures cover both arms from one block evidence with the certified step, discovery guards on resolved primary and private roles, the nested level copy that rebuilds every level path through a substituted parameter with Lean 4.35's constructors, rule typing at the public redex type in both arms, source-anchored IH trees compared up to pointwise universe levels, and head exposure by β, ζ and δ. Discovery is one typed run over declaration heads and a placement type, in which a private family is the head of its allocation ordinal and the guard reads literal supports; submission and the source presentation share it, and the end statement takes the same run at its own occurrences. Rust references are at `574a24aeff`. The nested level copy is specified here and its two binds are pinned at Rust `0e0f5ccd8b` (`copy_levels`, `inductive.rs:41-75`, called at `:2752` and `:2841`); the bind at `574a24aeff` is not certified.

This page defines the evidence for the cut-based interface. The [standalone Lean definitions](https://github.com/zksecurity/leap/blob/row24-two-process-witness/kernel/verification/refinement/theory/SessionTheory/Inductive/Checked.lean) include `CheckedBlock` and `BlockEvidence`. The [stateful block proof](stateful-layer-m1c.md) uses its own tree-level interface.

The inputs are a predecessor `Cut H` and a fresh `RecordView H` whose submitted value is an inductive block. The input cells for the original family and constructor signatures are `q.before`. The output cells for installed family, constructor and recursor declarations are `q.after`. Each prior container is read in its own placement and its own cells. The names, cells, tables, reading judgments, diagram and `BlockArm` are those of [the session interface](session-interface.md). This interface concerns a single successful, safe declaration. The frame for a refusal or a flagged declaration is in [the refinement](inductive-refinement.md). Rust references are to `kernel/src` at `574a24aeff`. The two nested-copy binds satisfy the specialization contract below at their pin `0e0f5ccd8b`.

The interface below states evidence at a cut for a submitted block. In the stateful proof, the tree-level fields are `BlockEv` and the layout predicates, and the source stages provide them at their actual saved and restored environments. [Tree-level interface](stateful-layer-m1c.md) and [source-stage obligations](stateful-layer-m3-inductive.md#22-stage-by-stage).

## What survives a checker call

Keep the following independently indexed data. The original constructor order occurs in all three indices: first by family, then by constructor, then by written field. A local introduced while opening an expression is identified by its binder position after closing it. Names of older declarations in a substitution are resolved in the predecessor catalogue. A private family, constructor or recursor used by expansion is indexed by the registry member and its role. Equality of private occurrences uses those indices.

| Data | Source | Use in the theory |
|---|---|---|
| Common ordered universe parameters, common parameter telescope and its locals, per-former index telescope, result and index levels | The first former and the returned former checks | Form the predecessor telescopes of the positional block |
| Written source type of each constructor, its parameter-domain checks, result owner, universe instance, parameter locals, target indices and declared field count | Submitted cells and the constructor telescope | Connect the public constructor and its target to one family |
| For each expanded field, a finite sequence of head contractions and binder openings, ending in ordinary data or a recursive family application | Positivity traversal on the private expanded constructor or the ordinary block | Build the two field lists and their permutation, argument telescopes, target indices, and independence facts |
| Ordered registry of container specializations; a group boundary, member ordinal, level vector and abstracted parameter trees per entry; original and specialized constructor bodies | FIFO discovery and the prior container catalogue | Identify the positional auxiliary sorts and the substitution back to the public constructor |
| Original and restored occurrence types at the shared parameter locals | Full inference of the saved occurrence in the public family-only state | Type every parameter retained in a registry key, including an argument dropped by replacement |
| Elimination-level choice, per-field IH target and argument telescope, per-rule constructor label and source field count | Elimination check, generation and restoration | Compute the public recursor and the saturated redex for that rule |

The data for one constructor determine the order of its induction hypotheses: filter the written field list for the fields at which the positive traversal ends in a recursive family application. An IH records its target, its argument domains in binder order, and its target index trees under those binders. Record these even for a recursive field with zero arguments or a target with zero indices.

## Head exposure and field order

The registry is a `List (AuxEntryAt SessionHead Placement)` of the typed discovery run of the session interface. Its key `AuxKeyAt` has `containerOcc : Placement`, `containerSort : Nat`, `rawLevels : List RawUniv` and `abstractedParams : List (DExpr SessionHead)`. Each entry also supplies `specializedCtorBodies : List (DExpr SessionHead)`. A key describes the public occurrence. `ContainerCatalogueAt` at the session's readings is the counterpart of the end statement's `PriorContainerCatalogue`, the same catalogue at `Occurrence` and the named rows of the cut: for every head that is a container it ties the placement the head resolves to, its primary sort, sibling placements, universe names and ordered stored constructor roots to their role coordinates and decoding in their own row cells, the `k`-th constructor key of a former row resolving to the row whose coordinate is that former's `k`-th constructor; a head that is not a container resolves to no inductive coordinate. Internal term trees used to check fields also have free variables and therefore need the open syntax below.

```lean
inductive BlockRaw (H : Type) where
  | bound (index : Nat)
  | free (id : H)
  | sort (level : H)
  | const (name : H) (levels : List H)
  | app (fn arg : BlockRaw H)
  | lam (dom body : BlockRaw H)
  | pi (dom body : BlockRaw H)
  | letE (type value body : BlockRaw H)
  | proj (owner : H) (field : Nat) (subject : BlockRaw H)
  | natLit (value : Nat)
  | strLit (text : String)

abbrev OpenBinder (H : Type) := H × BlockRaw H
abbrev Member (p : Nat) (r : List (AuxEntryAt SessionHead Placement)) := Fin p ⊕ Fin r.length

inductive FieldExit (H : Type) (p : Nat) (r : List (AuxEntryAt SessionHead Placement)) where
  | ordinary
  | recursive (target : Member p r) (indices : List (BlockRaw H))
```

For the following definitions fix `index : H → Nat`, `C : Cells H`, and `rows : H → Option (RowView H)`. Write `N e := C.node (index e)`. An implicit tree variable has type `BlockRaw H`, and an implicit handle has type H. The indices of `TreeAt` are the physical handle and its open tree. The same constructor name on the two sides refers to the corresponding `NodeView` and `BlockRaw` constructors.

```lean
inductive TreeAt : H → BlockRaw H → Prop where
  | bound : N e = some (.bound i) → TreeAt e (.bound i)
  | free : N e = some (.free x) → TreeAt e (.free x)
  | sort : N e = some (.sort l) → TreeAt e (.sort l)
  | const : N e = some (.const n us) → TreeAt e (.const n us)
  | app : N e = some (.app f x) → TreeAt f F → TreeAt x X → TreeAt e (.app F X)
  | pi : N e = some (.pi a b) → TreeAt a A → TreeAt b B → TreeAt e (.pi A B)
  | lam : N e = some (.lam a b) → TreeAt a A → TreeAt b B → TreeAt e (.lam A B)
  | letE : N e = some (.letE a v b) → TreeAt a A → TreeAt v V → TreeAt b B →
      TreeAt e (.letE A V B)
  | proj : N e = some (.proj n i x) → TreeAt x X → TreeAt e (.proj n i X)
  | natLit : N e = some (.natLit n) → TreeAt e (.natLit n)
  | strLit : N e = some (.strLit s) → TreeAt e (.strLit s)

def apps (f : BlockRaw H) (xs : List (BlockRaw H)) := xs.foldl .app f

def spine : BlockRaw H → BlockRaw H × List (BlockRaw H)
  | .app f x => let (h, xs) := spine f; (h, xs ++ [x])
  | x => (x, [])

def ExposeStep (x y : BlockRaw H) : Prop :=
  (∃ A b v rest, spine x = (.lam A b, v :: rest) ∧ y = apps (substOne b v 0) rest) ∨
  (∃ A v b rest, spine x = (.letE A v b, rest) ∧ y = apps (substOne b v 0) rest) ∨
  (∃ n us rest d v hints V V', spine x = (.const n us, rest) ∧ rows n = some d ∧
    d.kind = .definition v hints ∧ d.unsafeFlag = false ∧ d.partialFlag = false ∧
    us.length = d.params.length ∧ TreeAt v V ∧ DeltaCopy C d.params us V V' ∧ y = apps V' rest)

def gadgetArg (unary binary : H → Bool) : BlockRaw H → Option (BlockRaw H)
  | .app (.const n _) a => if unary n then some a else none
  | .app (.app (.const n _) a) _ => if binary n then some a else none
  | _ => none

inductive Unannotates (u b : H → Bool) : BlockRaw H → BlockRaw H → Prop where
  | done : gadgetArg u b x = none → Unannotates u b x x
  | strip : gadgetArg u b x = some y → Unannotates u b y z → Unannotates u b x z

inductive FieldWalk (Avoid Indep : BlockRaw H → Prop) (u b : H → Bool) :
    H → BlockRaw H → List (OpenBinder H) → H → BlockRaw H → Prop where
  | done : TreeAt e x → FieldWalk Avoid Indep u b e x [] e x
  | expose : ¬ (Avoid x ∧ Indep x) → TreeAt e x → TreeAt e' y → ExposeStep x y →
      FieldWalk Avoid Indep u b e' y qs k z → FieldWalk Avoid Indep u b e x qs k z
  | peel : ¬ (Avoid (.pi A B) ∧ Indep (.pi A B)) → N e = some (.pi a body) →
      TreeAt a A → TreeAt body B → Avoid A → Indep A → Unannotates u b A A' →
      TreeAt e' (substOne B (.free i) 0) →
      FieldWalk Avoid Indep u b e' (substOne B (.free i) 0) qs k z →
      FieldWalk Avoid Indep u b e (.pi A B) ((i,A') :: qs) k z
```

All displayed relations carry the fixed arguments they use. `DeltaCopy` is the pointwise `RawLvlMap` of Instantiate.lean:189ff under the views, with the level relation `∃ vals, List.Forall₂ (LvlEval C.level) us vals ∧ LevelMapped C.level ps us vals l l'` at each pair of corresponding level handles. `LvlEval`, `LevelSubst` and `LevelInst` in that definition retain the parameter handles and operate on the views at `index l`. Use this level relation when comparing source-anchored IH trees. `u` recognizes the two resolved slots for outParam and semiOutParam and `b` those for optParam and autoParam. Retain a slot only when its occupied safe total definition has one universe parameter p and its value is λ (Sort p), bound 0 for a unary gadget or λ (Sort p), λ A, bound 1 for a binary gadget. The domain A is unrestricted. A missing or rejected slot contributes nothing. Invert the return of `unannotated` to supply the negative guard of `done` at the final tree. The weaker reflexive constructor of the layered `Unannotates` alone cannot supply it.

Use the checker’s fresh local at each peel. The list consisting of the parameter IDs, preceding field IDs and peeled argument IDs has no repeats, and each argument annotation refers only to the surrounding context and previous IDs. Carry these conditions on the chosen walk and quotient the closed output by renaming of its fresh IDs. The input field is already opened at the preceding field locals.

For `.ordinary`, require `Avoid tail ∧ Indep tail`. The presentation is `bindRaw false args tail`. For `.recursive target indices`, require that the spine of `tail` is the constant at the expanded member `target`, at the shared level handles, applied to the parameter locals followed by exactly `indices`. Require the member's index arity, avoidance of the active family slots for each index, and independence from earlier recursive fields. Store the exit alongside this walk even when Rust returns `None` and drops its local list. Those locals still have witnesses in the returned loop derivation.

The physical witnesses are the occupied handles of `PosWalk` (Positive.lean:64–84), strengthened by inverting the loop guards, the gadget loop’s stopping test and the fresh-local equation. Set `Avoid` to absence of the expanded family slots in the occurrence test, including projection owners and literal-support names in the structural name map. Set `Indep` to absence of the free IDs of earlier recursive fields. Both tests inspect the entire tree.

On an ordinary exit, retain the clean terminal tree and every domain already peeled. Closing the accumulated argument locals recreates a Π telescope over that tree. Use the definition equality from each exposure in reverse order, under the binders traversed. This gives the conversion between the written field domain and a presentation independent of all earlier recursive fields. On a recursive exit the remaining tree has exactly the active head, the shared universe parameters in order, the shared parameter locals in order, and the prescribed number of target indices. Every target index is active-free and independent of earlier recursive fields. The proof of the typed exchange must apply the stable partition to the *clean presentation*, then transport its relationship with the original field by these conversions. A cleanliness test on the last expression visited does not prove that the original expression was syntactically clean.

## Container specialization and replacement

Use the following two graphs for the syntax shared by the refinement and theory. `P : List (OpenBinder H)` is the outer parameter telescope opened by `Nested::new`. At earlier positions its domains may mention the preceding parameter locals. `apps` folds to the left. `openPis` consumes one literal Π per supplied argument, substituting it capture-avoidantly in the remaining body at each step. An empty argument list returns the input tree.

For the scope operations below, `mapVars onBound onFree depth e` replaces each bound index i by `onBound depth i` and each free ID j by `onFree depth j`. Rebuild app, lam, pi, let and proj on their transformed children, incrementing depth by one only in a binder body. Sort, constant and literal nodes copy through. This traversal includes binder domains and a let’s value. The arithmetic on bound indices is natural-number arithmetic. `abstractOne` is used on trees opened at all enclosing binders, so the input has no unbound de Bruijn indices at its root.

```lean
def shift (v : BlockRaw H) (n : Nat) :=
  mapVars (fun d i => .bound (if i < d then i else i + n)) (fun _ x => .free x) 0 v

def substOne (body v : BlockRaw H) (depth : Nat) :=
  mapVars (fun d i => if i < d then .bound i else if i = d then shift v d else .bound (i-1))
    (fun _ x => .free x) depth body

def abstractOne [DecidableEq H] (x : H) (body : BlockRaw H) :=
  mapVars (fun _ i => .bound i) (fun d j => if j = x then .bound d else .free j) 0 body

def bindRaw [DecidableEq H] (lambda : Bool) (xs : List (OpenBinder H)) (body : BlockRaw H) :=
  xs.foldr (fun (x,A) e => (if lambda then BlockRaw.lam else BlockRaw.pi) A (abstractOne x e)) body

def openPis : BlockRaw H → List (BlockRaw H) → Option (BlockRaw H)
  | t, [] => some t
  | .pi _ body, v :: vs => openPis (substOne body v 0) vs
  | _, _ :: _ => none

def SpecializeMember [DecidableEq H] (P : List (OpenBinder H)) (psC us : List H)
    (ds : List (BlockRaw H)) (stored specialized : BlockRaw H) : Prop :=
  ∃ levelCopy body, CopyContainerLevels psC us stored levelCopy ∧
    openPis levelCopy ds = some body ∧ specialized = bindRaw false P body
```

`CopyContainerLevels` traverses `BlockRaw` like `RawLvlMap`, comparing every output universe tree with the chosen copy function at that position after decoding through the level and name cells. Use the level-subtree reconstruction in “Statement amendments”. This operation specializes the two container types in discovery. Ordinary δ exposure has its separate `DeltaCopy` relation.

Here `stored` is the stored type of the member or of its constructor at the predecessor placement. Read it with that row's cells. `ds` are the registry key's parameter trees opened at the free IDs of `P`; their order is the container's parameter order. Substitute levels **before** introducing `ds`, which already use the outer block's universes. `CopyContainerLevels` is the graph of the nested-copy operation and carries its substitution law in `Metalean.Level`. Use the formula once for the former and once for each constructor with its own stored type and universe parameter list. A successful `check_formers_and_domains` returns the typed type and the index telescope in the predecessor for **every** expanded former, including these auxiliary formers. Its specialized constructor body is the input to replacement. The old constructor's written field ordinal is preserved: consume the literal container parameter prefix, follow the remaining literal field Πs, and identify the final family-application spine. Universe and parameter substitution preserve those Π constructors and the constant at the head of the result. Replacement recurses into each Π domain and body while preserving each outer Π. This gives the written field bijection on each auxiliary member; the predecessor decoration separately gives its positional bijection.

The FIFO expression step carries the rewritten output tree. Call the graph `ReplaceBodyAt containers primary privAt litSupport np lsB cb e σ out τ`, with `σ`, `τ` the registry and queue before and after. Opening the primary constructor's parameter prefix at `P` supplies `e` with `cb = 0`. Open the same prefix on a specialized auxiliary constructor when its FIFO work item is visited. A family occurrence or private head in `out` uses its declared slot or abstract member index. Compare the latter with concrete nodes through an injective map from the registry indices to the fresh private slots. The graph has these equations.

- On a hit decompose the spine into the container constant, its parameter prefix `ds` and its remaining arguments `as`. Use the existing registry entry for that public member, or allocate all siblings contiguously and select its member ordinal. Return `apps (apps (privateFamily a blockLevels) (P.map (fun b => free b.1))) as`, with the same trailing argument trees. A hit stops this traversal at the whole spine. The queued work consists of the siblings' specialized constructor bodies, in order.
- On a miss, visit application children left to right, binder domain then body, or let type, value then body; increment the local depth only in the binder body. At a projection visit its subject and copy the owner and field. Other leaves copy through. Each successor traversal receives the registry and queue returned by the preceding child. Rebuild the node from the returned children. There is one relation: discovery is this run, and its outputs are part of it.
- For each complete constructor return `bindRaw false P out` as its expanded type, paired with the original submitted type or its named `SpecializeMember` source. Preserve the ordinal even for constructors with zero fields. Shared parameter annotations on this reclosure come from the first former. The submitted constructor's own parameter domains have a separate conversion at the shared locals. In the zero-auxiliary branch generation uses the original constructors, so this conversion is required even if replacement found no hits.

The states are `σ, τ : List (AuxEntryAt Hd Pl) × List (List (DExpr Hd))`, for a head type `Hd` and a placement type `Pl`, the heads of the primary families are `primary`, the head of the private family of allocation ordinal `a` is `privAt a`, and `lsB` are the block universe trees. In the session `Hd` is `SessionHead`, `primary` is the decoded primary names as `.name`, and `privAt` is `.priv`; the actual fresh spelling `priv a` of a private family is injective on allocated ordinals, is no primary name and names no row of the predecessor, and a name slot of the block's arena reads as `.priv a` exactly when its name is `priv a` for an allocated `a` (`sessionPrivHead`), which is how the expanded roots and the restoration maps are decoded. Define `privApp cb a tail := (List.ofFn (fun j : Fin np => DExpr.bound (cb + (np - 1 - j.val))) ++ tail).foldl .app (.const (privAt a) lsB)`. Here cb counts binders below the outer parameter prefix in the **closed** body. Opening the prefix sends those bound occurrences to the free IDs of P as in the hit equation above.

```lean
def ContainerHit (reg : List (AuxEntryAt Hd Pl)) (e : DExpr Hd) (hd : Hd) (ls : List RawUniv)
    (args : List (DExpr Hd)) (ci : ContainerAt Hd Pl) : Prop :=
  e.spine = (.const hd ls, args) ∧ containers hd = some ci ∧ ls.length = ci.nlevels ∧
    ci.nparams ≤ args.length ∧
    ∃ d ∈ args.take ci.nparams,
      d.Mentions (fun x => x ∈ primary ∨ ∃ a, a < reg.length ∧ privAt a = x) litSupport

inductive ReplaceBodyAt : Nat → DExpr Hd → RunState Hd Pl → DExpr Hd → RunState Hd Pl → Prop where
  | existing : ContainerHit σ.1 e hd ls args ci →
      (args.take ci.nparams).mapM (DExpr.abstractParam np cb 0) = some absDs →
      (a : Fin σ.1.length) → σ.1[a].key = ⟨ci.occ, ci.sortIdx, ls, absDs⟩ →
      ReplaceBodyAt cb e σ (privApp cb a.val (args.drop ci.nparams)) σ
  | allocate : ContainerHit σ.1 e hd ls args ci →
      (args.take ci.nparams).mapM (DExpr.abstractParam np cb 0) = some absDs →
      (∀ ent ∈ σ.1, ent.key ≠ ⟨ci.occ, ci.sortIdx, ls, absDs⟩) →
      SiblingsAt ls ci absDs entries → ci.sortIdx < entries.length →
      ReplaceBodyAt cb e σ (privApp cb (σ.1.length + ci.sortIdx) (args.drop ci.nparams))
        (σ.1 ++ entries, σ.2 ++ entries.map (·.specializedCtorBodies))
  | app : (¬ ∃ hd ls args ci, ContainerHit σ.1 (.app f a) hd ls args ci) →
      ReplaceBodyAt cb f σ f' τ → ReplaceBodyAt cb a τ a' υ →
      ReplaceBodyAt cb (.app f a) σ (.app f' a') υ
  | pi : ReplaceBodyAt cb A σ A' τ → ReplaceBodyAt (cb+1) B τ B' υ →
      ReplaceBodyAt cb (.pi A B) σ (.pi A' B') υ
  | lam : ReplaceBodyAt cb A σ A' τ → ReplaceBodyAt (cb+1) B τ B' υ →
      ReplaceBodyAt cb (.lam A B) σ (.lam A' B') υ
  | letE : ReplaceBodyAt cb A σ A' τ → ReplaceBodyAt cb v τ v' υ → ReplaceBodyAt (cb+1) B υ B' ω →
      ReplaceBodyAt cb (.letE A v B) σ (.letE A' v' B') ω
  | proj : ReplaceBodyAt cb x σ x' τ → ReplaceBodyAt cb (.proj n i x) σ (.proj n i x') τ
  | leaf : (e is a bound index, a sort, a literal or a constant) → ReplaceBodyAt cb e σ e σ
```

`ContainerHit` is the guard: the head is a container at its full level arity with at least its parameters, and one of those parameter arguments mentions a primary head or the head of an already allocated private family. `Mentions` holds at a constant or a projection owner that is such a head, and at a natural-number or string literal when the guard's observation `litSupport` of that literal's supporting spellings gives such a head; this is `has_occ` with `literal_has_occ` (inductive.rs:38–83, called at :2515). The same guard decides a hit and, negated, a miss at an application. `SiblingsAt` allocates every sibling of the container contiguously: sibling `j` has the key of its own placement and sort at the same levels and parameter trees, and each of its constructor bodies is the stored constructor with its container parameters peeled, the nested level copy applied, and then the parameter trees substituted. Successful abstraction means that no variable bound below the outer parameter prefix escapes into a parameter argument: under d binders internal to that argument it has no bound index in [d, d+cb). After opening P the argument has no loose bound index, exactly the zero short-bound test at inductive.rs:2516–2518. In `existing` the selected entry is the membership witness. In `allocate` the whole new group is retained. `ReplaceCtorsAt` extends the step to the constructors of one work item with an output list of equal length, and `ReplaceQueueAt` to the FIFO run with one such list per popped item, ending at an empty queue. The result retains an output at every primary and auxiliary constructor ordinal. Uniqueness of the selected existing ordinal uses unique full specialization keys in the reachable registry, established on allocation from the fresh-key test, the simultaneous sibling group and the predecessor's distinct sibling coordinates.

For comparing a restored constructor *body* with the source, the induction on `ReplaceBodyAt` substitutes each private family's public template at the restored parameter arguments and reapplies the trailing spine. At a hit the block parameters are precisely the locals in `P`; the template substitution recovers `ds`. At a miss use the induction on the children and commutation of substitution with binder opening. This comparison concerns bodies below the shared parameter prefix. For generated recursor types and rules use the actual `restore_binders` equation: open exactly the first `P.length` Πs or λs, restore the body, and close with the recorded parameter domains. A private constructor uses its own old constructor name and the *container's* universe vector; a private recursor uses its numbered public name and the *recursor's* supplied universe vector.

## Inference at a stage

Formers are checked in the predecessor. For each eligible diagram in `BlockArm`, specialize these checks to its `EnvWF`, `CatOK` and `CutSem`, and the predecessor's public table. The results are readings of the submitted former types, including any WHNF steps used to find the binders, and convertible types for the constructor parameter domains at the same shared locals. The constructor phase may then introduce families as temporary axioms of these well-formed signatures. Instantiate the family-axiom construction separately for the public formers and for the expanded private vector. The predecessor signatures available in each instantiation are the same; the newly declared heads and their number differ.

The constructor evidence records typing at each binder and of the complete original type. It also records the positive traversal of the expanded type and the conversion justifying the returned shape. An occurrence checked after private generation is read under the public family-only table. Transport the family-axiom results into `stageFRules` through substitution of the family heads. The construction of `InductiveBlockWF` uses these results before extending the logical environment. In particular a type inference result under a completed unrestricted environment cannot be used to justify its own formation.

For constructor and recursor generation retain the terms of the successful construction in a presentation over the public or private head indices, including their binder annotations. Where a checker result is interpreted in the logical inductive extension, its head rules are those of that stage: families in `F`, families and constructors in `C`, and those plus ruleless recursors in `R₀`. A derivation under unrestricted rules cannot simply be reindexed to one of these rule sets. Derive the generator's restricted typings from its typed operands and the construction of each term, or establish that a projected checker derivation used only the permitted rules. Equality of the physical stores alone supplies no such derivation.

### Constructor support and reserved names

For a primary member at level zero with one constructor and no indices, retain the following specialization of the expanded constructor evidence. For each written field g, let S contain the earlier field locals occurring in its opened domain and close S under the written annotations and let values of its members. Keep the parameters and the members of S in original order. In that context supply the chosen reading of the written domain at its inferred sort, its exposure conversion, the telescope typing of any peeled arguments, and the typed terminal ordinary or recursive presentation. Supply the same items for each member of S at its own earlier prefix in S. Weakening these items into the full context gives the chosen representatives used to build the block, up to renaming and the stated typed context conversions. Choose each field representative once in its least such prefix and reuse its weakening wherever its prefix is contained in another. This consistency is needed because `mentions` is a test of the chosen syntax. In a nested block relate the support used for an expanded primary field to that of its *public written* source. A replacement hit adds the shared parameters and retains the trailing arguments, and each argument in a registry template is taken from the original occurrence. No extra earlier constructor field is introduced by this operation.

For a qualifying constructor placement o, use the session interface’s `RawUses o f ↔ SrcFieldMentioned W f`. Here W is the chosen **written** telescope. In the sub-telescope on the support of g, including recursive members, retain the conversion between its written domain and the positional domain at the corresponding field variables. Use the distinct typing over the ordinary support after collapse to prove `PropProjMotiveOKStable`. At each target of an environment map, first map the positional typings and then substitute the target projections. The signed `TelescopeProjOK` supplies exactly the earlier raw uses to the query-boundary projection companion.

Fix the indices of `SupportEv` as follows. Number fields by written position. Define `direct g j` by occurrence of the free ID of field j in the domain of g opened at the public constructor locals, before removing annotations. Include the value at a let-local if the opened scope has one. Define `S g` as the transitive closure of these edges starting at g, excluding g itself. Every edge goes to a smaller position. For `g : Fin nf` the elements of `S g` form an increasing list L of `Fin g.val`. For `a ≤ L.length` use the thinning `thin a : Fin (np+a) → Fin (np+g.val)` which fixes parameters and sends np+i to np+L[i].val. On the telescope entries use its prefix restriction at that element. Carry one telescope on the selected positions in each of the public and expanded family-axiom worlds, built from the same chosen representatives at their own support. Renaming each entry by the prefix thinning equals the designated full entry. For the domain of g the corresponding equation uses `thin L.length`. For a recursive exit extend that thinning by the identity on the subsequent argument variables before comparing domains and indices. For h in `S g`, `S h ⊆ S g` by transitivity, so its independent choice weakens to the prefix before h in L. Run S2 and the written-to-positional comparison on these two telescopes, retaining the conversion in the written prefix for the session constructor row.

For elimination set `k := p + registry.length`, `C := constructors.flatten` of the expanded group in family-major order, `retIndices c` to the opened index suffix of its return spine, and `fieldId c g` to its g-th written field local. The syntactic fixed-field predicate and the elimination evidence are

```lean
def Fixed c g := BlockRaw.free (fieldId c g) ∈ retIndices c
def EliminationEv := onlyProp = false →
  (1 < k → Level.one ≤ fe.level) ∧
  (k = 1 → Level.one ≤ fe.level ∨ C = [] ∨
    ∃ c, C = [c] ∧ ∀ g, Fixed c g ∨ fieldLevel c g = .zero)
```

The check in `has_unfixed_data_field` searches the entire argument spine for the exact opened field handle. The parameter prefix contains only distinct parameter locals, so a match there with a field local is impossible. Success of `is_prop` on its unannotated annotation identifies its field level at the generic universe assignment.

For each installed row at a reserved spelling record the successful validator's shape result. For a former this gives its safety and nonpartiality, universe arity, parameter and index counts, the singleton mutual list and the ordered constructor names. For a constructor it gives its parent spelling, safety, universe arity, parameter and field counts. The validator also compares the row type tree with the tree built by `expected_type` under that row's own universe parameters. The shared parameter placeholder for a one-universe signature is its own parameter handle. Transport the compared trees through the term-store frame; identify reserved unquoted component spellings using the name-table invariant. Use the complete list of checked rows when the new head supplies Nat, Bool or Eq. The absence of auxiliary motives follows from discovery on those canonical constructor trees. These are inputs from `validate` and the package checks to the theory's proof of `Reserved`.

## Generated operations

```lean
structure GeneratedMember (H : Type) where
  name : H
  universes : List H
  type : BlockRaw H
  owner : H
  nparams : Nat
  nindices : Nat
  nmotives : Nat
  nminors : Nat
  k : Bool
  rules : List (H × Nat × BlockRaw H)

abbrev GeneratedPackage (H : Type) := List (GeneratedMember H)
```

`GenerateViews` is the graph of the following term construction on the opened binder lists. It is indexed by the primary count and registry, the two universe vectors (block and recursor), ordered family and constructor names, per-member index binders, each constructor's return indices, and its fields and walk exits. Its output is a `GeneratedPackage H` ordered by `Sum.elim Fin.val (fun a => p + a.val)` on `Member p r`. Use a fresh local ID when a binder enters a telescope. Results after binding are invariant under a simultaneous renaming of those local IDs. The input equation for opening a recursive shape substitutes the generator's parameter and prior-field locals into the closed shape from the positive walk. The fresh argument binders are taken from the reopened shape, in order. This equation is needed when the checking and generation engines use different local IDs.

The generator is a function on the binders returned by reopening those shapes. Use the records below, with the fresh IDs of generator locals in all domains, indices and targets. Every constructor `c` in a member’s list belongs to that member; `c.minorId` denotes its own global minor. Using that ID directly avoids any default for an out-of-range global index.

```lean
structure GenIH (H : Type) (k nf : Nat) where
  field : Fin nf
  target : Fin k
  args : List (OpenBinder H)
  indices : List (BlockRaw H)
  ihId : H

structure GenCtor (H : Type) (k : Nat) where
  name : H
  fields : List (OpenBinder H)
  resultIndices : List (BlockRaw H)
  ihs : List (GenIH H k fields.length)
  minorId : H

structure GenSort (H : Type) (k : Nat) where
  family : H
  recName : H
  indices : List (OpenBinder H)
  majorId : H
  motiveId : H
  ctors : List (GenCtor H k)

def vars (bs : List (OpenBinder H)) : List (BlockRaw H) := bs.map (fun b => .free b.1)

def GenerateViews [DecidableEq H] (P : List (OpenBinder H)) (sorts : Fin k → GenSort H k)
    (blockLevels recLevels recNames : List H) (elim : H) (kFlag : Bool) : GeneratedPackage H :=
  let ids := List.ofFn (fun j : Fin k => j)
  let major := fun j =>
    ((sorts j).majorId, apps (.const (sorts j).family blockLevels) (vars P ++ vars (sorts j).indices))
  let M := ids.map fun j =>
    ((sorts j).motiveId, bindRaw false ((sorts j).indices ++ [major j]) (.sort elim))
  let fx := fun (c : GenCtor H k) (h : GenIH H k c.fields.length) =>
    apps (.free c.fields[h.field].1) (vars h.args)
  let minor := fun j (c : GenCtor H k) =>
    let cv := apps (.const c.name blockLevels) (vars P ++ vars c.fields)
    let target := apps (.free (sorts j).motiveId) (c.resultIndices ++ [cv])
    let hs := c.ihs.map fun h =>
      (h.ihId, bindRaw false h.args (apps (.free (sorts h.target).motiveId) (h.indices ++ [fx c h])))
    (c.minorId, bindRaw false (c.fields ++ hs) target)
  let m := ids.flatMap fun j => (sorts j).ctors.map (minor j)
  let pre := P ++ M ++ m
  let rule := fun (c : GenCtor H k) =>
    let hs := c.ihs.map fun h =>
      bindRaw true h.args (apps (.const (sorts h.target).recName recLevels)
        (vars pre ++ h.indices ++ [fx c h]))
    (c.name, c.fields.length, bindRaw true (pre ++ c.fields) (apps (.free c.minorId) (vars c.fields ++ hs)))
  ids.map fun j =>
    let s := sorts j
    { name := s.recName, universes := recNames, owner := s.family, nparams := P.length,
      nindices := s.indices.length, nmotives := k, nminors := m.length, k := kFlag,
      type := bindRaw false (pre ++ s.indices ++ [major j])
        (apps (.free s.motiveId) (vars s.indices ++ [.free s.majorId])),
      rules := s.ctors.map rule }
```

`recNames` in this function are universe parameter names. `recLevels` are their corresponding level terms; recursor declaration names are the separate `GenSort.recName`. Each field vector comes from `ctor_fields` on that constructor with its generator parameter locals. Its entries are the unannotated **written** domains. Each element of `ihs` is selected by increasing written position from the nonempty shapes. Its reopened argument domains are unannotated, its target and index suffix come from the reopened terminal family spine. The following predicate relates the lengths to the former metadata and to the shape at each selected field. The latter is indexed by the member, constructor and written field, so two constructors with different argument counts at the same field ordinal are distinguished.

```lean
def Scoped (xs : List H) (d : Nat) : BlockRaw H → Prop
  | .bound i => i < d
  | .free x => x ∈ xs
  | .app f a => Scoped xs d f ∧ Scoped xs d a
  | .pi a b | .lam a b => Scoped xs d a ∧ Scoped xs (d+1) b
  | .letE t v b => Scoped xs d t ∧ Scoped xs d v ∧ Scoped xs (d+1) b
  | .proj _ _ b => Scoped xs d b
  | .sort _ | .const _ _ | .natLit _ | .strLit _ => True

def BinderScope (xs : List H) : List (OpenBinder H) → Prop
  | [] => True
  | (x,t) :: bs => Scoped xs 0 t ∧ BinderScope (x :: xs) bs

def genBinderIds (P : List (OpenBinder H)) (s : Fin k → GenSort H k) : List H :=
  P.map Prod.fst ++ (List.finRange k).flatMap fun j =>
    (s j).indices.map Prod.fst ++ [(s j).majorId, (s j).motiveId] ++
    (s j).ctors.flatMap fun c => c.fields.map Prod.fst ++
      (c.ihs.flatMap fun h => h.args.map Prod.fst ++ [h.ihId]) ++ [c.minorId]

def GenInputWF (P : List (OpenBinder H)) (s : Fin k → GenSort H k)
    (arity : Fin k → Nat)
    (shape : (j : Fin k) → (c : Fin (s j).ctors.length) →
      Fin ((s j).ctors[c].fields.length) → Option Nat) : Prop :=
  let ps := P.map Prod.fst
  (genBinderIds P s).Nodup ∧ BinderScope [] P ∧ ∀ j,
    (s j).indices.length = arity j ∧ BinderScope ps (s j).indices ∧
    ∀ ci : Fin (s j).ctors.length,
      let c := (s j).ctors[ci]
      let fs := c.fields.map Prod.fst
      BinderScope ps c.fields ∧ c.resultIndices.length = arity j ∧
      (∀ e ∈ c.resultIndices, Scoped (ps ++ fs) 0 e) ∧
      c.ihs.map GenIH.field = (List.finRange c.fields.length).filter
        (fun f => (shape j ci f).isSome) ∧
      ∀ h ∈ c.ihs,
        let prefix := ps ++ fs.take h.field.val
        shape j ci h.field = some h.args.length ∧ BinderScope prefix h.args ∧
        h.indices.length = arity h.target ∧
        ∀ e ∈ h.indices, Scoped (prefix ++ h.args.map Prod.fst) 0 e

theorem GenerateViews_closed [DecidableEq H]
    {P : List (OpenBinder H)} {s : Fin k → GenSort H k} {arity shape}
    (h : GenInputWF P s arity shape) (us vs ns : List H) (u : H) (flag : Bool) :
    ∀ m ∈ GenerateViews P s us vs ns u flag,
      Scoped [] 0 m.type ∧ ∀ r ∈ m.rules, Scoped [] 0 r.2.2
```

Induct on the variables closed by `bindRaw`. Abstracting a fresh ID under d binders replaces exactly that ID by index d, and the enclosing Π or λ binds it. Apply this first to each recursive argument telescope, then to the minor or rule prefix, and finally to the member type. Each annotation is scoped before its binder. The length equations follow from `motive_info`, `ind_app` and the length test in `minor_premise`. Distinct introductions follow from `Checker::local` appending to the same generator checker's local table. Reusing an opened variable as a parameter or preceding field in `minor_premise` makes no new introduction.

In the following equations a list in application position denotes left-associated application; a binder list in Π or λ position denotes `Bind.bindRaw` over the ordered pairs of local ID and annotation. For member `j`, write `Xj` for its index binders and let `zj` have annotation `Fj.{blockLevels} P Xj`. The motive binder `Mj` has annotation `Π Xj zj, Sort elim`. For constructor `c` of `j` with written fields `f` and return indices `is`, its minor binder has annotation `Π f ihBinders, Mj is (c.{blockLevels} P f)`. Take one IH binder at each selected field, with annotation `Π x, Mtarget indices (f[k] x)` in that field's argument context. Member `j`'s recursor has type `Π P M m Xj zj, Mj Xj zj`. Its metadata counts the lengths of those same lists; its universe names are the block's names prefixed by the fresh elimination parameter exactly when large elimination is selected. In the generated group `k` is the result of the singleton, zero-level, single nullary constructor test. Restoration maps this metadata's names, recursor type, rule labels and RHS trees by the same registry. Compare the public output with the installed rows by tree decoding in the return cells, including the actual rule order.

For one rule write `P` for the parameter locals, `M` for the complete ordered list of motive locals, `m` for all minor locals and `f` for the written fields of this constructor. For a selected field at position `j`, let `x` be its argument locals, `i` its target indices at those locals, and `r` the recursor at its target. The two term constructors below use the universe vector of the generated recursor, left-associated application, and abstraction over each named list in its displayed order.

```text
ih(j) = λ x, r P M m i (f[j] x)
rhs   = λ P M m f, m[globalMinor] f (ih(j₀)) … (ih(jₖ₋₁))
```

In the first equation an empty `x` leaves the field itself as the major. In the second equation an empty list of recursive fields appends no induction hypotheses. `globalMinor` counts constructors of preceding primary and auxiliary members and then the preceding constructors of this member. It indexes the same minor in the generated type and in every rule. Close free locals simultaneously in each telescope. Under the IH's argument lambdas a public field at position `j` is read at de Bruijn offset `x.length + f.length - 1 - j`; the argument at position `k` is read at offset `x.length - 1 - k`. Apply restoration to the labels, types, domains, index arguments and recursive calls of private recursors. The equations relate actual cells to the output of this construction before conversion. They permit a separate theory proof of the rule's typed equality to the saturated redex.

### Comparing the installed package

Use `restoreExpr : BlockRaw H → Option (BlockRaw H)` with three finite maps from the registry. A private former maps to the saved public container applied at its stored levels and parameter arguments. A private constructor maps to the original constructor applied at the same levels and arguments as its parent. A private recursor maps to its numbered public recursor name. On a maximal constant spine, the recursor case replaces the head with this name at the spine’s own levels, restores every argument, and folds the application. In the former or constructor case require at least np arguments. Bind the stored template over P with λ, restore the np actual arguments, and substitute them successively into those np lambdas. Fold the restored surplus arguments onto that result. On any other head rebuild one node, applying `restoreExpr` to its term children in order; a projection keeps its owner and field. Recursion on the input tree size suffices: calls on a spine use strict subterms and the instantiated template is returned without another recursive call. Templates come from the public input and specialize only the shared parameter locals.

For a type or RHS, `restoreBinders P e` tests whether e starts with λ, opens exactly np successive Π or λ bodies at `vars P`, calls `restoreExpr` on the body and closes with `bindRaw` at that initial binder kind. For np = 0 this is simply restoration of the whole tree. Define `RestoreViews` by traversing the generated package in order: apply `restoreBinders` to the type and every rule RHS, replace the recursor name by its public name, the owner by the public container name on a private member, and any private rule label by its original constructor label. Retain the universe names, counts, flags and field arities. Use the identity map on the whole package when the registry is empty: no restored binder pass runs on that branch. `InstalledPackage q G` means that for each element G[j] the row at offset `p + indTotalCtors block + j` has that name, universe vector, recursor kind (owner, counts, k and ordered rule vector), a false unsafe bit and a false partial bit. Compare its type and each ordered RHS by `TreeAt index q.after`; compare each rule label and field count by equality. Require the exact row count including the prefix of formers and public constructors.

### The evidence passed to the arm

Fix `occ n := ⟨q.epoch, q.eventIdx, n⟩`. A primary family s uses `occ s.val`. Private family a uses `occ (q.rows.length + a.val)`, past every row of this record and distinct from every prior event by `CutWF`. The latter placements exist only for the expanded check. A named entry has the actual decoded family name at the check, that placement and safe bit true. Decode primary names at q.before and private names at q.after. Name freshness on the temporary declaration map and injectivity of structural name decoding give distinct names throughout the active lists.

```lean
noncomputable def namedTable (index : H → Nat) (V : TWorld)
    (rs : List NamedPlacement) (C : Cells H) : BindingTable H V.E V.pre where
  resolve := resolveAt rs (decodeName index C)
  support := supportAt rs fixedSpellings
  coord := V.coord
  indDecor := V.indDecor
  coordInj := V.coordInj
  seedPriv := V.seedPriv
```

Use the following recursion, with the same dependent result index as `axEnvAux` in the theory, §2. For `A : Fin n → Expr W.ζ ℓ 0` and `r : Fin n → NamedPlacement`, `axWorld 0 = W`. At step i set `V := axWorld i`, `e := Entry.axiom ((A i).map (famAxPrefix W.ζ ℓ i.val))`, and `axWorld (i.val+1) := V.snoc e (r i).occurrence (.const .axiom ℓ .here) rfl` (T7). Here i in a subscript ranges from 0 to n, and on the right is the corresponding element of Fin n. Induction gives `(axWorld i).E = axEnvAux W.E A i hi` at each index, and T8 gives the coordinate for the new row and the mapped coordinates and decorations for all old rows. Define `axiomTable W h C A r := namedTable index (axWorld n) (h.named index ++ List.ofFn r) C`. The checker version applies `onCoordinates` to resolve and support as in `TWorld.chk`; T5 gives the same readings. These definitions fix the following four tables.

| Table | World and named entries |
|---|---|
| `publicAxTable C` | `axiomTable W h C` at the p primary entries with types fe.A restricted to those entries. Its environment is X₀. |
| `expandedAxTable C` | The same recursion over all p+r entries in order at fe.A, with the private entries appended. Its environment is X. At r=0 it is the public table. |
| `familyStageTable` | In `E₁ := W.E.snoc (.inductive I)` take the T7 world for the first primary family at `.ind .here 0` (p>0), with `indDecor .here := some decor`; the proofs of coordinate injectivity and seed privacy are identical to T7. Apply T9 to the remaining primary family coordinates in ordinal order. Use `namedTable` at q.before on the old named entries followed by exactly these p entries. This realizes the five clauses of `FamilyStageTable`: name lookup is the two disjoint cases of T1, structural decoding at q.before is the signed name-handle relation, and support uses fixedSpellings. |
| `completedTable` | Extend that world by T9 for the constructor, primary recursor and public auxiliary recursor pairs of `StepBlock` in their displayed order. This is W₁. Take `W₁.pub index (h.snoc q) q.after`. G1 and G2 both use this table, with different typing rules. No private placement occurs in the named list or coordinate graph of W₁. |

The initial former check reads through `W.pub index h C`. Use the public and expanded axiom tables at the cells of the actual check, then extend the cells to q.after by T4′. For a restored or submitted reading at q.before shrink only along the rooted-cell hypothesis of T4″. Write `Located C := Σ e : H, {t : BlockRaw H // TreeAt index C e t}`. Terms created during generation are located in q.after, including the private terms of a restored map. For a submitted or prior tree require its original decoding in q.before or in its own row cells, respectively, and transport that decoding to q.after by cell extension.

Use the following dependent structure. Its constants and field predicates are specified below. Define `BlockSyntax` first, then `CheckedBlock`, then `BlockEvidence`; the display groups the external evidence before its components. In the structure `p = types.length`, `r = syntax.registry.length`, `k = p+r`, and `ℓ = syntax.universes.length`. Array notation `s,c,g` ranges over the corresponding finite indices, never over arbitrary natural indices.

```lean
structure BlockEvidence (index : H → Nat) (h : Cut H) (q : RecordView H) where
  np : Nat
  types : List (SubmittedFormer H)
  submission : q.submitted = .block np types
  safe : q.submittedSafe = true
  fresh : CutWF index (h.snoc q)
  nonempty : types ≠ []
  syntax : BlockSyntax index h q np types
  checked : ∀ (W : TWorld), EnvWF W.E → CatOK index h W → CutSem index h W →
    Nonempty (CheckedBlock index h q W syntax)

structure CheckedBlock (index : H → Nat) (h : Cut H) (q : RecordView H)
    (W : TWorld) (syntax : BlockSyntax index h q np types) where
  catalogue : ContainerCatalogueAt index (W.pub index h q.before) (sessionHdAt index h) (rowsAt index h)
    (sessionRowKey index h) (fun r => sessionHead index r.cells) syntax.containers
  fe : FormerEv W.E ℓ k
  np_eq : fe.np = np
  entry : (a : Fin r) → EntryEv fe a
  ctor : ∀ j c, CtorEv fe j
  pubCtor : ∀ s c, PubCtorEv fe s
  dims : fe.nidx = syntax.indexArities ∧
    (∀ j c, (ctor j c).nf = syntax.fieldCount j c) ∧
    (∀ s c, (pubCtor s c).nf = syntax.fieldCount (.inl s) c)
  support : ∀ s c, Qualifies fe s c → ∀ g, SupportEv fe (ctor (.inl s) c) (pubCtor s c) g
  supported : ∀ s c hq g, SupportTyped (support s c hq) g
  reads : ChosenReadings index W syntax fe entry ctor pubCtor
  restrictedReads : SupportReadings index W syntax fe ctor pubCtor support supported
  elimination : EliminationEv syntax.onlyProp fe ctor

theorem blockArm_of_evidence (fullInd : Bool) (ev : BlockEvidence index h q) :
  BlockArm index fullInd h q
```

The full and positional arms use the same `BlockEvidence`. The positional projection retains the decoration for the public redex type of the installed rule. Here `.inl s` in finite indexing abbreviates the primary inclusion in Fin k, and `.inr a` is the secondary inclusion. `Qualifies` is `fe.level = .zero ∧ nctors s = 1 ∧ fe.nidx (.inl s) = 0`. Use the theory’s §12 structures. The binder of ctor ranges over Fin k and Fin (syntax.nctors j); the binder of pubCtor ranges over Fin p and Fin (syntax.nctors (.inl s)). Form syntax.indexArities from the expanded former metadata and fieldCount from the expanded constructor vector. Transport g and the indices along dims before forming `SupportEv`. The table and finite bounds in the three dependent structures are fixed by these fields:

| `BlockSyntax` field | Type or defining relation |
|---|---|
| `universes, blockLevels, recUniverses, recLevels, elim, onlyProp, kFlag` | Ordered name/level vectors, elimination handle and booleans. The header’s ps is syntax.universes and the former checker has ck.en.params.val = syntax.universes by the clone and with_safety equations in generate_inner. This identifies the universe index of FormerEv with ℓ. Universes are the common signature vector, distinct by structural name; each parameter level reads that name. `recUniverses` is the block vector with its fresh elimination name prefixed exactly for unrestricted elimination. `elim` is zero or this first parameter. `kFlag` is the test of one expanded sort, result level zero, one constructor and zero fields. |
| `containers, registry, outss, queueRun` | Prior catalogue by head, ordered entries, the expanded bodies and the FIFO derivation above, `ReplaceQueueAt containers (primaryNames.map .name) SessionHead.priv sessionLitSupport np lsB [] seeds outss registry`. At its input reg = [] and each seed work item is the list of the member’s submitted constructor bodies after peeling exactly np literal Πs, decoded by structural names. Its final queue is empty. Keep the concrete injective private slot/name assignment `priv` with its freshness, the specialization of each container former and constructor, and the saved public parameter-prefix application at each allocated entry. |
| `former, pubRoot, expandedRoot, P, fields, ret, walks` | Located former types for all k members; public and expanded constructor roots in family-major order. Each expanded constructor is its FIFO output reclosed at P, or the original root on empty registry. Open its literal telescope as in `check_ctor`; store each field’s ID, written domain and unannotation, and the terminal member spine at the shared levels and parameter variables. `walks j c g` carries a `FieldWalk` at that opened domain, a valid exit and its binder freshness. Its recursive shape is the closure of the terminal spine over parameters, preceding fields and argument binders. Every result index avoids the active members and all recursive fields. |
| `genP, genSorts, generated, restored, installed` | Generator locals and per-member `GenSort`s in expanded order. Reopening the stored shape at genP and the preceding generated fields gives exactly the selected field target, argument domains and indices. The family telescope opens at genP by the successful former WHNF steps, the fields by literal Π opening and unannotation. `generated = GenerateViews …`, the successful restoration yields `restored`, and `InstalledPackage q restored` holds. |
| `header, metadata, reserved` | Names in q.rows are the ordered formers, constructors and restored recursors. The prefix rows have the submitted name, universe list and type handle, the exact former or constructor kind from `install_inductive_metadata` and `declare_constructors`, and false safety and partial bits. For every primary record store its ordered constructor-name list, parent, index arity, common parameter count, mutual list, result and index level handles, recursive and reflexive bits, and registry length. A false recursive bit implies empty registry and no recursive exit. At a reserved spelling record the exact kind and signature comparisons specified in “Constructor support and reserved names”. |

`ChosenReadings` is the conjunction over the following projections, each at the **named** representative in `CheckedBlock`. Use `ExprDenotes` with K = .all in the stated well-formed environment, at the ordered universe parameters, and the local telescope of the opened binders. On a free ID the free map returns the variable at its designated position. On a closed root take the empty context and free map. Require the bound and level witnesses of §12 and the listed equality between the syntax and semantic dimensions. For a projection in a chosen reading retain the `TelescopeProjOK` in the world of the reading, and identify its owner, seed and decoration as images of the predecessor. R1 and R2 descend the generic certificates at the chosen levels into the predecessor. L8 uses that derived certificate. The hidden receiver typing may use current parameters and local variables.

| World | Located expressions and their required readings |
|---|---|
| W.E | `former j ↦ fe.A j`; opened parameter and index domains ↦ the successive entries of fe.params and fe.indices after the reported WHNF and annotation conversions; result and per-index sort levels ↦ the checked levels. |
| Public family axioms | `pubRoot s c ↦ (pubCtor s c).ty`, written parameter/field domains ↦ its cparams and W, unannotated local domains ↦ Wu, return indices ↦ its isW. Compare each W domain with the local’s annotation in the prefix of Wu by ann_conv. Assemble the literal reading under the written prefix by context conversion. For entry a the key’s container occurrence resolves to the older head and sort of `entry a`; its universe arguments read as us and its parameter arguments at P as d. Locate the whole saved application at the same terms with the typing occ_typed. |
| Expanded family axioms | `expandedRoot j c ↦ (ctor j c).ty`, written field domains ↦ Φw, unannotated local annotations ↦ Φ, result indices ↦ is. The field’s sort check, ann_conv and exit conversion use the preceding local context Φ. For an ordinary exit require the denotation of the reclosed tree as O; its typing follows from the exposure conversion at the written sort. For a recursive exit the domains at successive binder depths read as Δ, target ordinal agrees with t, and each index reads as κ at the full argument prefix. Carry the original and unannotated domain readings and their conversions at each peeled Π. |
| Supported prefixes | `SupportReadings` requires the same located domains, walk and return components for the field exit at the two restricted prefixes wherever that field's support item is defined. Use ann_conv for each retained member in that member’s own support to convert the unannotated prefix into the written prefix. The return components here are the indices of its recursive exit. It further requires the renamed representatives to be the full readings at the same positions, and identifies the raw field-dependency sets by the opened free-ID tests. |

To prove `blockArm_of_evidence`, introduce the arbitrary D, hh, old cut hypotheses and fresh-cut condition of `BlockArm`. Specialize `ev.checked` to `D.world h hh` using exactly the old environment well-formedness, catalogue and coupling. Apply S1–S3, the constructor collapse, the typed exchange and G1–G4 of the theory to these data. Its successor construction at this occurrence produces `ArmGoal`. Keep the certified step `StepBlockC` before projecting to either arm. Its chosen staged readings use `ExprDenotesC`: for each projection retain the generic selector at its chosen levels in the predecessor, with the owner, seed and decoration mapped to the stage. The [module interface](module-interface.md#evidence-plans-external-sources-and-replay) calls for these certificates to survive transport to the selected source. This certified step is a paper specification. No Lean declaration states this step, and neither `kernel_sound` nor `kernel_sound_dag` assumes or proves it. For the positional projection type the installed RHS at the public-order redex using the same decoration and typed exchange.

## From a generated tree to the two rule judgments

Use one successful expanded walk per written field. At a primary constructor the stable partition of these fields gives the positional ordinary and recursive field lists. At an auxiliary constructor the positional fields are **the predecessor container's fields** at the registry entry's levels and parameter readings. Use that container's installed permutation for the field variables. The expanded walk chooses the fields that receive IHs in this specialization. A container's originally ordinary parameter field can receive an IH. Record its position by applying the inverse container permutation to the written position. Prove that the selected positions are distinct and that sorting them by the forward permutation gives precisely the generator's ordered IH list. This establishes the indexing by `publicIhCoreIdx` for both sorts of member.

1. In stage `C`, build the reading of `Π P M m Xj zj, Mj Xj zj` in binder order. Use the transported former readings for the parameter, index and major binders. For each minor, instantiate the two substitutions of `TypedFieldExchange` at the recursor universes and weaken them across the motive and preceding minor binders. They type the field variables at the positional constructor's successive domains and carry its target indices into the written context. For a primary constructor, `ctorDF` uses those typings, the formation of the ordinary and recursive field domains, and formation of the result family. For an auxiliary constructor use the *old* constructor with the registry levels and parameter applications. Saturating its public constructor specification applies the old permutation. Close the fields and IHs with Π formation and conversion at each binder, yielding the public minor type. This constructs the recursor signature at a sort and converts it to the type of `recrHeadSpecWithPerm`. Stage `C` can form this signature before any recursor term is typed.
2. In `R₀`, type the recursor term that a recursor-name cell denotes. Under its public telescope, each core minor is a lambda over positional fields and IHs. Apply the public minor variable to the fields in written order and to the IHs in `publicIhOrder`. The two field substitutions and each IH field's domain conversion type this adapter. Instantiate `recrDF` with these adapters, the typed parameter and motive variables, the indices, the major and the block's elimination permission. Its motive-result premise follows by dependent application. Abstract to obtain the closed recursor term. For each generated IH open its argument binders, use the field conversion to type its major applied to those arguments, and apply the target's closed recursor to the forwarded prefix, target indices and that major. Close its argument binders again. Apply the selected minor to the public fields and these IHs, then abstract the entire prefix and fields. This gives the reading of the actual RHS at `publicRuleRedexPiType`. All uses of a new recursor in this construction are typings through `recrDF`.
3. Supply the universal part of `TypedRead` at the rule set of the judgment. For generated binders and applications carry coherent readings of their children through context conversion and dependent congruence. A source subterm may contain a projection with hidden parameters or a let binder. The general coherence induction must carry two local telescopes and their substitutions, and in the projection case recover equality of the hidden parameters *at that stage*. The unrestricted proof `exprDenotes_unique_defeq_gen` in `SpinesAndCheckRules.lean:241` identifies the needed inversion, uniqueness and selector-congruence steps. Its restriction to these stages is a proof obligation. For the completed `.all` reading, weaken the chosen denotation and typing, then apply unrestricted coherence to each alternate reading permitted at `.all`.
4. Prove the final equality in the open `publicRuleRedexCtx`. On the installed side, saturating the RHS with its context variables β-reduces its outer lambdas to the selected minor on the written fields and generated IHs. On the symbolic side apply `publicRule_iota_sound_primary` or `publicRule_iota_sound_aux` in `InductiveBridge.lean:9501,9631`. Their premises include the typed public redex, typed minor adapters, parameter, motive and field typings and `RecAllowed`. At a primary rule also supply the ordinary-field substitution and the sort of the iota result. At an auxiliary rule use the specialized old constructor for the field premises. These lemmas compute the redex to `iotaRhs` or `auxIotaRhs` using the adapted minor. β-reduce that adapter. The inverse field permutations cancel and the IH variables occur in the order established above. For each IH compare below its entire argument telescope, saturating the target recursor specification at the same prefix, indices and field application. Use the walk conversions at its domains and indices. The two sides then have typed equality to the same minor application at `publicRuleRedexRet`. The new block's iota rule enters only on this completed symbolic side.

For the pre-conversion test, construct the IH domain and index trees independently of the installed RHS. Open the saved field shape with the generator's current parameters and field locals, read its argument domains at successive binder depths and its indices under all those binders, then perform restoration and closing with the same outer locals as the rule. Bind the comparison handles to these source trees by the relation below. Apply the structural `OrientedRuleRhs` at those handles and retain the length and target clauses at their own indices.

### Coherence of a restricted reading

Let `K` be F, C or R₀ on `E₁ = E₀.snoc (.inductive I)`. Use the following version of `exprDenotes_unique_defeq_gen` (SpinesAndCheckRules.lean:241). The two readings use the same nodes, levels, universe parameters, free map and binding table. Their local telescopes may differ. Both contexts are equivalent at K to a common well-formed Γ. In Γ each comparison substitution is pointwise equal or typed-equal at K to its telescope's let substitution, and the two comparison substitutions are pointwise equal or typed-equal at K to each other. Given a chosen reading `r₁`, a typing of `r₁[sub₁]` at T under K, and any second reading `r₂` at K, prove `E₁[Γ] ⊢[K] r₁[sub₁] ≡ r₂[sub₂] : T`. For each projection in the chosen reading supply its generic selector certificate in the predecessor, at its chosen levels and field, with the old owner, seed and decoration mapped into the stage. Obtain this certificate for source subterms from their family-axiom reading and its collapse. Generated syntax introduces binders, applications and names. Track copied projection subterms through universe instantiation, opening and reclosure. The certificate is generic in the receiver and its parameters. The alternate reading only needs the witnesses of `ExprDenotes`.

The theory uses this lemma after establishing block well-formedness. For F it needs the former telescopes, for C also the positional constructor telescopes, and for R₀ the positional recursor telescopes and `RecAllowed` at the instances that occur. Establish telescope formation at the preceding stage from the block components and the generated type calculation. It must precede coherence of the rule readings. The completed-world reading has its own universal proof at `.all`.

For restricted type uniqueness, Π-injectivity and injectivity at a predecessor inductive head, fix the derivations being compared and their common universe arity. Interpret a saturated operation at the new head by application of a fresh local in a predecessor context Ω. Choose one local per role and actual universe assignment occurring in the derivations, including intermediate terms, and close this finite set under the dependencies of its slot telescopes. Family signatures use the predecessor, constructor signatures use family instances, and recursor signatures additionally use constructor instances. Weaken smaller interpretations into one Ω before comparing two judgments. Interpret each allowed new-head formation by repeated dependent application and congruence. Earlier heads retain their operations, including computation. The reverse interpretation substitutes η-expanded positional head terms for Ω. For recursors use the elimination witness at each actual instance. On the image of a typed saturated head, typed β at its operands gives the round trip. Transport contexts and dependent result types along these equalities. A Π-domain or codomain returned by injectivity is a subterm of a translated Π, and the parameters compared at an old owner are the translated operands of that old head. These are the required round trips. In the projection case old-head injectivity at K identifies the hidden parameter spines after let substitution. Once the universe assignment agrees, `GenericProjOK.level_unique` in the completed world identifies the selector levels. Apply the chosen generic selector's predecessor congruence at the restricted stage. This construction is a proof obligation for the theory library.

## Statement amendments

**Discovery.** Evaluate all three occurrence guards on resolved occurrences of the submitted primary families and already allocated private families. Represent each private role by its allocation and member ordinal. A public predecessor named `_aux_0` keeps its own occurrence. In a physical FIFO run `reject_block_nested_names` checks the reserved `_nested` root and `Nested::auxiliary_name` chooses a fresh slot below it (inductive.rs:781–794,2649–2661). Transport a guard through a placement by its resolved occurrences and option-valued coordinate equations, including for a miss.

**Nested level copies.** In `add_auxiliary` and `add_auxiliary_ctor`, read the stored universe trees of the predecessor former and each constructor. At a parameter in the substitution domain return its supplied raw tree and mark the position as substituted, even when the name is unchanged. At an unaffected subtree return the original tree. At every ancestor of a substituted parameter rebuild with Lean 4.35's `mk_succ`, `mk_max` or `mk_imax` on the ordered child results. Propagate the substitution mark even if reconstruction yields a structurally equal result. Recurse independently in each level argument of a constant and each sort, keeping every expression constructor. This fixes stock's fresh-parameter-object convention on trees. Apply term-parameter substitution after this copy. Compare submitted keys, reconstructed keys and the FIFO lookup by raw structural equality. Ordinary δ exposure uses the checker's ordinary level instantiation. At the Rust reference pin the two nested call sites use that ordinary function. At `0e0f5ccd8b` they call the dedicated copy, `copy_levels` with `LevelCopy::level`, `mk_max`, `mk_imax` and `is_not_zero` (`inductive.rs:41-75,78-184`, `offset` and `is_zero` at `:186-196`), which is this contract: a parameter of the container is replaced even by itself, a subtree without one is kept, every ancestor is rebuilt, and an occurrence whose level count differs from the container's parameter count is refused. The three separating cases are nonzero maximum specialization, a parameter-free raw maximum beside a substituted level, and same-name substitution under a maximum. Each has two auxiliary families under this rule. A raw parameter-free maximum on its own constant survives intact.

**Positional rule typing.** In both statements type the installed rule RHS in its written field order using `publicRuleRedexPiType` with the installed decoration. The positional block keeps its positional denotation and the field-exchange substitutions. For `T.mk : T → Nat → T`, those substitutions connect the two open contexts while the installed abstraction binds its `T` field first. The full arm additionally retains its saturated-redex equality.

**Source of IH witnesses.** Keep recursor signature formation and comparison at their stated stage conversion. In the full arm bind one source presentation for the submitted block, its prefix catalogue and the FIFO registry. Share it between submission and generated-package correspondence. Its field presentations come from the original constructor trees after expansion for primary members, and from the predecessor constructor trees after specialization and expansion for auxiliary members. An independently computed list of IH domain and index trees for each rule must exist before that rule's cells are inspected.

```text
∃ presentation,
  SourceFieldPresentations predecessor submitted registry presentation ∧
  ∀ idx c, ∃ handles,
    (∀ q, TreesAtLevelsEq (decodePostTrees (handles q).1) (presentation.domains idx c q) ∧
          TreesAtLevelsEq (decodePostTrees (handles q).2) (presentation.indices idx c q)) ∧
    OrientedRuleRhs decor after recNameFor psRec idx c handles (ruleAt idx c).rhs
```

These formulas describe the replacement for the `ihSpecs` conjunct with the other row, level and typed premises in their original scopes. `decodePostTrees` traverses cells to structural expression, name and ordered universe trees. `SourceFieldPresentations` reads only the prefix and submitted trees. It expands according to the agreed registry and opens the constructor's literal parameter and field binders. On a safe success the field loop has the following priority.

1. An independent term free of all expanded family occurrences returns ordinary before any contraction. Occurrence tests include projection owners and the structural names supporting literals.
2. On the maximal head spine, a λ with at least one argument contracts with the first argument. A let substitutes its value into its body. A safe, total definition with matching level arity substitutes the supplied levels into the stored body. Reapply the remaining arguments in order. Repeat the loop on the resulting tree.
3. At a Π require the original domain to be independent of earlier recursive locals and free of all active members. For the new local strip the outer canonical gadgets to a fixed point, keeping the argument of a unary gadget and the first argument of a binary gadget. The name lookup and canonical-body tests fix the gadget set. Open the body with that fresh local.
4. A recursive exit has the active head at the required level vector, shared parameter locals and full index arity. Its indices avoid all active members and the application is independent of the earlier recursive fields.

For each selected field, reopen the saved shape at parameters and earlier written field variables. The IH domains and indices exclude every expanded member. In particular restoration leaves their private-family-free syntax intact; private constructor and recursor names are unavailable in this stage. Close the tree of the domain at binder `k` in context `P M m f x[0:k]` and each index in `P M m f x`. Bound-variable numbering thereby includes the later written fields and the entire motive/minor prefix. Compare after renaming temporary locals by these positions. Prove `SourceFieldPresentations … p₁ → SourceFieldPresentations … p₂ → p₁ ≈ p₂` by induction on a successful run. Here `≈` compares the closed expected lists at every selected position. Each guard, head contraction, specialization, gadget step and binder operation must determine its output at the comparison used for that list.

For `TreesAtLevelsEq xs ys`, decoding must succeed and the two lists must agree in length, expression constructors, variable positions, names, projections, literals, applications and binders, recursively in order. At corresponding level positions require that both universe trees decode with every parameter among the rule's ordered universe parameters, and equality of their evaluations for every valuation of those parameters. The arity and order of each universe vector are preserved. Compare the source walk with the generator's chosen walk using `LevelMapped` at δ steps and the structural guard equations on the executed branch. Prove determinacy at this equivalence for all presentations admitted by the source relation. The source walk tests the actual supplied family instance at its recursive exit. Converting expression subtrees would lose the orientation this clause checks. For example, replacing a source sort index by a well-typed let alias fails at its root for every admissible witness, whereas replacing a level `u` inside that index by `max u u` preserves it.

At the Rust reference pin `positive` can expose the head of a field by β, ζ and unfolding a safe total definition. A field that reaches the unsupported recursor, projection or quotient head branch is a refusal. Its only obligation here is the physical refusal frame. Supporting stock reduction at those heads requires extending the source-presentation steps and their typing and determinacy proofs together with the kernel change.
