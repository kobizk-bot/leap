# Session theorem refinement for M1–M3 and local M4

**Signed by the Astra reviewer and the Fable reviewer.**

2026-12-04 — The signatures cover the written constructor telescopes, the typed exchanges with positional fields, and the projection-motive invariant indexed by the block decoration. The stored verdict key is the full `nbe.Known` at each holder. The owner map frame states the stored length, the public length `OwnerMap.impl.len` and the lookup `OwnerMap.lookup_entry`. 2026-12-05 — The core carries the operational fingerprint cache predicate, and the bridge to the specified hash is applied at the two theorem receipts.

2026-12-05 — String typing has the engine's support flag as its only cache; the Rust pin for it is `18c3f555aa6d`. The package store carries holder evidence at its recorded key only; an inductive package verifies native operations at its front in the context captured there, and a quotient check uses private stores. The Rust pin for the package store is `3ddc6d87ca`. An inductive `declare` refreshes the cached spelling context at its stages.

2026-12-05 — The input core bounds no name in a term cell and has no separate order or level-reference clause for term cells: the store and level-arena invariants give decoding, level references and universe order, and name evidence is taken at each tree from the route that read it.

2026-12-06 — The views of an input that never entered a module mask no partial definition. A tagged store of the pool holds its values for the readers that can still select it, with keyed receipts for its positive verdicts on cells of the name arena. The Lean text of both is at `351856dfea` and their Rust pin is `1d988be105`.

2026-12-06 — `Spelled` looks a name up by its components joined with dots. The Lean text is at `e53aa5d7e8`, with the producer of `DeclsClosed` from a cut.

2026-12-06 — A pooled store without a generation carries keyed receipts for its positive verdicts and holds its values under some verdict map. The base verdicts of an input are keyed receipts, at the input and at each saved frame. A job's type and submitted value are closed terms. The Lean text is at `caa8e93e65` and the Rust pin is `1d988be105`.

Source references for Lean are relative to `kernel/verification/refinement` at `835d327e5a`. Rust references are relative to `kernel/src` at `55f09f3508` unless another pin is given. The Rust pin for the full verdict key is `3cedaf4a3f`, and for the owner lookup `b7646a65be`. The query string guard, engine schema test for both string typing modes, validated-worker rewind, B5 owner map, checkpoint allocator seam, stateful native verifier with the full builtin resolution key, and diagnostic `map_err` linkage require the corresponding equations from the target extraction.

The Lean references in this plan describe the session proof at the revisions cited. For the stateful proof, see [pending jobs](stateful-layer-rep.md#4-part-4-pending-jobs) and [checker runs and retries](stateful-layer-frame.md#41-checker-runs-and-retries). In `layered/Layered/Stateful/FlushP.lean`, `flush_with_order_simP` gives `FlushPost`. On success the queue is empty and the model satisfies `FlushOK`. On refusal the transaction is marked failed.

## Returned prefixes

The signed endpoint for this milestone is the following predicate, specialized to the calls actually in scope. It retains the order of quantifiers in `src/LeapRefinement/EndStatement/Statement.lean:789–792`. The construction uses a single diagram for every selection of a prefix. At `fullInd := true` this is the signed `FamilyOK` endpoint. Construction of a prefix realizing either closed transcript is owned by the extraction and host milestone.

```lean
def SessionReturns (fullInd : Bool) (b : BuildIdentity) (A : Call → Prop) : Prop :=
  ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned b p → Live p →
    (∀ o ∈ observations p, PhysicalAt p o) ∧
    ∀ J : Selection p, ∃ D : WorldFamily p J, FamilyOKCore fullInd D
```

Use the seven tier-one calls, the three tier-two calls, the three tier-three calls, and `inspect`, `viewOp`, `releaseMem`, `takeRelease` from `src/LeapRefinement/EndStatement/Calls.lean:690–713`. Quantifying over subalphabets is valid by restricting membership at each call. If future constructors enter tier four, use the explicit four constructor families for this statement. The two inputs to the last composition are the proved physical structure and the proved semantic structure. Use `kernel_physical`, `session_semantic`, and the one diagram's `SemInv.familyOK` for each `J`, as in the final proof of `src/LeapRefinement/Session/Semantic.lean`. The inductive and native results are dependencies at their specified interfaces.

## Signed diagram and pure diagram

Write `v` for the structural projection of histories, `qv` for records, and `realize h W` for the signed world with the environment, head coordinates and inductive decorations of `W`. Its table at each signed scope is computed from `v h` and that scope's projected cells. The two projection equations are `v (.fresh i) = .fresh i` and `v (.snoc h q) = .snoc (v h) (qv q)`. The coupling used by the adapter has the following form, with names from the theory paper.

```lean
def Represents (D : Diagram) (TD : TDiagram U32) : Prop :=
  ∀ h (hd : D.inDom h), ∃ ht : TD.inDom (v h),
    D.world h hd = realize h (TD.world (v h) ht)

def SessionDiagramCoupled (fullInd : Bool) (D : Diagram) : Prop :=
  ∃ TD : TDiagram U32, Represents D TD ∧
    ∀ t (ht : TD.inDom t), CutOKT index fullInd TD t ht ∧
      CutSem index t (TD.world t ht)
```

Set `C p D := SessionDiagramCoupled fullInd D` and `M p ev iid pre D := SessionDiagramCoupled fullInd D`. The twelve non-settling preservation fields and both queue-boundary fields return the input proof unchanged. A drop in `HostFrameBetween` needs no semantic coercion. In the seed case take the pure seed diagram. Its membership witness at each fresh cut is the same allocation number. Its coordinate, decoration, resolution and support functions are constantly absent because the catalogue is empty. To prove equality to the signed seed at Fresh.lean:18–31, use structure extensionality, then function extensionality at the scope and each lookup argument. In resolution, case on the decoded key; both branches return none since the row list is empty. In support, split on spelling membership; both branches likewise return none. Coordinates and decorations reduce definitionally, and their proof fields agree by proof irrelevance. The physical provenance of unjudged jobs and frames belongs to the reachable-prefix induction below.

For one cursor step let `k := .snoc h q`. The skeleton has `hh : D.inDom h`, the existing diagram's `CutOKCore` at every old cut, and a physical derivation of this record's receipt. Obtain `ht : TD.inDom (v h)` from `Represents`. First split on `D.inDom k`. If it holds, choose `D.world k hk`. Every world of the extension equals the corresponding old world by `Diagram.extend` at `src/LeapRefinement/Session/Diagram.lean:38–50`. For its only new membership case substitute `k` and use `hk`. Its `CutOKCore` follows by `CutOKCore.mono` along `extend_le`. The same `TD` witnesses the new coupling.

When the signed cut is new, split on `TD.inDom (v k)`. In the positive branch the existing pure world at `v k` witnesses the new signed world after `realize`. In the negative branch apply the theory arm to `ht`, the physical record's evidence and this precise nonmembership. Extend `TD` at `v k`; `extend_le` preserves all old worlds and its membership proof irrelevance identifies the predecessor lookup. In both branches the signed extension chooses the requested world because the signed cut is new. For each old signed membership transport its coupling equation along pure `extend_le` or reflexivity, and for the new member use the selected world's definition. This construction establishes an inclusion of visited cuts. It works when the projection identifies two different raw records.

To establish signed `CutOKCore` at the new member, use the pure successor's step and `CutOKCore` of the signed predecessor, transported along signed `extend_le`. For every decomposition ij.Q = pre ++ q :: tail, the physical induction supplies CutWF at the projection of (ij.H.appendSubmitted pre).snoc q. Save the captured prefixes of the retained cut at checkpoint. On rollback compose those prefixes with exact restoration of the saved node, metadata, level and key cells, then use transitivity for later growth. This assertion concerns the retained cut and each prefix of its queue. Reinsert this occurrence's physical row shape from its own original `declare` event. Pull back scope lookups and readings by the interface bridge; those include coherence of alternative readings in `TypedRead`. For the ledger, induction along the signed cut yields the predecessor belonging to each listed axiom. In the snoc case distinguish membership in the old list from membership among this record's axioms by `List.mem_append`. Old membership uses the induction hypothesis; new membership has predecessor `h`, whose image is the predecessor of `v k`. The projection preserves epoch, event number, row index, arity, kind, cell views and list order. Match introduction-world lookups through `Represents` at these actual ancestors. `D.closed` gives their signed membership. In the backward direction, use the same list decomposition to lift the pure row witnessing each axiom head to its signed occurrence. Each installed key decodes by reachable row validity, so `filterMap` loses no row. This avoids assigning a signed world to any raw cut solely because its view happens to equal a visited one.

## Transport between signed and pure judgments

In the following equivalence schema, `Pᵛ` denotes the pure copy of a predicate `P`. The row and projection companion predicates are private to the coupling. Form its argument telescope by copying the cited declaration, substituting `H := U32`, `index := U32.val`, the projections of cells, tables, records, occurrences and scopes, and retaining every Metalean argument and proof. For the two correspondence structures in the last row, the reverse map additionally consumes the fresh-row receipt as indicated. For each of the other relations the bridge lemma has type `∀ args, P args ↔ Pᵛ (viewArgs args)`. For the three peeling functions the lemma is equality of their option results. A projected binding table has the same handle domain, supports and dependent coordinate types. Convert each occurrence by its three numeric fields, with the inverse given by the same fields. This also converts an arbitrary family-stage binding table back from the pure specialization, including its injectivity and seed-privacy proofs.

| Predicates or functions | Proof at the concrete instance |
| --- | --- |
| `NameKeyDenotes`, `NameHandleEq`, `RawUnivDenotes`, `UnivDenotes`, `UnivTreeEq`, `ExprTreeEq` (Decode:52–98, Realizes:25–92) | Induct on the displayed derivation in each direction. Key lookup uses the successful UTF-8 decode in the string case. For `NameHandleEq` retain the shared structural name. At `max` and `imax` transport the two ordered arguments independently. At a constant use induction on the ordered `Forall₂` proof. At a bound or field index recover equality of two unsigned arguments by extensionality on their values. |
| `ExprDenotes`, `TypedRead`, `ExprProjTeleOK`, `RowReadsAsC` (Syntax:613–689, Motives:385ff,720ff) | Apply the cell-constructor induction in the interface with the same stage, telescope and substitution. At projections retain the supplied owner, permutation and typing witness. In `TypedRead` convert alternative readings backwards before applying coherence. For the private `RowReadsAsC`, use the constructor, former and decorated motive clauses of the interface on both sides. Transport the written Π nodes and the two directions of `RawUses` by induction on `PiBodyAt` and `NodesAvoids` over the same cells. Keep both typed substitutions, their domain and index conversions, and the support-restricted judgments at the same Metalean terms. For a row take `d := declInfo row`, case on its kind and convert the witnesses for its type, body and rules, its coordinate and each universe instance under the original quantifiers. Fields of the complete row that `declInfo` omits are unused on both sides. |
| `peelWrittenBinders`, `peelWrittenPis`, `peelWrittenLams`, `SafeScopedUniv`, `SafeScopedExpr`, `PeelTeleDenotes`, `ReturnedDomainsMatch` (Statement:69–212) | Induct on the binder count for peeling. At zero the result is the empty list and the initial handle; at a successor invert the required node tag and apply the induction to its body. The expression safety proof is by constructor induction, retaining the nonempty-string and positive-codepoint implications. The two telescope relations are by induction on nil, snocVar, snocLet. Keep the prior let substitution and use the `TypedRead` equivalence at each returned domain. |
| `RawUnivTreeDenotes`, `RawExprTreeDenotes`, `FamilyStageTable`, `AuxDiscoverySpec`, `OrientedRuleRhs`, `SubmittedIndCorresp` (Realizes:519–554,579–644,815–1129,1149ff) | For the raw tree construct the identical structural name, binder index and list of universe trees. Raw-tree functions downstream take those same abstract trees. For nested discovery retain the order of the FIFO queue and induct on the constructors of `DiscoverExprStep`, `DiscoverCtorsStep` and `DiscoverQueueRun`. Use the same single `B_F` for every submitted constructor, converting its table once. In `OrientedRuleRhs` the helpers `rawAppSpine`, `peelRawLams` and `peelRawLamsWithDoms` commute by induction on their fuel or count, preserving argument and binder order. |
| `GeneratedRecCorresp`, `PositionalIndCorresp` (Realizes:1230–1413) | Keep the Metalean inductive and all its finite indices. Rewrite each installed-row lookup by projection of `List.getElem?`. For an existential witness row recover the original row by inverting that successful lookup. Delete the field `exactRoles` from both pure correspondence structures. The signed-to-pure projection forgets it. For the reverse implication take `ExactFreshRows preArenas (fun _ _ => True) (.Inductive block) installed` as a hypothesis. Obtain it by forgetting fingerprint evidence in the actual fresh declaration receipt. No projection can recover erased removed keys. Use the same role counts, names, ordered rule list and universe substitutions. The choice of `fullInd` is made once on both sides. |

The semantic step and diagram use implications with extra hypotheses. For `QueryPost (realize h W) … ↔ QueryPostT index (v h) W obsᵛ`, unfold the quantifiers in Statement:215–262. Convert assumptions in reverse and results forward with the table above, and vice versa in the reverse implication. In conversion use the common telescope for both bodies. The false and mismatched result branches reduce respectively to True for false conversion and False for a kind/result mismatch. For `StepT → StepDeclCore` take `CutWF index (v (h.snoc q))`, the actual fresh-row receipt for q, and the computed table equations at predecessor and successor. Unfold Realizes:1414–1643. Test the submitted safe mutual first. For a fresh mutual the first conjunct of the signed receipt at Realizes:293–299 excludes that constructor, establishing the corresponding branch of `RecordShape`. Reinsert the removed-key and shape conjuncts from the receipt, the quotient name equation from `RecordShape`, and the two `ScopeResolveEq` conjuncts from the uniqueness of structural names in `CutWF`. The latter proof quantifies over any signed scope, using its own key cells in `resolveAt`. In the block branch take the same inductive, extension, decoration and head witnesses, rewrite each of the four role lists by its map over the same finite range, and transfer the three correspondence predicates as above. Finally use the actual signed and pure predecessor membership proofs in `Represents` for the step, catalogue and ledger as in the diagram construction. There is no need for injectivity of histories.

## What a reachable prefix carries

Prove the structural invariant and each returned call's physical conclusion simultaneously by reverse induction on the prefix. Using the completed theorem `session_physical` as a premise here would be circular. At the empty prefix there are no inputs, frames, or records. At the successor, invert `Reachable.of_snoc`, the last `HostFrameBetween`, and the matching constructor of `StepGraph`. Dropping an input discards its local invariant. Dropping a token removes possession, and leaves the input's active transaction and its saved snapshot intact. Keep the snapshot keyed by its allocating event even when no live token designates it. For untouched inputs use the graph's pointwise input equations and preserve event-index lookups by `getElem?_snoc_of_some` (see `Session/Invariant.lean:46–81,94–107`). Use the resulting last-call implications to construct `PhysicalObligations` once the induction is complete.

For a live pair `ij, inp` use the following conjunction. The core applies on every returned Rust verdict. (i) There is a row function satisfying `EnvRows inp.env rows`, including all three metadata conditions and both presence conditions in `Check/EnvOK.lean:42–56`. It includes working rows observable through `getDecl`. (ii) Require `NameTablesOK inp.env`, a strictly earlier parent for each non-root key, unique root, and successful UTF-8 decoding of every string key component. For each fixed spelling whose structural key is occupied, the display index returns that key's slot. The last condition is stronger than the one-way text implication in `InternName.lean:87–94`. (iii) Require `StoreOK inp.t.u.levels inp.t.scope`, `LevelArenaWF inp.t.u.levels`, `InstOK inp.t` and `InputUnpacked inp`. These carry what the proofs read of term cells: every occupied node cell has a finite decoding (`ArenasOK.decodes`), its level references are occupied level cells (`ArenasOK.levelsIn`), and universe children precede their parent (`LevelArenaWF.earlier`). The core bounds no name in a term cell. A statement that needs the names of a tree to be live takes that from the route by which the tree was read: the dependency walk of a submitted declaration, the reading and resolution of a query, or the decoding of an installed row at its own cells. (iv) Require `inp.root = false`, `inp.views.current = none`, and empty `local`, `minted`, `copies` and `copy_of`. For B5 require the owner map to have absent base, empty local entries, zero length and absent `get` at each key. Both `owner` and `declaration_row` then return none (edfe2089ac, storage/packed.rs:271–320). Its undo journal can be present at a checkpoint (same file, lines 340–359). At the preceding image the corresponding owner and declaration-row maps each have empty contents. Empty here comprises successful length zero and successful absent lookup at every key, with the appropriate value type of each map. For each journaled view map its saved states have those same empty contents. (v) Save the actual checkpoint payload with its allocating event. The outermost-to-innermost environment snapshots satisfy `EnvJournaled`, agree with their respective successful checkpoint environments by `EnvAgrees`, and have the saved name counts and term checkpoints. The saved node, metadata and level value lists are prefixes through every newer frame up to the live input. The saved cuts' occupied keys and row cells agree with their saved inputs. Each frame has an empty queue at acquisition. (vi) Fingerprint caches satisfy the four pointwise relations below. On an input being rolled back the caches are discarded.

For a nonfailed input append exact catalogue equality for `cutInstalledEntries ij.H ++ pendingEntries ij.Q`, the three ordered queue segments described below, and `CutWF` and row closure at every completed or queued predecessor. Require `EnvOK` for the live context used by inline checks and the stored contexts at the states where jobs run, and the generation and pool conditions of `EntryPointsSoundness.lean:8305–8336` for the actual waiting and dispatched jobs. Keep `defer_submit = false`, `EntryPhys` and the dependency memo with undo indices saved at checkpoints. The builder, worker and rollback proofs use these hypotheses separately. For a failed input require inclusion of the retained cut in the current physical rows. Retain the frame snapshots and the invariant for all their saved states. A failed automatic submit can leave both a queued job and a fresh row outside the retained cut. A package can leave partially validated generated rows. In particular `EnvOK.reservedSafe` for every debris row is unjustified: the plain inductive path inserts formers at `inductive.rs:1198–1231`; builtin validation of those rows occurs after generation and metadata installation at `:594–602,820–834`. The available operations on this input need physical catalogue lookups, valid cells and restoration to a saved good state. They require no typed interpretation of the debris.

The empty-map component has a short independent induction. Allocation at `parse.rs:392–435` uses default module views. For a default map unfold lookup and length against empty flat and active tables. An ordinary declaration registers rows only when `in_module()` is true (`declaration.rs:223–243`); the graph contains no entry into a module. `views.begin` records journal positions in the four journaled ownership and copy maps, and `views.commit` commits those journals; their active and saved contents are empty and there were no insertions to undo (`parse/views.rs:120–152`). On rollback all saved contents are empty, the saved current module is none, and `clear_view` replaces local and minted by defaults. The select-all branch requires a current module (`:154–186`). `declaration_name` and `display_name` take their identity branches. Builders, worker settlement, query checking, memory release and failure poisoning do not assign these fields. Inner temporary package changes to declaration maps do not enter a view. For an owned commit the only additional refusal before flush requires `in_module()` (`parse/transaction.rs:529–535`).

A fixed spelling has only nonempty ordinary components and no quote delimiters or numeric prefix (`synthetic.rs:31–50,136ff`). In `env.rs:470–521` an escaped string component contributes quote delimiters and a numeral contributes a leading number sign. Neither can occur in a fixed spelling. For a plain component, splitting the display text at its final separator therefore determines the component and the preceding display. Induct on the component count. The interner's inverse makes the structural slot unique even if arbitrary non-fixed displays collide. On first insertion the display is added to the text map unless already present. A present entry must have that display by `NameTablesOK` and hence must have this unique key. On rollback restore both the active text map and the key arena by `EnvAgrees`. The worker dispatch snapshot transfers the observed lookups and name cells rather than reconstructing an interner in the worker.

### Returned-call cases for the structural induction

**Allocation.** Invert the single returning `Input.new`. Use the empty-row witness actually constructed by `input_new_entry_sound` and `input_new_coupled_init` (EPS:669,11735–11785). The latter's existential row function alone would not prove empty lookups. Its construction takes the former's `EnvOK` for `fun _ => none`. Project `EnvRows.map` from that proof. The constructor supplies empty jobs and handles, no pending batch, false poison, root name, and the zero level. Set the three queue lists and frame list empty. At all other input IDs rewrite with the allocation update. The allocation event index is fresh by the skeleton's `HostInv.inputsFresh`.

**String and numeric name builders.** Apply `intern_name_tables` and `intern_name_facts` (InternName:259,368) to the inner returned interning call. The occupied and vacant branches preserve the declaration map pointwise; an optional checking cache that is cleared has no remaining dense-table premises. The active environment journals are preserved by `str_name_journaled` and `num_name_journaled` (EnvTransaction:629,636). For a new string key the call graph passes `stringToStr s hs` for the actual Lean string; unfolding that encoding and `strToUTF8?` gives `String.fromUTF8? s.toUTF8 = some s`. Internal recursor suffixes are ASCII or valid UTF-8 generated from a string and a decimal index. For an occupied slot inherit its parent bound. For a fresh slot use the old name length as its index and the live argument's strict bound. The captured worlds, fingerprints and pending worker snapshots continue to describe the same rows and old slots. Neither builder examines poison. Thus the same proof applies to both alternatives of the invariant.

**Level and node builders.** Factor EPS:835–879 immediately before its final `hE.grow`, and EPS:881–925 immediately before the analogous final conjunct. In the first the actual returned `Terms.level` gives `terms_level_ok`. In the second construct `RawOfNode` by cases on the input node, using `StoreOK.terms.decodes` on each live child. Use `terms_node_store_ok`, `terms_node_scope` and `terms_node_spec` as in that proof for well-formedness, metadata extension and the transported instantiation memo. Use the exact comparator strengthening below for literal cell equality. Obtain value-list prefixes from cell extension and arena well-formedness using `arenaVals_prefix_of_extends` as at Transaction:1093–1121. `LiveEvent` bounds the explicit arguments of the builder call; no child or name bound is maintained for old cells. Obtain the good branch's `EnvOK` with the original last `grow`; the failed branch uses the factored conclusions directly. Neither branch changes the declaration map, journals, worker state or poison.

**Declare.** If the initial readiness guard fails, the input is already poisoned and returns unchanged. Otherwise on success invert `declare_ok_dispatch` (EPS:7496). The identical branch gives the physical duplicate proof below and preserves all queue and frame entries. For fresh axiom, definition, theorem or opaque records take the actual signature conversion and the successful validation of names, closure, levels and dependencies. For a theorem save the successful pre-insertion fingerprint derivation. For a flagged record validation precedes insertion. For an ordinary job the captured context is the context immediately before insertion, and its certificate is due at the join; update its segment as described below, including automatic submission. At an insertion use the actual row at the fresh key, preserve all other map lookups, and carry the write into the environment journal (EnvTransaction:390ff). A successful mutual insertion folds those updates over distinct fresh keys in submitted order after validating all members. A successful quotient supplies the dedicated receipt below. A block requires the produced role layout in actual installation cells for both safe and flagged blocks. In each fresh case `MapDeltaMatches` gives completeness and pointwise membership and `CanonicalDeltaOrder` orders the changed rows. A failed operation may have inserted rows. Keep every previously present row by freshness of each ordinary insertion and the block producer's frame on replacement of generated rows. Keep all completed name and term writes. Drop the fresh-receipt obligation on a refusal and switch to the failed-input clause, retaining the old cut and saved frames. The enclosing `transaction_result` sets poison even when a later submit failed after insertion (`declaration.rs:223–244`, `parse.rs:1347–1369`).

**Flush.** The initial readiness guard handles a failed input. Otherwise factor the returned four calls in `parse.rs:2046–2049` and invert each Rust verdict. A successful `submit` has already joined the previous middle segment; if jobs were present it moved all of them to the new pending batch. The second `finish` covers this batch too. An empty clique follows from the absence of an NDJSON clique-start call in the alphabet. On success both physical queues are empty, the joined receipts now cover the projection of all of Q, and the physical row map is unchanged. Save the original order, using the worker's coverage indices and schedule permutation to associate a return with its submitted job. On any failure `transaction_result` sets poison. The spawn failure path joins the partially dispatched workers and releases the batch (`parse.rs:2141–2175`). A failed join can recheck an earlier job and import its error after releasing the batch. Its terms and row frame are addressed below. Never retain a certificate for a rejected or uncovered job.

**Checkpoint and commit.** A checkpoint starts with the entire flush argument, including both queue segments. Its failure propagates that outcome. After successful flush an exhausted draw returns the drained state; if the draw succeeds then freezing preserves all three term cell lists, even on a later refusal. Read `Environment.begin_transaction` in order. The held-ledger branch clears the checking cache and returns before journal creation (`env.rs:230ff`); the row function and name cells remain valid. On success `input_checkpoint_frame` (Transaction:565) identifies the saved term checkpoint, name count, views and parent. Use `env_begin_journaled` (EnvTransaction:176) to push one snapshot, with `checking_cache = none`. Save its empty queue, accepted cut, name cells and the three term value lists. For commit, a wrong token is refused before writes, and the graph preserves the input. On the active token use the raw owner correspondence for the actual saved frame. The root-view refusal and module restoration branch require a current view. With neither branch taken, an opening flush error leaves the frame in place and poisons; success commits the environment, names, levels, expressions and view journals, sets the parent owner, and clears dependency undo only at the outermost commit (`parse/transaction.rs:529–551`). Apply `env_commit_journaled` (EnvTransaction:252) to remove just the last snapshot. Keep the current row and arena facts from the flush.

**Rollback.** Ownership refusal precedes the join. Keep the frame independently of whether the graph consumed its token. On an owned call factor the proof of `input_rollback_world` (Transaction:989–1029) immediately *after* the ignored join. Supply prefix facts on the join's output by composing the saved prefixes with the three extensions of that particular returned join, including the diagnostic import on error. Keep its saved undo data and `EnvJournaled` through the join. The suffix clears all queued jobs and stores, freezes, rewinds, forgets fingerprints, restores the map and name arenas, then undoes the view and dependency journals. Apply the saved state's well-formedness, the exact token marks and `EnvAgrees` to the snapshot popped by `env_rollback_journaled` (EnvTransaction:294). Transport the retained cut's readings by the resulting exact cells; discard every certificate from the abandoned queue. When the prefix before rollback was poisoned, use the saved good state's `EnvOK` here. The proof of the suffix uses only physical well-formedness of the discarded state. Older frames use prefix transitivity into the restored frame's state.

**Queries, inspections, naming, release and flag retrieval.** A query's failing opening flush uses the poisoned case above. Once flush succeeds the journal settles Q on either query verdict. The guarded image can immediately refuse a literal after that flush. A returning checker attempt keeps the input's map, journal and queue state. Its returned term storage must extend the flushed state on the two error and success paths, including native retries. For a success use the pre/post reading argument on the last attempt. At each earlier attempt invert the returned call to `answer`, keep its cell extensions, then apply the verifier frame to that attempt’s actual output. Compose the extensions by induction on the returned retry-loop derivation. The final attempt starts from this grown storage and uses the original argument handles. Its store is local to the query (87d700b16a, parse/query.rs:57–69). A refusal after flush preserves the same physical cell extension. For an error after flush only the physical extension is required. An inspection has no mutable input. The two view-name calls are identity updates by the empty-map invariant. Release can run on a failed or busy input, in which case both refusal guards precede writes; on success retain the cache provenance for exactly the stores the image returns. The flag getter returns the old flag and clears it in either state. The individual returned-value equations follow in the next section.

### The invariant as a structure

The induction of this section proves `∀ p, Reachable b A p → SessionReach fullInd p`. `SessionReach` adds to the skeleton's `SessionInv` (`src/LeapRefinement/Session/Invariant.lean:94-97`), which already ties the journal's poison bit, arenas, key list, catalogue and frames to the host state (`InputCoupled`, :60-69; `FrameOK`, :48-58). Four captures of counts and cells occur and are kept apart: the live input's (`captureArenas inp`, the journal's `ij.arenas`); each record's own (`q.captured.preArenas` before its `declare`, `q.rows.postArenas` after it, the cells its rows are read in); each open frame's saved input (`fr.capturedArenas`); and the dispatch snapshot of a pending batch (the frozen terms and the snapshot environment's name cells). `v`, `qv` are the projections of histories and records, `av` the projection of captured arenas to `Cells U32`.

**Cells and names of one input.**

```lean
structure NameKeysOK (ev : env.Environment) : Prop where
  tables : NameTablesOK ev
  strParent : ∀ i p s, arenaCell ev.name_keys i = some (.Str p s) → p.val < i
  numParent : ∀ i p k, arenaCell ev.name_keys i = some (.Num p k) → p.val < i
  utf8 : ∀ i p s, arenaCell ev.name_keys i = some (.Str p s) → ∃ str, strToUTF8? s = some str
  /-- The text of a slot whose key is a fixed spelling is mapped to that slot. -/
  spelling : ∀ sp ∈ fixedSpellings, ∀ (n : U32) q, NameKeyDenotes (arenaCell ev.name_keys) n sp →
    arenaCell ev.names n.val = some q → nameGet ev q = ok (some n)
```

The unique root and "one slot per key" are not fields: both follow from the two inverse clauses of `NameTablesOK` (`layered/Layered/Check/InternName.lean:87-94`). `spelling` is new: `NameTablesOK` only gives the direction from the text map to the text.

**Views of an input that never entered a module.** `k` is the number of open frames.

```lean
def MapIdle {V : Type} (m : storage.Map U32 V) (k : Nat) : Prop :=
  mapLenU32 m = ok 0#usize ∧ (∀ n, lookupU32Key m n = ok none) ∧ Journaled m (List.replicate k (mapSnap m))

structure ViewsIdle (inp : parse.Input) (k : Nat) : Prop where
  root : inp.root = false
  current : inp.views.current = none
  localMap : mapLenU32 inp.views.«local» = ok 0#usize ∧ ∀ n, lookupU32Key inp.views.«local» n = ok none
  minted : mapLenU32 inp.views.minted = ok 0#usize ∧ ∀ n, lookupU32Key inp.views.minted n = ok none
  copies : MapIdle inp.views.copies k
  copyOf : MapIdle inp.views.copy_of k
  ownerBase : inp.views.owners.base = none
  ownerEntries : inp.views.owners.local.contents.entries = []
  ownerStoredLen : inp.views.owners.len = 0#usize
  ownerLen : storage.packed.OwnerMap.impl.len inp.views.owners = ok 0#usize
  ownerGet : ∀ n, storage.packed.OwnerMap.lookup_entry inp.views.owners n = ok none
  partialDefs : inp.views.partial_definitions.val = []
  ownerUndo : match inp.views.owners.undo with
    | none => k = 0
    | some u => 0 < k ∧ u.entries.val = [] ∧ u.checkpoints.val = List.replicate k (0#usize, 0#usize)
```

`mapLenU32`, `lookupU32Key`, `Journaled`, `mapSnap` are `layered/Layered/Check/M4Framing.lean:3346`, `src/LeapRefinement/EndStatement/Statement.lean:268`, `layered/Layered/Check/MapJournal.lean:448, 440`. At B5’s mapped owner table (edfe2089ac, storage/packed.rs:271–320,340–378), the stored `len` is zero throughout (`ownerStoredLen`): default initializes it, and `begin` pushes the pair of current undo length and stored length. Popping the last checkpoint drops the undo journal. The public `len` (`OwnerMap.impl.len`) reads the empty local map in this state.

`partialDefs` says that no partial definition is masked by an axiom while no module is entered (`layered/Layered/Session/Core.lean:79` at `351856dfea`). At Rust `1d988be105` the list is filled only by `select_partial_axioms` inside `enter_module_view`, after `current` is set (`parse/views.rs:655–657`). A failed entry restores the definitions before it resets `current` (`:659–662`), a commit that closes the module restores them (`parse/transaction.rs:539–541`), and a rollback to outside the module clears the list (`parse/views.rs:164–168`). An import root's view lasts as long as its input and is outside `ViewsIdle`.

```lean
structure InputCore (inp : parse.Input) (rows : U32 → Option env.Decl) (k : Nat) : Prop where
  rows : EnvRows inp.env rows
  partialShape : PartialShape inp.env
  keys : NameKeysOK inp.env
  store : StoreOK inp.t.u.levels inp.t.scope
  levels : LevelArenaWF inp.t.u.levels
  inst : InstOK inp.t
  unpacked : InputUnpacked inp
  views : ViewsIdle inp k
  fingerprints : FingerprintsValidFor inp inp.fingerprints
```

`InputCore` holds after every returned call on either verdict, also on a failed input.

**The cut of an input whose catalogue is exactly its rows.**

```lean
structure CutReach (H : HistoryCut) (Q : List SubmittedRecord) (inp : parse.Input) : Prop where
  wf : CutWF index (v (H.appendSubmitted Q))
  closed : ∀ pre tail, Q = pre ++ tail → RowsClosed index (v (H.appendSubmitted pre))
  /-- Every row's own cells are cells of the input. -/
  cells : ∀ r ∈ (v (H.appendSubmitted Q)).rows index, CellsLe r.cells (av (captureArenas inp))
```

`CutWF` is inductive along the cut, so `wf` gives `CutWF` at `v ((H.appendSubmitted pre).snoc q)` for every decomposition `Q = pre ++ q :: tail` by inversion. For `closed` keep each predecessor independently. On append, split the prefix at the old length. Any shorter prefix inherits its proof, and the whole new prefix gets the old rows by inclusion and the new rows by their dependency walks or block receipt. On partial or complete settlement reassociate list append. Checkpoint saves the proof at the settled cut, and rollback takes precisely this saved proof.

**Open frames.** The frames are listed newest first, as `ij.frames`.

```lean
structure SavedFrame where
  fr : FrameState
  inpC : parse.Input                      -- the input the `checkpoint` call returned
  cp : parse.transaction.Checkpoint       -- the checkpoint value that call returned
  e0 : env.Environment                    -- the environment journal's snapshot
  rowsC : U32 → Option env.Decl

def TermsPrefix (a b : term.Terms) : Prop :=
  arenaVals a.scope.nodes <+: arenaVals b.scope.nodes ∧ arenaVals a.scope.«meta» <+: arenaVals b.scope.«meta» ∧
    arenaVals a.u.levels <+: arenaVals b.u.levels

/-- `below` is the number of frames older than this one. -/
structure FrameReach (p : RustPrefix) (iid : InputId) (below : Nat) (s : SavedFrame) : Prop where
  event : ∃ spre spost sobs,
    p[s.fr.eventIdx]? = some ⟨.checkpoint iid, spre, .Ok s.fr.tokenId, spost, sobs⟩ ∧
    spost.inputs iid = some s.inpC ∧ spost.tokens s.fr.tokenId = some s.cp
  core : InputCore s.inpC s.rowsC (below + 1)
  cut : CutReach s.fr.cut [] s.inpC
  live : EnvOK s.inpC.t s.inpC.env synthetic.Context.LIVE s.rowsC
  idle : s.inpC.jobs.val = [] ∧ s.inpC.pending.val = [] ∧ s.inpC.pending_batch = none ∧
    s.inpC.transaction_failed = false ∧ s.inpC.env.checking_cache = none
  phys : EntryPhys s.inpC ∧ s.inpC.defer_submit = false
  owner : s.inpC.transaction = some s.cp.owner
  terms : term.Terms.checkpoint s.inpC.t = ok s.cp.terms
  names : s.cp.names.val = arenaLen s.inpC.env.names
  agrees : EnvAgrees s.inpC.env s.e0
  literals : LiteralAdmission s.inpC
  stringFlag : s.cp.string_package = s.inpC.string_package
  memoLen : s.cp.dependencies.val = s.inpC.dependencies.len.val
  baseHolder : HolderOK s.inpC.t s.inpC.env s.inpC.base_verdicts.1 s.inpC.base_verdicts.2

/-- Unmarking the nodes logged since the frame's checkpoint gives the dependency memo the frame saved. -/
def DepUndoOK (inp : parse.Input) (s : SavedFrame) : Prop :=
  s.cp.dependency_undo.val ≤ inp.dependency_undo.val.length ∧
  ∀ j : Nat, memoFlag s.inpC.dependencies j =
    (memoFlag inp.dependencies j &&
      !(inp.dependency_undo.val.drop s.cp.dependency_undo.val).any (fun e => e.val == j))
```

The saved input is identified by its allocating event, so the frame survives the drop of its token. `terms`, `names`, `agrees` and the prefix chain below are the hypotheses `hcp`, `hn`, `hag0`, `hpN`, `hpM`, `hpL` of `input_rollback_world` (`layered/Layered/Check/Transaction.lean:989-1004`). `DepUndoOK` is what makes the rollback's memo loop (`parse/transaction.rs:575-581`) restore the saved memo, and with it `DepClosed` of the saved input: a mark set inside a transaction is logged (`mark_dependency`, `parse.rs:1883-1887`), a mark that was already set is not, and no call of this milestone clears the memo: `clear_dependencies` (`parse.rs:1889-1893`) is called by a commit that closes a module, by a base-module classification and on entering a module (`parse/transaction.rs:545`, `parse/views.rs:605, 670`). `memoFlag` is `layered/Layered/Check/NodeMemo.lean:21`.

**The queue of a ready input.** A record queues a checker job when it is a safe axiom, definition, theorem or opaque declaration.

```lean
def SubmittedRecord.isJob (q : SubmittedRecord) : Bool :=
  q.captured.submittedSafe && match q.captured.decl with
    | .Axiom _ _ | .Definition _ _ _ _ | .Theorem _ _ | .Opaque _ _ _ => true
    | _ => false

def jobBody : Kernel.declaration.Declaration → Option U32 × Bool
  | .Definition _ v _ _ => (some v, false)
  | .Theorem _ v => (some v, true)
  | .Opaque _ v _ => (some v, false)
  | _ => (none, false)

structure JobSlot where
  idx : Nat                -- position of the record in `ij.Q`
  q : SubmittedRecord
  job : parse.Job

/-- `text` is an entry of the extracted `synthetic.SPELLINGS`. -/
def SpellingText (text : Str) : Prop := ∃ i, synthetic.SPELLINGS.val[i]? = some text

structure JobOf (H : HistoryCut) (Q : List SubmittedRecord) (inp : parse.Input)
    (rows : U32 → Option env.Decl) (s : JobSlot) : Prop where
  slot : Q[s.idx]? = some s.q
  isJob : s.q.isJob = true
  row : s.q.rows.rows = [(s.job.decl.name, s.job.decl)] ∧ rows s.job.decl.name = some s.job.decl
  safe : s.job.decl.unsafe_ = false ∧ s.job.decl.«partial» = false
  params : s.job.decl.params.val.Nodup
  body : (s.job.value, s.job.theorem) = jobBody s.q.captured.decl
  dead : s.job.context.live = false ∧ s.job.context.generation.val ≤ inp.generations.val
  known : KnownResolutions inp.env s.job.context s.job.context.known
  env : EnvOK inp.t inp.env s.job.context rows
  closed : TermClosed inp.t s.job.decl.ty ∧ ∀ e ∈ s.job.value.toList, TermClosed inp.t e
  dependencies : ∀ e ∈ s.job.decl.ty :: s.job.value.toList, ∀ n,
    (∃ x, Below index (av s.q.captured.preArenas) e x ∧
      ((∃ ls, (av s.q.captured.preArenas).node (index x) = some (.const n ls)) ∨
       (∃ i a, (av s.q.captured.preArenas).node (index x) = some (.proj n i a)))) →
      ∃ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index,
        decodeName index (av s.q.captured.preArenas) n = some r.name
  /-- The stored context resolves a kernel spelling exactly to the row of that name installed before the job's row. -/
  spell : ∀ text, SpellingText text → ∀ n,
    synthetic.resolve inp.env s.job.context text = ok (some n) ↔
      arenaCell inp.env.names n.val = some text ∧
      ∃ r ∈ (v (H.appendSubmitted (Q.take s.idx))).rows index, decodeName index (av s.q.captured.preArenas) n = some r.name

def captureCheck (t : term.Terms) (ev : env.Environment) : CapturedArenas :=
  ⟨arenaLen ev.name_keys, arenaLen t.u.levels, arenaLen t.scope.nodes,
    arenaCell ev.name_keys, arenaCell t.u.levels, arenaCell t.scope.nodes⟩

structure JoinedJob extends JobSlot where
  t : term.Terms
  ev : env.Environment
  Wp : Layered.Nbe.World
  g : GenContextC
  capture : CapturedArenas

structure JoinedOK (H : HistoryCut) (Q : List SubmittedRecord) (j : JoinedJob) : Prop where
  world : j.Wp = staticWorld j.t j.ev j.job.context j.job.context.known
  captured : j.capture = captureCheck j.t j.ev
  wf : StoreOK j.t.u.levels j.t.scope ∧ LevelArenaWF j.t.u.levels ∧ InstOK j.t
  env : ∃ rows, EnvOK j.t j.ev j.job.context rows
  display : FlushNameTablesOK j.ev
  known : KnownResolutions j.ev j.job.context j.job.context.known
  validated : ∃ t₀ t₁, builtins.validate t₀ j.ev j.job.context j.job.decl = ok (.Ok (), t₁)
  name : ConstNameOK index (qv j.q) (viewPhysicalSignature j.job.decl)
  cert : DeclDerivesCert j.Wp j.job.decl j.job.value j.job.theorem
  ready : Ready (v (H.appendSubmitted (Q.take j.idx))) j.capture j.Wp j.g
    (DeclInputNames j.Wp j.job.decl j.job.value)

```

Here `viewPhysicalSignature d := ⟨d.name, d.params.val, d.ty⟩`, in the field order of `SignatureView`. In `dependencies`, retain the result of `dep_ok` on each submitted root before insertion; it includes the body of a theorem or opaque job even when the row hides the body. At the Rust pin `55f09f3508`, `JoinedOK.validated` is taken from the same worker's returned validation bind; the current kernel's worker does not validate (`check.rs:18-50`), and there `name` comes from `JobOf.name`. Project `name` then, using `validate_kind_of_name` and the equality of the dispatch and capture name cells. The physical typing certificate alone has no name-exclusion conclusion.

```lean
/-- The returned dispatch that created the pending batch, kept as the call itself. -/
structure DispatchGhost where
  pre post : parse.Input
  budget : Usize
  pb : parse.PendingBatch

structure BatchReach (H : HistoryCut) (Q : List SubmittedRecord) (inp : parse.Input) (b : DispatchGhost) (mid : List JobSlot) : Prop where
  call : parse.Input.submit_jobs b.pre b.budget = ok (.Ok (), b.post)
  origin : DeclsClosed b.post.t b.pb.env
  display : FlushNameTablesOK b.pb.env
  batch : b.post.pending_batch = some b.pb ∧ inp.pending_batch = some b.pb ∧ inp.pending = b.post.pending
  jobs : b.pb.jobs.val = mid.map (·.job)
  entry : ∃ rows₀ k₀, InputCore b.pre rows₀ k₀ ∧
    (∀ s ∈ mid, JobOf H Q b.pre rows₀ s) ∧
    (∀ st ∈ b.pre.stores.val, StorePoolEntryOK b.pre rows₀ st) ∧
    (∀ st ∈ inp.stores.val, StorePoolEntryOK b.pre rows₀ st)
  /-- Since the dispatch the input only grew. -/
  terms : TermsPrefix b.post.t inp.t
  names : NamesPrefix b.post.env inp.env
  kept : MapKeeps b.post inp
  /-- The stores handed to the batch's workers, at the dispatch terms and snapshot. -/
  verdicts : ∀ s ∈ b.pre.stores.val, HolderOK b.post.t b.pb.env s.verdict_known s.native
  /-- The stores still in the owner's pool, at the same dispatch terms and snapshot. -/
  poolAtBatch : ∀ s ∈ inp.stores.val, HolderOK b.post.t b.pb.env s.verdict_known s.native
```

`poolAtBatch` is needed because a failed join rechecks a job with a store popped from the owner's pool, under the batch's environment and not the owner's present one (`87d700b16a:kernel/src/parse.rs:1847-1862`); `HolderOK` at the present environment does not go back across rows installed since the dispatch. A pooled store is either one the dispatch left in the pool, for which the clause is `verdicts`, or one a worker of this batch returned, for which the join appends the clause from the worker's contract at the fork's cells. A failed input can use the same historical witness at a later rollback. Newly appended physical jobs that were never dispatched are discarded by that rollback.

`DeclDerivesCert` is `layered/Layered/Check/FootprintRustBridge.lean:49`; `Ready` and `HolderOK` are defined below. The structure specializes the stores at the dispatch input. Everything `submit_jobs_ok` (`layered/Layered/Check/EntryPointsSoundness.lean:2766-2833`) concludes about the snapshot, the frozen base and each worker's entry follows from `call`, `entry`, and the default-store lemma. In `submit_jobs_ok` specialize `Pstore` to the conjunction of ordinary pool validity and verdict provenance at the dispatch input. The bare default has empty values, signatures and verdicts and satisfies the fresh alternative by `storeInv_of_post_init`. If dispatch uses a seeded store, `base` gives the empty seed at this alphabet. Transport the resulting stores from input to fork with the returned snapshot equations. The last conjunct of `entry` retains ordinary validity for the owner's untouched pool at the old input throughout a pending batch. Join-loop stores appended by workers are interpreted at the batch snapshot before moving them to the growing owner. For an older store with generation `some g`, the generation/context agreement for the captured jobs follows from the job list at dispatch and the second alternative of `StorePoolEntryOK`.

```lean
structure ReachData where
  rows : U32 → Option env.Decl
  frames : List SavedFrame
  joined : List JoinedJob
  mid : List JobSlot
  last : List JobSlot
  batch : Option DispatchGhost

def jobRecords (Q : List SubmittedRecord) : List (Nat × SubmittedRecord) :=
  (Q.zipIdx.filter fun (q, _) => q.isJob).map fun (q, i) => (i, q)

/-- The cached context, when no refresh is due, resolves the kernel spellings as the input does now (`Input::context`, `parse/views.rs:804-818`). -/
def CachedContextOK (inp : parse.Input) : Prop :=
  KnownResolutions inp.env inp.context inp.context.known ∧
  inp.context.live = false ∧ inp.context.generation.val ≤ inp.generations.val ∧
  (inp.context_reset = false →
   inp.context_source = (inp.env.synthetic_installs, inp.views.current, inp.views.generation) →
   ∀ text, SpellingText text → ∀ o, parse.views.Input.spelling inp text = ok o →
     synthetic.resolve inp.env inp.context text = ok o)

structure InputReady (fullInd : Bool) (ij : InputJournal) (inp : parse.Input) (d : ReachData) : Prop where
  cut : CutReach ij.H ij.Q inp
  live : EnvOK inp.t inp.env synthetic.Context.LIVE d.rows
  phys : EntryPhys inp
  literals : LiteralAdmission inp
  defer : inp.defer_submit = false
  cached : CachedContextOK inp
  /-- The job records of the queue, in order, are the joined jobs, then the pending batch's, then the waiting ones. -/
  slots : (d.joined.map (·.toJobSlot) ++ d.mid ++ d.last).map (fun s => (s.idx, s.q)) = jobRecords ij.Q
  jobOf : ∀ s ∈ d.joined.map (·.toJobSlot) ++ d.mid ++ d.last, JobOf ij.H ij.Q inp d.rows s
  joined : ∀ j ∈ d.joined, JoinedOK ij.H ij.Q j
  waiting : inp.jobs.val = d.last.map (·.job)
  batch : match d.batch with
    | none => inp.pending_batch = none ∧ inp.pending.val = [] ∧ d.mid = []
    | some b => BatchReach ij.H ij.Q inp b d.mid
  /-- Contexts of one generation are one context, among the unjoined jobs and the cached context. -/
  gens : ∀ s ∈ d.mid ++ d.last, ∀ s' ∈ d.mid ++ d.last,
      s.job.context.generation = s'.job.context.generation → s.job.context = s'.job.context
  gensCached : ∀ s ∈ d.mid ++ d.last,
      s.job.context.generation = inp.context.generation → s.job.context = inp.context
  /-- Inline receipts, each at its own record. -/
  quot : ∀ pre q tail sig kq, ij.Q = pre ++ q :: tail → (qv q).submitted = .quotient sig kq →
      QuotEvidence index (v (ij.H.appendSubmitted pre)) (qv q) sig (quotKind kq)
  block : ∀ pre q tail params types, ij.Q = pre ++ q :: tail → (qv q).submitted = .block params types →
      (qv q).submittedSafe = true → BlockArm index fullInd (v (ij.H.appendSubmitted pre)) (qv q)
  pool : ∀ s ∈ inp.stores.val, StorePoolEntryOK inp d.rows s
  checks : (∀ W' ev', NativeOK W' ⟨inp.checks, ev'⟩ → StoreInv W' Ghost.init inp.checks ev') ∧
      HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native
  baseHolder : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2

/-- Even on poison, a later owned rollback may join this physical batch and import its error. -/
def FinishReady (inp : parse.Input) : Prop :=
  (inp.pending_batch = none ∧ inp.pending.val = []) ∨
    ∃ (H₀ : HistoryCut) (Q₀ : List SubmittedRecord) (mid₀ : List JobSlot) (b : DispatchGhost),
      BatchReach H₀ Q₀ inp b mid₀

structure InputReach (fullInd : Bool) (p : RustPrefix) (ij : InputJournal) (inp : parse.Input) (d : ReachData) : Prop where
  core : InputCore inp d.rows d.frames.length
  finish : FinishReady inp
  frames : d.frames.map (·.fr) = ij.frames
  frame : ∀ i s, d.frames[i]? = some s → FrameReach p ij.iid (d.frames.length - 1 - i) s
  transaction : inp.transaction = d.frames.head?.map (fun s => s.cp.owner)
  parents : ∀ i s, d.frames[i]? = some s →
    s.cp.parent = d.frames[i+1]?.map (fun older => older.cp.owner)
  journaled : EnvJournaled inp.env (d.frames.reverse.map (·.e0))
  chain : (d.frames.reverse.map (·.inpC.t) ++ [inp.t]).Pairwise TermsPrefix
  depUndo : ∀ s ∈ d.frames, DepUndoOK inp s
  ready : inp.transaction_failed = false → InputReady fullInd ij inp d
  failed : inp.transaction_failed = true → d.joined = [] ∧ d.mid = [] ∧ d.last = [] ∧ d.batch = none

structure SessionReach (fullInd : Bool) (p : RustPrefix) : Prop where
  inv : SessionInv p
  input : ∀ iid ij inp, (journal p).inputs iid = some ij → (endState p).inputs iid = some inp →
    ∃ d, InputReach fullInd p ij inp d
```

Notes on the fields.
- After rollback, the cached `inp.context` can resolve a spelling to a name the rollback removed. The next capture refreshes that context (`parse/transaction.rs:594-599`, `parse/views.rs:804-818`). This is why `InputReady` omits `EnvOK` at the cached context. For a queued job, use `JobOf.env` and `JobOf.known` at the context stored in the job.
- `CachedContextOK` retains all fourteen intrinsic `KnownResolutions` equations even while the cache is dirty. For a dead context, each of the fourteen resolutions is an array lookup in that context (synthetic.rs:97–106). A rollback therefore preserves these equalities even if a stored handle is no longer live. At reuse, the cache-source equation restores the physical spelling facts. At refresh, specialize `Known.resolved` at each of its fourteen fields and unfold the successful position lookup in `Context.new`. The restricted twelve-field `knownOK_of_context_new` is sufficient for the old physical engine helpers. Use all fourteen equalities for `Ready.known`.
- `JobOf.spell` is the stored-context fact behind `Ready.spellName` and `Ready.spellAll` on the kernel's spellings. At a `declare` it comes from `Input::context` returning either a context built from `Input::spelling` at that state or the cached one under `CachedContextOK`, read before the job's row is inserted (`parse.rs:1363-1364`); `Input::spelling` requires a declared row (`parse/views.rs:797-801`), and on a ready input the declared rows are the rows of the cut and the queue. `CachedContextOK` is kept because an insertion of a row named by a kernel spelling changes `synthetic_installs`.
- A failed input keeps `InputCore`, its frames and the journal's catalogue inclusion (`InputCoupled.catalogue`); its logical queue segments can be discarded. It keeps `finish` for the *physical* handles that a rollback may still wait on. If a failed declaration left a dispatch outstanding, take the previous or just-created batch’s historical `H₀,Q₀`, with its dispatch-time jobs and store facts. A builder on poison lifts only the owner prefix/rows/cells of this witness. If a failing automatic submit finished or retired the batch, take the idle alternative; the jobs still in `inp.jobs` need no certificate because rollback only clears them. There is no join of a physical handle without its snapshot. The saved frame’s proof supplies the restored input after rollback.
- `quot` includes the type record: its evidence is `QuotEvidence … .type`. A member uses its own `quotKind`. The pure semantic dispatch selects the separate type arm. The safe block field stores the inductive milestone’s `BlockArm` at this precise record and predecessor.
- `pool` and `checks` are written for the verifier image. The first conjunct of `checks` takes `NativeOK` as a hypothesis as shown, because a released store and the package store keep their verdict maps (`nbe.rs:654-670`). `StorePoolEntryOK` is stated under "Stores of the pool" below.
- `baseHolder` says that the base verdicts are keyed receipts at the input (`layered/Layered/Session/Reach.lean:323–325` at `caa8e93e65`). The Rust references of this note are at `1d988be105`. An empty pool seeds its store from them (`parse.rs:1893–1897`), so they are where the receipts of a seed come from. Among the calls of this alphabet only `Input::new` writes them, and it leaves them empty (`parse.rs:405`), so the clause holds there of an empty map. A thaw installs the verdicts its freeze recorded (`snapshot.rs:353`), which is why the clause is a holder and not emptiness; a thawed input owes it for those verdicts. `FrameReach.baseHolder` (`:171–172`) keeps the clause at each checkpoint, because an owned rollback restores the terms and the environment and leaves the base verdicts (`parse/transaction.rs:565–596`), and receipts do not follow a shrinking arena.
- `JobOf.closed` (`layered/Layered/Session/Reach.lean:212–213` at `caa8e93e65`) says that a job's type and its submitted value are closed terms of the input. The row gives this for the type and for a definition's body, and nothing else gives it for the body of a theorem or an opaque constant, which is a job input and not part of a row. `install` checks it when it queues the job (`input_install_safe_ok`, `layered/Layered/Check/DeclareFrames.lean:603`), and a later step keeps it because it only extends the node arena: an owned rollback, the one step that rewinds the nodes, clears the queue first (`parse/transaction.rs:568` at Rust `1d988be105`).
- `LiteralAdmission` records physical presence of the literal dependencies. The parser can skip its walk under a cached true `string_package`. A fresh input has an empty memo and a false flag. The only assignment of true follows successful lookups of every string support. Under catalogue extension the occupied rows, first text bindings and key cells persist. Checkpoint saves the flag and rollback restores it together with its original rows and memo (`parse/transaction.rs:513,575–585`). Apply the saved admission facts at those restored cells. The logical premise of string typing comes directly from the engine’s schema test in both modes.

**Stores of the pool.** The Lean text is `layered/Layered/Check/StorePool.lean:17–39` at `caa8e93e65`; the Rust references of this paragraph are at `1d988be105`.

```lean
inductive PoolEligible (inp : parse.Input) : env.Environment → synthetic.Context → Prop
  | captured : inp.context_reset = false → PoolEligible inp inp.env inp.context
  | queued {job : parse.Job} : job ∈ inp.jobs.val → PoolEligible inp inp.env job.context
  | batch {pb : parse.PendingBatch} {job : parse.Job} : inp.pending_batch = some pb → job ∈ pb.jobs.val →
      PoolEligible inp pb.env job.context

def StorePoolEntryOK (inp : parse.Input) (rows : U32 → Option env.Decl) (s : nbe.Store) : Prop :=
  (s.generation = none ∧ HolderOK inp.t inp.env s.verdict_known s.native ∧
    ∀ W reader, ∃ vs : NativeVerdicts, StoreInv W Ghost.init { s with native := vs } reader) ∨
  (∃ (tag : synthetic.Context),
    s.generation = some tag.generation ∧ tag.live = false ∧ tag.generation.val ≤ inp.generations.val ∧
    HolderOK inp.t inp.env s.verdict_known s.native ∧
    (∀ n, (n, true) ∈ s.native.contents.entries → n.val < arenaLen inp.env.names) ∧
    ∀ reader ctx, PoolEligible inp reader ctx → tag.generation = ctx.generation →
      tag = ctx ∧ ∃ (jobRows : U32 → Option env.Decl) (G : Ghost),
        (reader = inp.env → jobRows = rows) ∧ KnownOK reader ctx ctx.known ∧
        EnvOK inp.t reader ctx jobRows ∧ StoreInv (staticWorld inp.t reader ctx ctx.known) G s reader ∧
        (∀ lid, G.locals s.context.val lid = none))
```

*The store without a generation.* The alternative classifies a store. A pooled store without a generation is a default store, which is empty, or the seed an empty pool clones from the base's verdicts (`parse.rs:1893–1898`), handed back without a check. Its values hold in every world and at every environment under some verdict map. This is the form a reader needs: `Store::for_context` replaces the map when the reader's key differs from the store's (`nbe.rs:678–683`, `:708–715`), and `store_for_context_inv` (`layered/Layered/Nbe/Physical/InitEngine.lean:651`) takes the invariant in this form and asks `NativeOK` of the store's own map only at a matching key. At a matching key the reader obtains `NativeOK` from the keyed receipts at its own terms and environment and the resolution facts for its context. The fresh arm carries the owner's receipts, supplied by `baseHolder` for a seed. For a pending batch, `BatchReach.verdicts` and `BatchReach.poolAtBatch` supply the dispatch receipts at `b.post.t` and `b.pb.env` for the dispatched and still-pooled stores, respectively. The form is equivalent to the guarded one of `checks`: `storeInv_of_guard` (`layered/Layered/Check/RecordedStore.lean:25`) derives it from the guard taken at the world without native operations, and `StoreInv.mono_world_with_native` (`layered/Layered/Check/GenerateStages.lean:196`) gives the converse. The empty locals of `Ghost.init` hold by definition. The alternative has no bound on the name arena: its receipts grow with the terms, the names and the rows (`HolderOK.grow`, `layered/Layered/Check/HolderTransport.lean:81`), and an owned rollback, the one step that shrinks the name arena, empties the pool first (`parse/transaction.rs:569`). Both alternatives carry the receipts, so every pooled store has them (`StorePoolEntryOK.holder`, `layered/Layered/Check/StorePool.lean:42–46`).

*The tagged store.* `Store::for_context` sets the generation of the store it returns (`nbe.rs:708–715`), and `release_values` keeps it (`:652–660`). The values of a tagged store are owed only at the readers that can select it, those of `PoolEligible`: the captured context while no reset is pending, a queued job, and a job of the pending batch at the batch's environment. For such a reader of the tag's generation, the tag is the reader's context and the store invariant holds at the reader's environment over the owner's terms; a worker reads a fork with the same cells. A mask is why the clause is not owed at the current environment for every tag. It keeps the pool while it swaps partial definitions for axioms of their types, and it sets `context_reset` (`parse/transaction.rs:608–611`). The next capture then installs a context whose generation is above every tag, whatever the spellings resolve to (`parse/views.rs:805–820`), and `for_context` gives a job of another generation a default store with the verdict map and its key (`mask_reset_fields`, `capture_after_reset`, `for_context_after_reset`, `layered/Layered/Check/MaskStores.lean:9`, `:21`, `:41`). The test of the key is separate from the reset and runs on a matching generation too: `keep_verdicts_for` clears the map and sets the key whenever the context's known names differ from the key the verdicts were checked with (`nbe.rs:678–683`). A mask is refused while a job is queued or a worker is pending (`parse/views.rs:649–651`), and a commit that closes a module flushes before it restores the definitions (`parse/transaction.rs:539–541`), so no eligible reader of an old tag sees the swapped environment.

*What every tagged store keeps.* The receipts `HolderOK` at the current terms and environment: `pooled_verdicts` reads the map of every pooled store with a matching key, whatever its generation (`parse.rs:1900–1915`), and a mask keeps the rows that a receipt reads, since a partial definition is not unfolded. And the bound of its positive verdicts on the name arena: a verdict is recorded for a resolved constant, and the bound is what carries the store's world across a growth of the name arena, where a newly interned cell could otherwise make an entry one that the engine reads. An owned rollback clears the pool before any name or declaration is removed (`parse/transaction.rs:565–575`, `:599–603`).

## Physical inspections, view names and memory

For an input with `EnvRows inp.env rows`, `NameTablesOK inp.env`, in-memory term and level arenas, live view-free name keys, and empty view copy and local maps, the following arguments discharge the physical conclusions. They apply equally to a failed input. The structural premises here must be derived after every returned call, including an error return.

* For `getDecl`, `get_decl_spec` proves that a returned `.Ok d` is equivalent to `rows n = some d`. Substitute into `EnvRows.map`. For a returned `.Err e`, case on `rows n`. The `some d` case gives two incompatible results of the same call by the reverse implication; the `none` case gives the required lookup by `EnvRows.map`. Rust selects the dense table when present at `env.rs:628–638`; its agreement is precisely `EnvRows.dense` at `layered/Layered/Check/EnvOK.lean:42–54`.
* For `nameKey`, unfold `name_key_spec` and `Environment.name_key`; index the name-key arena. Apply the public `arena_index_cell` at `layered/Layered/Terms/Build.lean:340` to the indexed arena and its in-memory well-formedness proof. For `nameText`, `getLevel`, `getNode` use `name_text_spec`, `get_level_spec`, `get_node_spec` at lines 3279, 3307 and 3316 of the same file.
* The names and name-key arenas have equal length by `NameTablesOK` at `InternName.lean:87–94`, so liveness in the key arena also bounds the text index. For `nameCount` and both `termCounts`, apply `name_count_spec` or `term_counts_spec` at lines 3299 and 3325. Rewrite each modulus using `Nat.mod_eq_of_lt`: `InMemoryArenaWF.bounded` is `arenaLen a ≤ Usize.max` and `Usize.max = 2 ^ Usize.numBits - 1`. The same comparison already appears in `src/LeapRefinement/Terms/Arena.lean:159–173`. This proof does not need a separate 64-bit bound.
* For `visibleConstant` use `visible_constant_empty_local` at line 3345 and the empty lookup to construct the second disjunct of `RoutesTo`. For `declared` use `declared_spec` at line 3379, rewrite its routed name by the empty-local lemma, and substitute `EnvRows.map` for `rows`. Its visibility conjunct follows from `moduleViews_visible_none` at line 3413 (Rust `parse/views.rs:222–225`). In reverse, inversion of `RoutesTo` excludes its first disjunct using the empty lookup and identifies the key in the second. For `repeated`, both maps answer `none`. Unfold the two `contains_key` calls through their option lookup and `isSome`; the return is false and both alternatives of the specification contradict the empty lookups. For `viewGeneration`, `view_generation_spec` is definitional. The Rust reads for these four operations are in `parse/views.rs:683–687,821–823,849–851,861–862`.
* For `declarationName`, substitute `inp.views.current = none` in the extracted return. The result is `inp' = inp ∧ ret = n`. The direct lemma is `declaration_name_no_view` in `75d7010c5a:src/LeapRefinement/Session/Queries.lean:280`; the Rust return precedes every write at `parse/views.rs:697–710`. Supply `RoutesTo` from the empty local lookup when bridging to the earlier boundary.
* For `displayName`, the length-zero guards return `n` with the input intact at `parse/views.rs:826–830`. To establish `DisplayOf inp keys n n`, induct on the numeric slot with the assertion for every live slot of smaller index. `arenaCell_of_lt` yields its key. At root apply `DisplayOf.root`; at a string or numeral apply `strSame` or `numSame` with the induction hypothesis for the proper parent. The two empty lookups give `NotCopy` at each node. The extra structural invariant for this induction is `keys i = some (.Str p s) → p.val < i` and its numeral counterpart. It holds at allocation with a single root. Structural decoding is injective on occupied slots: invert the two name derivations at a common decoded name, apply the parent induction hypothesis in the string and numeral branches, and recover the same key. UTF-8 success determines the original bytes and the big unsigned type has one natural-valued field. The key-to-slot direction of `NameTablesOK` at `InternName.lean:92` now forces equal slots by functionality of `internGet`. This argument also applies to the frozen worker name cells when their lookups equal the dispatch capture. On an occupied interned key use preservation of its old cell. On a fresh key use liveness of its parent and the fact the new index equals the old length (`env.rs:470–476,507–517`, `InternName.lean:259–272`). The invariant must include names constructed internally by packages. A rollback to a prefix preserves the inequalities on exactly the retained cells.
* For `releaseMemErr`, unfold `transaction_ready` and the jobs/pending guard; each refusal returns the pre-state. For `takeRelease`, unfold the generated one-field update. Both proofs are in `75d7010c5a:src/LeapRefinement/Session/Queries.lean:248–277`. For `releaseMemOk`, invert those same tests. On `55f09f3508` the update clears `stores` and preserves `checks`. For the trim bind apply `trim_decoded_pages_unpacked` with `ArcGetMutLaw` and all nine components of `InputUnpacked`, each independent of the stores update (`M4Framing.lean:4046–4055,4076–4079`; Rust `parse.rs:2028–2040`). On `87d700b16a`, invert the same guards and induct on the index in `parse.rs:1878–1888`. At index i the vector has its original length, the first i slots contain the results of `release_values` on their original stores, and the remaining slots still equal their originals. One indexed update establishes the invariant at i + 1. In `nbe.rs:654–664` the released store keeps its verdict map, relevance signatures, generation and verdict heads. At the retained generation use `store_release_values_inv` (OuterNbe:313–341) with the actual prior `StoreInv`: `signaturesOK_reset` transfers both bitmask judgments and `storeInv_of_post_init` reconstructs the other fields with the initial ghost. Transfer the guarded native implication by the verdict-map equality and keep the store’s builtin resolution key. A package reset instead sets signatures to default and keeps only verdict data. The trim argument on the unpacked input is the same. In both images this gives `drained`, equal poison, declaration map and accessible handles; the verifier image can have a nonempty pool on return. Use the reviewed shared release postcondition. The pending empty-pool conjunct at 75d7010c5a, Obligations:69 and Statement:592, fails for this image; the pointwise release loop above gives the internal store invariant and the public drained/map/cell conclusions.

## Queue history and the checker input

Project the logical queue onto records which create a safe ordinary checker job. Retain the index into the unfiltered queue, the declaring event and the captured job for each result of the projection. In a ready session split that list, in order, into the already joined jobs, the jobs belonging to the pending batch, and `inp.jobs`. The middle list is empty when `pending_batch = none` and otherwise equals `pb.jobs.val`. For a joined ordinary record with predecessor h, retain the actual check-time `Wp, g, a`, its job and its original index, together with `DeclMetaleanSound Wp g job.decl job.value job.theorem` and `Ready h a Wp g (DeclInputNames Wp job.decl job.value)`. The first proof is universal in the eventual logical world (ParseSoundness.lean:552–575). The second relates that same physical world to this record’s predecessor. It remains usable after the dispatch snapshot is released. For the middle list retain the dispatch event's frozen terms, environment, starting store and the handle-to-closure implication. Each ordinary job's spelling context comes from immediately before its own row's insertion at `parse.rs:1361–1365`. For inline quotient and inductive checks retain the declaration event itself, at its unfiltered queue index (`declaration.rs:293–302`). Flagged records occupy their ordinary place in the unfiltered queue and consume no worker result. A duplicate extends neither list.

On a safe ordinary install append to the last list. Below threshold the extracted state updates only the queue and installation state. At the threshold the opening `finish` joins the middle list. An accepted join transfers its entries, still indexed by their original positions, to the first list. Dispatch takes the entire last list into the new batch and empties that last list (`parse.rs:1366–1369,2065–2084,2141–2150`). If an automatic submit fails while joining the prior batch, the new row and new job may both survive the error (parse.rs:1364–1369). Switch the input to the poisoned case, preserving settled rows, checkpoint data and structural invariants without requiring ready-queue correspondence. On rollback discard all three lists after its ignored finish; a saved checkpoint itself has empty lists because its opening flush succeeded. For a successful flush, identify the input to each step of the opening join, optional dispatch and closing join. Explicitly join the previous batch even when jobs have accumulated since dispatch. `submit_jobs_ok` returns the exact job list and the checking snapshot at dispatch, equal node and level cells on the frozen base, and the worker-entry conclusion conditional on the corresponding handle returning (`EntryPointsSoundness.lean:2766–2833`). The actual store is popped at dispatch (`parse.rs:2160–2171`). A final worker order is converted to the original positions by the return's coverage check (`parse.rs:1961–1985`). Only then traverse the full logical list in order, pairing each ordinary record with its indexed check. `Input::finish_package` checks synchronously and clears the checker store (`parse.rs:1148–1152`).

A snapshot environment can contain safe rows declared later than the job. Restrict its footprint to the record's strict predecessor, prove that all of the job's reads agree there, and use that job's own captured context. Physical presence in the dispatch snapshot alone cannot establish that an earlier world has a coordinate for a row. A ready input can carry a stale cached context immediately after rollback. `parse/transaction.rs:563–571,594–599` restores arenas and marks the cache dirty. `parse/views.rs:804–818` refreshes at the next capture. `WorldAgreesC` and `EnvOK.reservedNamed` must be instantiated at an actual check, with the appropriate context.

## Returned worker diagnostics

The external specialization at `generated/Kernel/FunsExternal.lean:350–356` is called on both verdicts. In both branches `settle_batch` installs the term state it returns (`generated/Kernel/Funs.lean:62403–62411`). Here are the required equations for the specialization, with `mapErrDiag` denoting that exact constant and `importDiag := Kernel.error.ErrorDiagnostic.import`.

```lean
mapErrDiag (.Ok x) t = Result.ok (.Ok x, t)
mapErrDiag (.Err e) t = (do
  let (e', t') ← importDiag e t
  pure (.Err e', t'))
```

On an error, the bind preserves outer Aeneas failure or divergence. On an outer return it yields the actual import derivation. No assumption of existence of a returning worker is used here. Both equations are absent from the pinned image and from the staged integration image at `6c262ae8e9`. The extraction worker owns the linkage. The present `hMapErrOk` at `EntryPointsSoundness.lean:4237–4239` constrains only an output tagged `.Ok ()`. `TermsExtend` at `src/LeapRefinement/EndStatement/Statement.lean:951–953` asserts preservation of old node and level cells; the physical induction also needs the meta cells, index metadata, arena shapes, and checkpoint prefixes.

The importer transports expression and level indices but copies constant names, projection owners and universe parameter names verbatim (`error.rs:480–486,509–532`). Its physical preservation lemma takes the actual captured worker syntax and asks nothing of those names, since the core bounds no name in a term cell. In ordinary worker execution `WorkerState.env` is borrowed from the dispatch snapshot and cannot intern a private name. That rules out interning, not the construction of a numeric operand, and no bound on the copied numbers is claimed or read. On a lost worker the generated panic diagnostic has no private syntax to import. For the extracted import body invert its return at `generated/Kernel/Funs.lean:100183–100209`. With no captured storage it returns the original terms. With captured storage it starts the importer with the original terms and empty source-to-target tables, imports the exception, then imports each provisional signature's type. The Rust loops are at `error.rs:366–385,461–489,491–537`. In a returned execution the expression and universe loops visit children before constructing parents. Maintain that each index in the importer caches designates an occupied target cell, and every prior target node, meta and level arena is a prefix of the current one. On an already memoized entry the target is identical. A not-ready entry pushes work without changing the target. A ready universe rewrites child arguments to the cached target indices and calls the level builder. A ready constant translates each universe by the level loop, then calls `Terms.constant`. Every other expression rewrites its recursive children and calls `Terms.node`. Apply the corresponding physical builder preservation lemmas to the rewritten node, and insert its actually returned index in the cache. Use induction on the finite returned loop derivation for these invariants; no termination claim for arbitrary input is needed. Fold the same invariant through exception fields, both local-context vectors and provisional types. A worker-private and a caller slot with equal numeric value may contain different nodes; the source test in `error.rs:560–610` exercises precisely this case.

For every outer return of the diagnostic importer in `settle_batch`, if the owner input satisfies `InputCore inp rows k`, conclude `InputCore {inp with t := t'} rows k ∧ TermsPrefix inp.t t' ∧ MapSame inp {inp with t := t'}`. The validity of the children and cache entries the importer reads is proved inside its loop from that return, with no premise on the source syntax. For fingerprints use pointwise preservation of occupied nodes, levels and keys and their children, and the unchanged declaration identities. Unpacked storage uses the builders’ in-memory tails. This lemma applies to the actual imported terms, including a re-interned suffix. Other updates of the settle loop are framed separately. In particular `finish` preserves `transaction`, the environment journals, checkpoint payloads, views’ journal marks and `dependency_undo` on both returned verdicts; they are outside the writes of the join/release/import loop. Compose its three arena prefixes with those saved for every frame.

Busy rollback ignores the Rust verdict of `finish` and needs preservation on either Rust result before it clears jobs and freezes and rewinds (`parse/transaction.rs:561–574`). Its physical proof has to use the exact saved snapshot, the proper-prefix relation on *all three* arena value lists, and the undo journals at the consumed frame. These are separate hypotheses in `layered/Layered/Check/Transaction.lean:989–1004`; its existing theorem explicitly assumes no pending batch. Commit and rollback against the wrong token perform their ownership test before any of these writes (`parse/transaction.rs:518–535,561–563`).

## Builders and the two returned representations of a constant node

For the node field the boundary requires literal equality of the returned cell, including the option around a constant's level vector. Strengthen the intermediate comparator lemma to `UniverseArgs.same a b = ok true → a = b`. In its existing proof the mixed option cases are already contradictory (Terms/NodeEq.lean:78–103). In the two-present case extract equality of the vector lists as in that proof and use extensionality of the proof-bounded vectors. In the two-absent case use reflexivity. Next strengthen `verified_node_eq_same_true` (same file, line 149) to literal equality. Reuse its same-constructor inversions. For constants apply the strengthened option lemma at the comparison itself; for numerals the model at models/KernelModel/BigUintTypes.lean:7 has only the field val; for strings use the existing string equality conclusion. On every other matching constructor, substitute the equal scalar children. Unmatched constructors cannot return true.

Replace the witness used inside `matches_hint_true` by the exact cell equation (Layered/Terms/Build.lean:27–45). Carry it through the two searches by induction on the returned loop derivation: a hit uses the comparison, a miss uses the induction hypothesis, and a fresh append returns the requested cell by `push_both`. Retain the old `Found` conclusion for consumers by pairing the requested node with reflexivity. This proves the strengthening of `terms_node_spec` at line 314 without requiring a second reachable invariant about all stored level-argument vectors. Unfold the public wrapper and substitute the returned terms to frame the declaration map and poison bit. For the name builders use `intern_name_tables` (InternName.lean:259–262), which already returns the literal key cell, on the returned intern call. For a fresh name the update is confined to the name structures and checking cache (env.rs:470–521), and on an occupied key the intern call returns the old slot.

## Duplicate declarations and theorem fingerprints

The core carries the operational cache predicate `FingerprintsValidFor inp inp.fingerprints` (`Layered/Check/Fingerprints.lean`). `FingerprintsValidFor inp f` quantifies over every successful entry in each of the four maps of `f`: for `constants[n] = h` it requires `ConstantFp inp n h`; for `names[n] = h`, `NameFp inp.env n h`; for `levels[l] = h`, `LevelFp inp.t inp.env l h`; for `exprs[e] = h`, `ExprFp inp e h`. Each constructor of these four relations reads its cell by the lookup the Rust loop performs (`try_get` on nodes, `index` on levels, `name_key`, `declaration_identity`) and states the 128-bit value as the result of the actual `absorb` calls on the children's values in operand order. The relations are functional (`ConstantFp.det`, `NameFp.det`, `LevelFp.det`, `ExprFp.det`) and the predicate holds vacuously on default maps (`FingerprintsValidFor.empty`). Transport is `FingerprintsValidFor.mono` along `FingerprintsAgree inp₁ inp₂`, which has four clauses: every successful node lookup, level lookup, name key and declaration identity of `inp₁` succeeds with the same value in `inp₂`. Every step that keeps the cache supplies all four. Cells preserved pointwise give the first three. For the fourth, a present constant has identity `Local(0), row = n` by the empty ownership maps and `parse/views.rs:551–567` (`declaration_identity_idle`), and subsequent fresh declarations and the diagnostic importer preserve it. Rollback at `parse/transaction.rs:568–571` clears the caches before handle reuse (`forget_fingerprints_valid`). A duplicate theorem checks with four fresh temporary maps (`declaration/identical.rs:399–410`), valid by `FingerprintsValidFor.empty`.

The receipts state the specified hash, by the relations `SpecFpName`, `SpecFpLevel`, `SpecFpConstId` and `SpecFpExpr` of `EndStatement/Statement.lean`. The bridge is one theorem by induction on the operational derivation, under the core at the same input: `ExprFp inp e h → SpecFpExpr inp e h.val`, with the companions `NameFp inp.env n h → SpecFpName (arenaCell inp.env.name_keys) n h.val`, `LevelFp inp.t inp.env l h → SpecFpLevel (arenaCell inp.env.name_keys) (arenaCell inp.t.u.levels) l h.val` and `ConstantFp inp n h → SpecFpConstId inp n h.val`. It is applied on the actual pre-declare input at the two places where a receipt consumes `preInputFingerprint`: fresh theorem installation (`ExactFreshRows`) and duplicate theorem success (`DuplicateMatches`). No receipt is stated in the operational form. The next paragraph is the arithmetic of that bridge.

To prove the returned hash, expand `storage::mix` at `storage.rs:262ff` and `absorb` at `declaration/identical.rs:133–145`. In each 64-bit lane take its natural value modulo 2^64 after each wrapping multiplication. Left rotation by 29 is the disjunction of the left shift by 29 and the unsigned right shift by 35. The disjoint high and low lanes reconstruct `specFpAbsorb`; two calls in high-low order give `specFpAbsorbWide`. For the byte loop at lines 148–159 induct on remaining length, using eight entries for a full chunk and zero padding for the last chunk. After copying j bytes the little-endian word is the disjunction of byte i shifted by 8i for i < j. For the natural-number loop at lines 162–176 pair consecutive base-2^32 digits. Two successive remainders give n modulo 2^64 and the residual quotient is n / 2^64. The final unpaired high digit contributes zero in the upper half, and zero input contributes no words. This is induction on n using the extracted digit model at `models/KernelModel/BigUint.lean:15–21,371–377`.

For the three postorder loops at `declaration/identical.rs:217–272,283–330`, maintain the four cache properties at every iteration; `fingerprint_of_valid` is the resulting statement: from validity of the entry cache alone it gives validity of the returned cache on both verdicts, and for a returned hash `ExprFp` of the hashed handle at the entry input and at the returned input. For a new name, its ready visit follows the visit to its prefix. For a new universe maintain that the children the ready branch reads have already been visited. For terms the app/lam/pi/let and projection branches put each recursive child over the ready marker. To justify that obligation even with duplicate scheduled visits, express the stack as sequential requests: discharging a request for x returns a cache extending the initial cache with a valid entry for x. Induct on the finite decoding of the requested cell for fresh visits (`ArenasOK.decodes` for a node, `LevelArenaWF.earlier` for a universe) and use immediate lookup on hits; a level cell that a returning loop reads exists by its successful `index`. `Equal::expr` and `Equal::level` return on equal handles before any lookup and compare names numerically, so a duplicate receipt needs the installed operand to decode structurally, a flagged row and a retained identity body included; that decoding is the row's own, at its cells. Extra entries created by a sibling only enable the hit branch. At the ready visit use the corresponding constructor, with the child proofs in operand order regardless of visit order. The constant case at lines 273–281 folds over its level slots with list induction. The failure on an undefined identity creates no entry for the failed parent; completed entries still satisfy the cache predicate. Restoring the cache after either Rust verdict at lines 114–118 preserves this fact. The theorem receipt claims equality to the specified fingerprint; it makes no inference from hash equality to equality of proof terms.

For comparison (`declaration/identical.rs:20–102`) use a separate invariant for each top-level `Equal` run. On return true, every pair inserted in its level or expression visited set either had identical live handles, or has matching constructors and scalar arguments and has scheduled each required immediate child pair. The loops empty their stacks on true. Pairs already in the set on entry have structural equality from the preceding successful comparison. To derive `UnivTreeEq` and `ExprTreeEq`, induct on the structural decoding of the installed operand, which is the old, right-hand operand of `Equal::signature` and `Equal::expr`, using its smaller decoded subtrees at matched children. For identical handles construct reflexivity from that same decoding, which supplies the exact structural names at parameters, constants and projections. The decoding is the installed row's own: validation and installation give it at the row's cells, and every later prefix of the three arenas and every saved frame keeps those occupied cells, so it is available wherever the comparison runs. For a visited pair take the recorded match and apply the induction to the scheduled children or the old comparison proofs. On success each child was either identical, already visited or inserted and inspected; early mismatch exits false. For constants invert the equal length and per-position level checks to obtain `List.Forall₂`. The option around an empty argument vector is immaterial to structural comparison. This proof permits sharing and repeated pairs and uses only returned true paths.

A true `identical_redeclaration` gives the exact signature name, parameter list and type comparison. Invert the match at lines 372–433: axiom gives both flags and absent identity, definition gives hints and its value comparison, theorem gives a compared body with theorem tag or the successful fresh fingerprint, opaque gives the body with the other tag, and quotient gives the kind string. Thus each present row satisfies `dupSingle`. The mutual block rejects duplicate names and partial overlap before running the single-row comparison at each occupied key (lines 445–468); zip each result with the row specified by the ordered list of keys. In a fully occupied mutual block each recursive result must be true by the occupied-key branch. This includes an identical list submitted with safe flags. For an inductive duplicate, the used set rejects repeated former/constructor names, and both presence tests cover all actual keys (lines 470–506). Use lines 516–548 for the former's retained identity, ordered constructors and mutual former list. Use lines 559–586 for the constructor, taking its retained identity before its current kind as in `constructorFields`. Total lookup and functionality of `EnvRows.map` identify each compared row with the arbitrary candidate in `PhysDuplicate`. The input is unchanged by the successful comparator branch of `declare_ok_dispatch`, so `MapDeltaMatches` forces the installed and removed lists empty. Empty submitted blocks do not yield an occupied duplicate.

## Quotient receipts

For `.type` specialize the common receipt below with `kq := KQuotKind.type`; its non-type and member-order implications are vacuous, and the Eq-row requirement remains. In the typed quotient branch of declaration.rs:297–301 the signature conversion copies the name, parameters and type directly and rejects repeated parameters (declaration.rs:167–189). In quotient.rs:19–112 every check borrows the same declaration and the final insertion moves it verbatim. Finish the successful receipt with its original flags, empty identity and singleton delta by map extensionality at the inserted key and at every other key. The absence of removals is forced by MapDeltaMatches. The duplicate path runs before this branch and contributes no settlement record.

For the type tree, use the result `RawTermDenotes (arenaCell inp.t.scope.nodes) decl.ty (quotSigRaw …)` at EntryPointsSoundness.lean:7541. Project constructors of the returned derivation; the four possible targets contain only bound variables, sorts, constants, applications and products. In each target the first sort mentions level u, and in the lift case the third domain mentions level v. A node in the original arena cannot refer to a subsequently appended level: take its original level cell using the stored sort's level bound, and use the forward level-arena extension to identify that cell with the parameter cell in the checker at lines 7539–7540. Slot zero is the occupied zero universe. The required quotient and constructor rows follow at lines 7542–7545. The Eq row and its constructor are checked for safety at quotient.rs:87–88. Recover the structural names for the prerequisites from their fixed unescaped spelling and the name-table interning equation. The resulting evidence uses the original call’s cells even if the package checker grew a separate working arena.

## Queries at the two arena captures

Fix the settled cut after the opening flush. The caller supplies operand denotations in the input arenas, while the checker can extend the arenas on each attempt. In `Stateful/Query.lean`, `queryPassCoupled_of_rows` composes the growth up to the final attempt with the growth during that attempt. `QuerySafeRows` relates the safe, non-partial physical rows to `Model.logical k.entries` at this same cut. For a true conversion, use the engine just after opening both operands. Its terms agree with the returned checker’s terms. For weak-head reduction and inference use the returned checker itself.

Track the store as well as the arenas across [retries](stateful-layer-frame.md#41-checker-runs-and-retries). The initial `QueryState` uses `with_verdicts_storeInv` with the receipts from `query_store_verdicts`. `query_answer_frameP` covers either verdict before `query_loop_simP` inspects `wanted`. Even a cancelled attempt can request a native verdict. In that case recover the store invariant from the returned checker, apply `queryAuthorized_stepP` to the authorization run and retry on the remaining legal replies. The next `QueryState` uses the updated terms and the returned store with its native map replaced. Transport the operand bounds and `has_free_at` checks to those terms.

With no pending request, `query_answer_soundP` interprets a successful `answer` on its consumed replies for every legal poll history. Opening and level checking do not poll, so `parse_query_open_src` and `parse_query_check_levels_src` give their source equations. The checker judgments come from `reduce_soundP`, `infer_soundP` and, on true conversion, `checker_defeq_trueP`. To interpret a given operand reading in the checker, `queryReadWithProj` supplies both `ExprDenotes` and `ExprProjTeleOK`. It transfers the projection evidence from the model reading using `exprProjTeleOK_iff_projTeleOK`. This covers projections in operands supplied by the caller even when the checker did not type-check them.

At zero binders the weak-head and inference proofs use the empty telescope and return no domains. At positive binder count `queryPeelBinders` finds the written binders and body, and `queryPeelToDAG` supplies the telescope reading. For inference, `queryPeeledNoFrees` traces a free occurrence in the body back to the operand, contradicting the transported guard. `queryPeelResult` reads the result at the returned checker’s cells. `queryReturnedDomainsToModel` transfers the domain agreement and `queryTypedToModel` transfers the typed readings, including the operand reading for inference. For true conversion at any binder count, `query_answer_defeq_true_of_sem` interprets both bodies under the first operand’s telescope at the same type. A false result asserts no inequality. On refusal after the opening flush, `query_simP` supplies `afterFlush` with the frame for the returned state, including any terms installed by the final attempt.

### Constructor-row consumers

At a former row use its completed `RowFieldExchange`. Specialize it at the universe assignment and parameter arguments by `instLevel` and substitution. For constructor formation, type the saturated positional constructor in its field context, apply the typed substitution sending positional variables to the corresponding public variables, then abstract the public telescope. This gives the two conclusions of `ctorHeadSpec_wf` (Metalean/Checker/Value/PartialHead.lean:792). For a public minor, compose its typed field substitution with the inverse exchange and extend across each IH using the field-domain conversions. This gives the case-adapter typing used by RecursorSpec.lean:522,815,905. For structure η and constructor ι, instantiate the two substitutions at the current parameters and use their inverse variable equations. These are the operations for which IotaAndQuotRules, ProjectionAndEtaRules and ConvAndCongRules use `TeleMatch` and its substitution lemmas. Earlier-head transports map the derivations through their environment and then specialize them at the consumer.

For a proposition with no indices and one constructor follow the stored type at its literal Π nodes. In ProjTypeRules.lean:2142–2150 apply `derives_constType_instMany_pi` to the exact written telescope and terminal reading in the constructor row. Track the physical Π body at each field and its written semantic counterpart. The chosen field-domain conversions identify the current domain with its positional type after interpreting the earlier fields. When the prefix substitution only provides projected values at used fields, apply the domain conversion in its restricted support context. This avoids assigning a value at the type of an unused data field. At the end, convert the written terminal application to the saturated inductive node and use inductive-head/Π disjointness. This also covers zero parameters and zero fields.

For a binder whose remaining raw body mentions it, the full Prop projection checks its domain is propositional and permits elimination into zero. Apply the decorated motive clause and `GenericProjOK.mk_of_earlier` using the prefix of already certified selectors. Process their levels in written order. At an ordinary field j, apply the decorated motive clause for j using the already identified levels of the required earlier fields. Uniqueness of the type of the motive and sort injectivity identify the certificate’s existential level with the ordinary level. The support implication also supplies the earlier certificates needed by the positional `GenericProjOK` constructor. In unchecked mode invert the projection representation (ProjTypeRules.lean:2053). Its `PropProjTelescopeOK` supplies the selector at every earlier raw use by the equivalence in the row. The same prefix supplies the companion for each intermediate projected field. For an avoiding body the chosen written reading omits that variable, including in its hidden projection parameters. Thus the tail has the literal weakening shape used in `ProjFieldsPermAux` (Motives.lean:1793–1821) and the captured environment only needs representations for accessed cells. This works even if a conservative use test evaluated an unused projection. The forward and backward use tests and the written tail replace the literal rewrite of the entire constructor to a Π ending in a saturated inductive node. For a non-Prop head use the field-level bounds and the typed inverse substitutions in the non-Prop projection argument (ProjTypeRules.lean:2861).

At a successful safe block, the inductive arm chooses each primary public field entry from the written domains before any positive head exposure. For a field domain choose its reading in the constructor-local scope given by its free IDs closed under earlier annotations and let values. Assemble full-context entries by weakening the same representatives. In the engine's family-axiom world, use `localsOK_filterMask_of_partialOK` (InductiveBridge.lean:2704) and `replays_strengthen_stage1` with that local set and an empty set of masked head names. Supply partial local representations in introduction order from the earlier annotations and their evaluation traces; operational strengthening gives cleanliness of the evaluated retained annotations and let values. The supported exposures and their conversions can then be transported through the block's family interpretation. Use the resulting exchange for the positional domains and for the remaining clean field dependencies, and the original written readings for raw occurrence tests. Transport to another checkpoint or footprint observer using the retained constructor placement, root cells, old row coordinates and mapped decoration.

## Agreement of a checker state with the world at its cut

In this section MO is Layered/Nbe/Motives.lean, IB is Layered/Check/InductiveBridge.lean and EPS is Layered/Check/EntryPointsSoundness.lean under the layered source directory.

### Setting

A check is a run of the checker on a physical world `Wp : Layered.Nbe.World` (MO's `World`: `node`, `srcLevel`, `level`, `decl`, `known`, `natOp`, `authorized`) with a spelling map `g : GenContextC` and key names `K`, reading node, level and key cells `nodes`, `levels`, `keys`. Bundle these functions and their measured lengths in `a : CapturedArenas`, as in Journal:29–42. At a check use `a.nameCount := arenaLen ev.name_keys`, `a.levelCount := arenaLen t.u.levels`, `a.nodeCount := arenaLen t.scope.nodes`, and the corresponding three `arenaCell` functions. Write `c := av a` for the six projected fields. For an engine using a frozen base or overlay prove the pointwise equations at its actual read interface. Lengths come from the storage, independently of its cell functions. The check is for a cut `h : Cut U32` (the strict predecessor of the record being checked, or the settled cut of a query) and a theory world `W` at that cut. `viewRow d` is the view of a physical row's `DeclInfo` (parameters, type, kind, the two flags) and `RowView.toInfo` the same four fields of a row view, so `viewRow d = r.row.toInfo` says the physical row at a slot is the cut's row.

The logical world the checker's theorems are applied to is the concrete counterpart of `W.logical index hE h c ps hnd` (interface, section 1.2): environment `W.E`, table `W.chk index h c`, cells `nodes`, `levels`, parameters `ps`, with any two flags. Call it `Lc W hE h a ps hnd u p`.

### Readiness

```lean
structure Ready (h : Cut U32) (a : CapturedArenas)
    (Wp : Layered.Nbe.World) (g : GenContextC) (K : U32 → Prop) : Prop where
  /-- The check's cells extend the cells every row of the cut was installed in. -/
  cellsLe : ∀ r ∈ h.rows index, CellsLe r.cells (av a)
  /-- One slot per name. -/
  canon : ∀ s s' nm, decodeName index (av a) s = some nm →
    decodeName index (av a) s' = some nm → s = s'
  /-- The physical world reads these cells. -/
  nodeEq : ∀ e nd, Wp.node e = some nd ↔ a.nodes e.val = some nd
  srcLevel : ∀ l u, Wp.srcLevel l = some u → a.levels l.val = some u
  levelEval : ∀ l v, Wp.level l = some v → RawUnivEval a.levels l v
  /-- Every installed row of the cut is the physical row at its structural name slot. -/
  rowAt : ∀ r ∈ h.rows index,
    ∀ s, decodeName index (av a) s = some r.name →
      ∃ d, Wp.decl s = some d ∧ viewRow d = r.row.toInfo
  /-- Every safe physical row the check can reach is a safe row of the cut. -/
  footIn : ∀ n d, CFootprint Wp g K n → Wp.decl n = some d → d.Safe →
    ∃ r ∈ h.rows index, r.safeRecord = true ∧
      decodeName index (av a) n = some r.name
  /-- A spelling the context resolves to a physical row is resolved at that spelling's own name. -/
  spellName : ∀ sp ∈ fixedSpellings, ∀ n, g.resolve sp = some n → (∃ d, Wp.decl n = some d) →
    decodeName index (av a) n = some sp
  spellIn : ∀ sp ∈ fixedSpellings, ∀ n, g.resolve sp = some n → (∃ d, Wp.decl n = some d) →
    ∃ r ∈ h.rows index, decodeName index (av a) n = some r.name
  /-- The context resolves the spelling of every safe row of the cut. -/
  spellAll : ∀ sp ∈ fixedSpellings, ∀ r ∈ h.rows index, r.name = sp → r.safeRecord = true →
    ∃ n, g.resolve sp = some n ∧ decodeName index (av a) n = some sp
  known : GenKnownMatch Wp g
```

`Ready` mentions no world of the theory and no typing. It also needs, of the cut alone, one fact beyond the theory plan's `CutWF`: every row of a safe record is safe (`r.safeRecord = true → r.row.Safe`); the theory plan's `RecordShape` has it for constants and quotients and states it for blocks.

### The lemma

```lean
theorem agrees_of_ready {h : Cut U32} {W : TWorld} (hwf : CutWF index h) (hE : EnvWF W.E)
    (hC : CatOK index h W) (hS : CutSem index h W)
    {a : CapturedArenas} {Wp : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    (hR : Ready h a Wp g K)
    (hNat : NativeAt h W hE a Wp)          -- the extraction milestone's native clause
    (ps : List U32) (hnd : ps.Nodup) (u p : Bool) :
    WorldAgreesC Wp g K (Lc W hE h a ps hnd u p)
```

`NativeAt` is exactly the `nativeSound` field of `WorldAgreesC` (MO:913–926) for `Wp` and this logical world; the native milestone instantiates it using the actual checker components and their authorization receipts, as specified under composition below. Proof, one field of `WorldAgreesC` (MO:862-960) at a time. Write `B := W.chk index h c`. Two facts are used throughout.

*(a) A resolved slot is a safe row of the cut.* If `B.resolve n = some occ` then, unfolding `onCoordinates` and `resolveAt`, `decodeName index c n = some nm`, `atName (h.named) nm = some occ` and `W.coord occ` is defined. By the theory plan's T1 (names are `Nodup` by `hwf`) there is `r ∈ h.rows` with `r.name = nm`, `r.occ = occ`; by `hC.dom`, `occ ∈ h.safeOccs`, and since placements are `Nodup`, `r.safeRecord = true`. By `hR.rowAt`, `Wp.decl n = some d` with `viewRow d = r.row.toInfo`, and `d.Safe` because rows of safe records are safe.

*(b) A safe-record row named by a fixed spelling is supported.* If `r ∈ h.rows`, `r.safeRecord = true`, `r.name = sp ∈ fixedSpellings`, then `B.support sp = some r.occ`: `supportAt` is `atName` at a fixed spelling, T1 gives `r.occ`, and `W.coord r.occ` is defined by `hC.dom`. Conversely `B.support sp = some occ` gives such a row, as in (a).

- `declSound`: given `Wp.decl n = some d` and `B.resolve n = some occ`, (a) gives the row `r` with `viewRow d = r.row.toInfo`. `hS.rows hE r` is `RowReads` in `W.logical … r.cells [] .nil`. Move it to the check's cells and parameters with `rowReads_lift` (IB:8393 under the views; its two logical worlds need not share `ps` or flags) along the identity environment map and the table extension of the theory plan's T4′ (`hR.cellsLe`), with `hdecInj` trivial for the identity. The relation bridge turns `RowReads` of `r.row` into the private `RowReadsAsC` of `d` with these same written constructor and exchange clauses.
- `resolveSafe`: (a).
- `resolvesSafeFoot`: `hR.footIn` gives a safe-record row `r` named by the slot's name; `W.coord r.occ` is defined (`hC.dom`), so `B.resolve n = some r.occ` by T1.
- `spellingsAgree`, for `sp ∈ fixedSpellings`, by cases as the field is stated (MO:869-879). If `g.resolve sp = none` and `B.support sp = some occ`, (b) gives a safe-record row named `sp` and `hR.spellAll` contradicts `none`. If `g.resolve sp = some n` and `Wp.decl n = some d` with `d` safe: `hR.spellName` gives `decodeName … n = some sp`; `CFootprint.ofSpelling` and `hR.footIn` give a safe-record row `r` named `sp`; then `B.resolve n = some r.occ` (T1) and `B.support sp = some r.occ` by (b). If `d` is not safe and `B.support sp = some occ`: (b) gives a safe-record row `r` named `sp`, `hR.rowAt` at the slot `n` (which decodes to `sp`) makes `d` its row, which is safe, a contradiction. If `Wp.decl n = none` and `B.support sp = some occ`: (b) gives `r`, `hR.spellAll` gives a slot `n'` resolved by `g` for `sp`, so `n' = n` (`g.resolve` is a function), and `hR.rowAt` gives `Wp.decl n = some _`, a contradiction.
- `knownMatch`: `hR.known`.
- `nodesAgree`, `nodesAgreeInv`, `srcLevelsAgree`, `levelsAgree`: `hR.nodeEq`, `hR.srcLevel`, `hR.levelEval`.
- `ctorCoordKind`: (a) gives the row `r` with `r.occ = occ`; `hS.ctorKind` gives `r.row.kind = .ctor …`; `viewRow d = r.row.toInfo` gives `d.kind = .Constructor …`.
- `reservedBuiltins`, its four clauses (MO:890-905): each hypothesis `g.resolve sp = some n`, `Wp.decl n = some d`, `d.Safe` gives `B.support sp = some occ` by the safe case of `spellingsAgree` just proved; the matching clause of `hS.reserved c` is the conclusion verbatim. The clause about `String.ofList` is deleted (theory plan, section 6).
- `nativeSound`: `hNat`.
- `propProjMotiveOK`: `PropProjMotiveOKStable.to_propProjMotiveOK` specialized at the target decoration and identity environment map from `hS.propProj`. The two uses in ProjTypeRules.lean:2238,2248 take the known decoration and the earlier selector certificates accumulated in written order.

No field uses anything about `Wp` beyond `hR` and `hNat`. In particular no field needs the physical world to contain only rows of the cut: later rows are unreachable from `K` and unresolved by `B`.

### What each check supplies

**Ordinary constant job** of record `q` with strict predecessor cut `h`, checked by a worker on forked terms `t₁` over the batch's environment snapshot `e₁` in the job's context `ctx`: `Wp := staticWorld t₁ e₁ ctx ctx.known`, `K := DeclInputNames Wp job.decl job.value`, cells those of `t₁` and of `e₁`'s name keys. The spelling map `g` is a ghost of the record: on a spelling the kernel's contexts resolve (`synthetic::SPELLINGS`, which contains the `Known` slots) it is the context's `names`; on every other member of the signed `fixedSpellings` (`src/LeapRefinement/EndStatement/Syntax.lean:308`) it is the slot naming the safe-record row of `h` with that name, and none when `h` has no such row. No check resolves a spelling outside `SPELLINGS` in a job context (`synthetic::resolve`, `synthetic.rs:97-106`, answers none there), so the check's certificate holds for every `g` that agrees with the context on `SPELLINGS`; the conversion from the certificate without a spelling map (`flush_derives_certs`) is stated for such a `g`.
- `cellsLe`: every row of `h` was installed before `q`'s `declare`; cells only grow from an installation to the dispatch snapshot (no rollback intervenes: a rollback empties the queue), and the worker's fork extends the snapshot (`TermsExtend`, `src/LeapRefinement/EndStatement/Statement.lean:951`).
- `canon`: apply injectivity on the owner at dispatch, then transfer each key cell to the worker by EPS:2786–2789. The snapshot itself has an empty name-intern map (env.rs:354–374).
- `nodeEq`, `srcLevel`, `levelEval`: the definition of `staticWorld` (`layered/Layered/Check/CheckSoundness.lean:247`) and `staticWorld_levels_eval` (EPS:8754).
- For `rowAt`, take a row of `h`. It is present at dispatch. The worker receives `EnvSnapshotOf ev s.env` and `EnvRows ev g.rows` together in `hsnapE`. The first gives equality of the declaration and name maps and of the name and key cells with the dispatch state (`Stateful/Flush.lean`). The second identifies the snapshot’s rows with the catalogue. The installed slot still decodes to the row’s name by `cellsLe`, so `canon` identifies any slot decoding to that name with the installed slot. At that slot use `staticWorld_decl_rows hsnapE.1` as in the worker’s proof of `hConeRow` in `Stateful/WorkerSoundP.lean`. The result is `some (declInfo d)` for the installed declaration `d`, whose view agrees with the row by the catalogue invariant.
- `footIn`: three facts. The names in the job's type and body are rows installed before its own row (`check_dependencies` at install, `parse.rs:1327-1339`; `dep_ok`, `layered/Layered/Check/NdjsonDeps.lean:1293`), and on an unpoisoned input the rows installed before `q`'s row are exactly the rows of `h`. Every row of `h` names only rows of `h` (constants: strictly earlier rows; block and recursor metadata: rows of the same record). Every spelling `g` resolves is a row of `h` (next item). The footprint is the closure of these under `CRowEdge` (`layered/Layered/Nbe/CTermNames.lean:35`), so it stays inside the rows of `h` although `e₁` holds later rows.
- `spellName`, `spellIn`, `spellAll`: the job's context is `Context::new(generation, names)` with `names[i]` the value of `Input::spelling(SPELLINGS[i])` immediately before the job's row was inserted (`parse.rs:1363-1364`; `parse/views.rs:797-801, 804-818`), which is the slot whose text is the spelling exactly when a visible row of that exact name is installed. This is a fact about the job as stored, to be kept in the reachable invariant for every queued or dispatched job; it is not a fact about `inp.context`. On the ghost part of `g` the three fields hold by its definition and `canon`.
- `known`: `Context::new` sets `known := Known::resolved(names)` (`synthetic.rs:86-89`; `knownOK_of_context_new`, EPS:338).

**Inline block check** inside the `declare` that queued record `q`, on the input before the call, in the context captured at the package's front: `Wp` is the static world at `Input::context()` of that input (the layered theorems then pass to their engine worlds themselves), `g` its resolution array, built as a job's is (`parse/views.rs:796-818` at `3ddc6d87ca`); outside a view a spelling resolves to its name exactly when that name has a row. The input is unpoisoned (`declare` returned `Ok`), so its catalogue is exactly the rows of `h` (the session invariant's `InputCoupled.catalogue`): `rowAt` and `footIn` hold with no dependency argument. Each later stage of the package captures its own context on the input with the block's provisional rows; those stages belong to the inductive milestone, as does this instance. A quotient check runs in the live context on private stores (`quotient.rs:91-108` at `3ddc6d87ca`) and needs no world agreement in this plan: its evidence is syntactic.

**Query**, after its opening flush on the drained input, in the live context, for the settled cut: `Wp` is the static world at `Context::LIVE` of that input and `g` its map (`resolve` is the name map, `synthetic.rs:100-108`). A live context may resolve a spelling to an interned name with no row; `spellName` is conditional on a row for that reason. As in the inline case, the catalogue is exactly the cut's rows; `K` is the names of the query term and its locals.

### Evidence from the checks

**`ConstEvidence`.** Fix a coupled `W` at `h`. Use the accepted job at its original index to obtain `DeclDerivesCert Wp job.decl job.value job.theorem` (FootprintRustBridge:49,1025–1029,1352ff). Apply the following fixed-context lemma, independently for this record’s observer.

For the generated worker, follow the [certificate construction in frame §4.1](stateful-layer-frame.md#41-checker-runs-and-retries). Split the selected job's run at `Store::for_context`, then induct over `check_declaration` attempts. Apply the typed proof at the final successful `check_typed` run with no pending request. A prior attempt may have reached a limit and still requested authorization. Carry its terms and store through the actual `authorized` run before building the next engine. The source certificate lemma alone supplies no equation for the whole worker.
```lean
theorem declDerivesCert_sound {Wp g d v thm} (known : GenKnownMatch Wp g)
    (cert : DeclDerivesCert Wp d v thm) : DeclMetaleanSound Wp g d v thm
```
Destructure the certificate as `Δ, τ, u, noLocals, safe, params, infer, whnf, isProp, checkValue`. Introduce `L, agree, ps, safeL` from ParseSoundness:552. Use `ps.trans params.symm` for the parameter equation at this single Δ. The proof starting at `hMInf` in CheckSoundness:360–447 is now directly applicable: use its two calls to `derives_sound` on these infer and whnf derivations, and its body call on `checkValue v hv`. In that script instantiate Δ′ with Δ, use `noLocals` and `safe`, substitute `isProp` for its theorem premise, and use the parameter equation already obtained. The three extensions of `EnvWF` are the calls to `EnvWF.snoc` at CheckSoundness:487–493. This argument needs only the 14 equalities in `GenKnownMatch`; store-generation equality serves the separate physical store invariant. It permits two jobs sharing the same captured context to have different observers. Take `hnd := JobOf.params`. At installation, `signature_into_decl_ok` (AddTyped:248–259) gives nodup and the exact submitted parameters. For a theorem or opaque row, setting its identity preserves those parameters. Both insertion and the queued job use the resulting shared declaration (87d700b16a, parse.rs:1181–1208). Apply the certificate to `Lc W hE h … job.decl.params hnd false false` with `agrees_of_ready`. It yields a reading `ty'` of `job.decl.ty` in the check's cells through `B`, its `ExprProjTeleOK`, `ty' : sort lv` with `lv = 0` for a theorem, uniqueness of readings up to conversion, and the same for the body. Then:
1. `job.decl.ty = sig.ty` and `job.decl.params = sig.params` (`Signature::into_decl`, `declaration.rs:167-189`).
2. From the check's cells down to `q.before`: `exprDenotes_shrink` and `exprProjTeleOK_shrink` (`layered/Layered/Check/ArenaShrink.lean:24, 66`) for the node cells, and for the table the theory plan's T4″: a reading through `W.chk index h c` of a tree that lies inside `q.before` (its node and level slots are occupied there: `DeclHandlesLive` of the `declare` event, `src/LeapRefinement/EndStatement/Calls.lean:589`, with the finite decoding of every occupied cell of the input before the call, its level references and the universe order; its key slots are occupied there because the submitted dependency walk resolved each constant and projection owner of the tree to a row of the predecessor, which is the `TreeIn.const` and `TreeIn.proj` evidence at the earlier keys, while `LevelIn.param` asks only for the level cell) is a reading through `W.chk index h q.before`.
3. From `chk` to `pub`: the theory plan's T5, T6.
4. Coherence at `q.before`: any other `pub` reading there goes to `chk` (T5), up to the check's cells (`reads_map` along T4′) and into the uniqueness clause of `DeclMetaleanSound`.

**Query evidence at the cut.** In `Leap.SessionTheory`, `QueryEvidence` requires `QueryPostT` for every world satisfying `EnvWF`, `CatOK` and `CutSem` at the cut. `query_arm` specializes that evidence to the diagram’s world. On the generated run, `query_simP` returns `Layered.Stateful.QueryPost`. Its success clause gives the frame, successful flush, `FlushInput` at the output, distinct denoted parameters, query and answer denotations and `Model.Answers` at the flushed entries. The [two arena captures](#queries-at-the-two-arena-captures) determine the cells used to prove that last judgment. `session_query_answer` combines the clause with the entry `Rep` to obtain the model step and output `Rep`. `module_query_answer` uses the module representation and preservation of `root_view` for the corresponding module step.

### Strings

Use the target `Engine::string_type` equation that refuses an unsupported schema in either mode. The declaration and query guards remain admission checks. At the physical step use the invariant at the actual test call, then `Inv.of_string_expansion_supported` to compose its engine postcondition. At the value callers (`value_type`, `checked_type`), invert the input’s `Read` at `.str e` and apply `ValsStrOK` to get its literal cell (StringsNats:533–542). At the syntax caller the `Node::Str` branch already supplies the literal cell at `e`. Instantiate the successful schema implication at that cell in either case. The result of the argument-free Rust helper supports the caller’s grade. An unsupported return contributes the engine frame and the error branch. A successful return supplies the same known name, named value and `W.StringTypeSchema e` to the IO or full constructor. Constructor expansion used for reduction continues to build the character list.

Give `Derives.stringIO` the schema premise of `stringFullSchema`. Remove the `Derives.stringFull` constructor for the constructor-checking fallback and its branch in the soundness induction (DerivesSound:55–59). Keep the inference and value motives: `sound_inferStr` needs the typing conclusion before its grade split, including in an unsafe scope (InferAndVTypeRules:626–639). For IO take `hf := sound_stringFullSchema hkm hknown hnamed hschema` and return `⟨hf.1, hf.2.1, fun h => nomatch h⟩`. The two footprints are definitionally equal by `Form.inputNames`; the last hypothesis equates different grades. For full use `hf` directly. Its proof decodes the signatures from the ten safe rows using `declSound`; its reserved typing fact is the Nat component (BuiltinAndConvRules:572–640). Delete the fifth conjunct of `reservedBuiltins`. Adjust the producers in ParseSoundness:2295,2394,2509,2619,2726 and EPS:1096, and the footprint restriction/consistency transports (FootprintConsistent:2559–2562). Carry the IO schema by the existing full-schema proof in each judgment induction, including world extension, rescoping, arena restriction, strengthening and the stage bridge. Eliminate the fallback cases and its typing cache from the physical store contracts in step with the extraction. This supplies engine soundness for both query and declaration consumers without a string premise on `agrees_of_ready`.

## Dependency closure behind `footIn`

`Ready.footIn` for a worker's check is produced from a closure property of the cut's rows and four physical facts about the check. The closure property is pure.

```lean
def NodeView.children : NodeView H → List H
  | .app f a => [f, a]
  | .lam d b => [d, b]
  | .pi d b => [d, b]
  | .letE t v b => [t, v, b]
  | .proj _ _ x => [x]
  | _ => []

/-- Node slot `e` is `root` or lies below it in `c`. -/
inductive Below (c : Cells H) (root : H) : H → Prop
  | root : Below c root root
  | child {e nd x} : Below c root e → c.node (index e) = some nd → x ∈ nd.children → Below c root x

/-- The term slots of a row that a check can enter: its type; its body when it is a definition; each rule's right-hand side when it is a recursor. -/
def RowView.termRoots (r : RowView H) : List H :=
  r.ty :: match r.kind with
    | .definition v _ => [v]
    | .recursor _ _ _ _ rules _ _ => rules.map (·.rhs)
    | _ => []

/-- The name slots a row mentions, read in `c`: the constants and projection owners below its term slots, and its block metadata. -/
def RowView.mentions (c : Cells H) (r : RowView H) (s : H) : Prop :=
  (∃ root ∈ r.termRoots, ∃ e, Below index c root e ∧
    ((∃ ls, c.node (index e) = some (.const s ls)) ∨ (∃ i x, c.node (index e) = some (.proj s i x)))) ∨
  (match r.kind with
   | .former _ _ ctors _ _ _ all _ _ => s ∈ ctors ∨ s ∈ all
   | .ctor parent _ _ => s = parent
   | .recursor _ _ _ _ rules _ parent => s = parent ∨ ∃ ru ∈ rules, s = ru.ctor
   | _ => False)

/-- Every node slot below the row's term slots is occupied in `c`. -/
def RowView.treeIn (c : Cells H) (r : RowView H) : Prop :=
  ∀ root ∈ r.termRoots, ∀ e, Below index c root e → ∃ nd, c.node (index e) = some nd

/-- The names whose rows a literal's reading needs (`NAT_LITERAL_NAMES`, `STRING_LITERAL_NAMES`, `kernel/src/term.rs:57-73`). -/
def natLitNames : List Lean.Name := [`Nat, `Nat.zero, `Nat.succ]
def strLitNames : List Lean.Name :=
  [`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons] ++ natLitNames

def RowView.hasNatLit (c : Cells H) (r : RowView H) : Prop :=
  ∃ root ∈ r.termRoots, ∃ e k, Below index c root e ∧ c.node (index e) = some (.natLit k)

def RowView.hasStrLit (c : Cells H) (r : RowView H) : Prop :=
  ∃ root ∈ r.termRoots, ∃ e text, Below index c root e ∧ c.node (index e) = some (.strLit text)

/-- Every row's terms lie in its own cells, mention only names of rows of the cut, and a row with a literal has the literal's support rows in the cut. -/
def RowsClosed (h : Cut H) : Prop :=
  ∀ r ∈ h.rows index, RowView.treeIn index r.cells r.row ∧
    (∀ s, RowView.mentions index r.cells r.row s → ∃ r' ∈ h.rows index, decodeName index r.cells s = some r'.name) ∧
    (RowView.hasNatLit index r.cells r.row → ∀ nm ∈ natLitNames, ∃ r' ∈ h.rows index, r'.name = nm) ∧
    (RowView.hasStrLit index r.cells r.row → ∀ nm ∈ strLitNames, ∃ r' ∈ h.rows index, r'.name = nm)
```

`mentions` is `CRowEdge` (`layered/Layered/Nbe/CTermNames.lean:35-60`) with the physical row replaced by the row view and `W.node` by `c.node`, without the safety condition on a definition's body (a superset): `Below` followed by a constant or projection-owner cell is `CTermNames` (:17-30), and the five metadata cases are `ctorInduct`, `recInduct`, `recRuleCtor`, `indCtor`, `indAll`.

**Lemma (`footIn_of_closed`).** Assume `RowsClosed h`, `hR.cellsLe`, `hR.canon`, `hR.nodeEq` and:
- (all rows) every row of `h`, safe or flagged, is the physical row at the slot naming it: `∀ r ∈ h.rows, ∀ s, decodeName c s = some r.name → ∃ d, Wp.decl s = some d ∧ viewRow d = r.row.toInfo`;
- (keys) `∀ n, K n → (∃ d, Wp.decl n = some d) → ∃ r ∈ h.rows, decodeName c n = some r.name`;
- (spellings) `∀ sp n, g.resolve sp = some n → (∃ d, Wp.decl n = some d) → ∃ r ∈ h.rows, decodeName c n = some r.name`.
Then `footIn`. Proof: show by induction on `CFootprint Wp g K n` that a physical row at `n` is a row of `h`: `Wp.decl n = some d → ∃ r ∈ h.rows, decodeName c n = some r.name ∧ viewRow d = r.row.toInfo`. `ofKey` and `ofSpelling` are (keys) and (spellings) followed by (all rows) and functionality of `Wp.decl`. `step`: every constructor of `CRowEdge Wp n m` has a physical row `dₙ` at `n`; the induction hypothesis makes it the row `r` of `h`; the edge says `m` is mentioned by `dₙ` read in the check's cells, and since `r`'s terms lie in `r.cells` (`treeIn`) and `CellsLe r.cells c`, the same cells are read, so `m` is mentioned by `r.row` in `r.cells`; `RowsClosed` gives a row `r'` of `h` with `decodeName r.cells m = some r'.name`, the theory plan's T3 gives the same in `c`, and (all rows) identifies a physical row at `m`, if there is one, with `r'`. Finally, for a safe physical row the row of `h` it equals is safe, and a safe row belongs to a safe record (`RecordShape`'s flagged case), which is `footIn`.

**Where the inputs come from.**
- For a safe constant, apply `dep_ok` on each submitted root before insertion (`parse.rs:1799–1806`, walk at `:2359`). Besides `TermStoreWF self.t.scope` it takes `TermCellsDecode self.t.scope`: every handle below `termLen` reads a node, `∀ k, k < termLen sc → ∃ x, termCell sc k = some x` (`Terms/Store.lean`). In an accepted walk each popped handle passed `view_node`; that successful lookup and `TermStoreWF` put the handle below `termLen`, and `TermCellsDecode` then gives the decoded node whose children and constants the walk reads. `TermStoreWF` alone does not give it. The intermediate rows (both worklist loops, `walk_pending_literals`, `plain_dependencies_literals`, the literal, mark and validate rows) take `TermCellsDecode` as an argument and forward it. `StoreOK.cellsDecode` (`Terms/CellNames.lean`) supplies it at the entry points, the validate loops and the Stateful declare steps, from their store invariant. In an active module view, `check_dependencies_in_imports` in `Check/ModuleScope.lean` passes the caller’s `TermCellsDecode` proof to `dep_ok`.
- The plain-mode literal companion `plain_dependencies_literals` takes `recording_deps = false`, `NameTablesOK self.env`, `TermStoreWF self.t.scope`, `TermCellsDecode self.t.scope`, `DepClosed self`, `LiteralAdmission self` and the same successful call. It concludes `self'.base_verdicts = self.base_verdicts`, `LiteralAdmission self'` and `∀ nm, LiteralAt (termCell self.t.scope) root nm → Spelled self.env nm`. Run the same worklist induction. On a marked root use its whole-subtree premise. The skipped unmarked leaves are bound, free and sort. The plain memo uses the marked-or-pending child invariant. At a visited Nat literal use the three lookups of `literal_dependencies`. At a string literal use the cached flag implication or the ten lookups before the flag is set (`parse.rs:2509–2519`). Positive lookup gives the structural key at that slot by the fixed spelling display lemma. On termination the worklist is empty. The output memo and flag satisfy both clauses at each new root. `DepUndoOK` and the frame’s saved flag recover these facts across rollback.
- In the recording case (`depS_loop_ok`), strengthen the unmarked, nonpending alternative of `LocalClosed` and the tracked-root invariant with absence of literals below that root.
- For flagged constants and mutual blocks the uninterpreted-expression walk checks each constant or projection owner against the group or the installed map and checks literal support at both literal cases (`parse.rs:1530–1607`). Quotient signatures mention only their checked prerequisites and contain no literal. The inductive milestone supplies the final block row trees, metadata membership and both literal support lists. Earlier rows retain all their witnesses under cut inclusion.
- For all rows, including the strengthened `Ready.rowAt`, use the catalogue of the unpoisoned input and the snapshot’s `EnvRows` and `EnvSnapshotOf` facts.
- (keys) for `K = DeclInputNames`: the job's own `check_dependencies`, as for `RowsClosed` of its row, at the cut before its row.
- (spellings), also `Ready.spellIn`: the stored job context resolves a spelling only to a row installed before the job's row (`Input::spelling`, `parse/views.rs:797-801`: the name must be a declared, visible row).

## Reserved names of constant records (`ConstNameOK`)

`ConstNameOK` is established at declare: `Input::install` validates the signature (`validate_signature`, `builtins::validate`) before it inserts the row and queues the job (`parse.rs:1817-1827`), and the flush's check does not validate again (`check.rs:18-50`). In the session proof `JobOf.name` carries the resulting fact about the captured record to `JoinedOK.name`. In the stateful proof `RepJobsModel` and `Model.Inv` recover the same exclusion from the job's model row (`stateful-layer-rep.md` §4).

**Lemma (`validate_kind_of_name`).** If `builtins.validate t env ctx d = ok (.Ok (), t')` and the text of `d.name` is `nm`: (i) if `nm ∈ quotientNames` (`layered/Layered/Builtins/Validate.lean:25-27`) then `d.kind = .Quot _`; (ii) if `nm` is one of `Eq`, `Nat`, `Nat.zero`, `Nat.succ`, `Bool`, `Bool.false`, `Bool.true` then `d.kind` is an `Inductive` or a `Constructor`. Proof: unfold `builtins.validate` as in `validate_reserved_safe` (Validate.lean:83-140) down to the test on the shape. (i) A quotient name has no reserved shape (`reserved_shape` is a chain of string comparisons, none a quotient name), so the `else` branch at `builtins.rs:77-83` is taken, which returns `Ok` only for `Kind::Quot`. (ii) For these seven names `reserved_shape` returns an `Inductive` or `Constructor` shape (`builtins.rs:163-184`; by the comparison chain, as in `reserved_shape_axiom_name`, `layered/Layered/Check/InstallFrame.lean:345`), and the match at `builtins.rs:88-116` returns an error unless the kind is the shape's.

A constant job has kind `Axiom`, `Definition` or `Opaque`, so its name's text is none of the eleven. The record's submitted name is the row's (`into_decl`), its text at the check is its text before the call (name cells only grow), and each of the eleven is a dotted spelling whose display text determines the structural name (`a_spelling_displays_one_structural_name`, `synthetic.rs:124-131`; `NameTablesOK`'s key display), which gives the statement on `NameDenotes index q.before.key`.

## The four reserved axioms and the worker's retained store

The composite in `fcebad51ec:parse.rs:2822–2837` takes the (node count, level count) before calling `builtins::validate`. It compares the lengths again on both verdicts and rewinds exactly when the pair changed. On success use `builtins_validate_priv_ext` (BuiltinsValidateFrame:1522) on the returned validation. In the equal-count branch use cell extension, equal original and final counts, and the in-memory bounds in both directions. An occupied cell with an index below the old length was already occupied there. Above that length both lookups are empty. The metadata count follows the node count from the paired-arena invariant. In the unequal-count branch apply `terms_rewind_private_at_base` (EPS:1504–1526) to the same shared bases, the original private flags and empty tails, the saved checkpoint and the grown store. Both branches give equal cells and lengths and fresh `StoreOK`, `LevelArenaWF`, `InstOK`. The rewind theorem, in addition to the cell equalities, must return private flags and original shared bases on the worker, so that equal lengths imply empty tails at the next job. The latter theorem works when the checkpoint is at the base: maintain this at every worker-job entry by the worker cell frame; a query has a different verifier checkpoint and needs the arbitrary-suffix frame. An error from the first kind/safety/arity check precedes construction. For later refusals in `expected_type`, stop the same builder induction at the first failed lookup; a mismatch after `same_structure` has the completed builder's frame. Both yield the private extension on the refused validation and the same count or rewind argument. The diagnostics here carry messages and existing environment names. No refused signature supplies a job certificate.

Replace `batchWorkerInv_step.hValEq` (EPS:3109–3110) at its use on the actual private worker before its check. From identical node, meta and universe cells, transport each row reading by induction on its cell derivation and use the fresh structural invariants for the returned terms. The worker's engine reads its frozen nodes and metadata. The retained store therefore refers to the same fork cells when the store is returned under budget. Use the actual checker return's cell frame at this point too. On the verifier image `87d700b16a`, a native miss during the check can itself rewind terms (`check.rs:45–54`, `native.rs:195–203`). The proof at the old pin of literal record equality cannot be applied to that retry. Remove the name exclusion from both flush contracts only with these composite cell frames. A refused validation returns before the worker starts the typed check and supplies no accepted certificate. Its diagnostic and store follow the failed-join invariant.

## Native verdict maps

On the verifier image `87d700b16a` no engine calls `native::authorized`. An engine reads its store's verdict map (`nbe.rs:3383-3386`) and stops when the map has no entry; the owner of the check then calls `authorized` on the terms it took back and runs the check again (`check.rs:17-56`, `parse/query.rs:57-69`), and an inductive package records its verdicts once, before any row of its block is installed (`record_package_verdicts`, `parse.rs:1949-1955` at `3ddc6d87ca`, the first statement of `check_block`, `inductive.rs:571`), in the context captured there and for the operations that context resolves. Its later stages take the store through `package_store` (`parse.rs:1936-1944`) and verify nothing. A quotient check uses private stores that hold no verdict. A verdict is computed once and kept: in the worker's store across jobs, in the pool across batches, and across contexts. At `3cedaf4a3f`, `Store::keep_verdicts_for` compares the entire `Known` value, including absent slots. Both `for_context` and `Engine::new` apply it before a checker can use the map. `package_store` applies it through `for_context` before seeding from a matching base, and `pooled_verdicts` selects base and pooled maps by the same equality. Work stealing and cold replay can run a job captured before the preceding job’s context. Comparing only the five result heads would allow a cached verification that resolved a later `String` declaration to enter a cut that precedes it.

```lean
def knownTexts : List Str :=
  ["Nat", "Nat.zero", "Nat.succ", "String", "String.ofList", "Char", "Char.ofNat",
   "List", "List.nil", "List.cons", "Bool.true", "Bool.false", "eagerReduce", "And"].map toStr

def knownOptions (k : nbe.Known) : List (Option U32) :=
  [k.nat, k.nat_zero, k.nat_succ, k.string, k.string_of_list, k.char_, k.char_of_nat,
   k.list, k.list_nil, k.list_cons, k.bool_true, k.bool_false, k.eager_reduce, k.and]

def KnownResolutions (ev : env.Environment) (ctx : synthetic.Context) (k : nbe.Known) : Prop :=
  ∀ i text o, knownTexts[i]? = some text → (knownOptions k)[i]? = some o →
    synthetic.resolve ev ctx text = ok o

def HeadsKept (evs : env.Environment) (ctxs : synthetic.Context) (evt : env.Environment) (ctxt : synthetic.Context) : Prop :=
  ∀ text ∈ knownTexts, ∀ m, synthetic.resolve evs ctxs text = ok (some m) → synthetic.resolve evt ctxt text = ok (some m)

def declSafe (d : env.Decl) : Prop := d.unsafe_ = false ∧ d.«partial» = false

/-- A kind whose row contributes only its type to a footprint when the row is flagged. -/
def plainKind : env.Kind → Prop
  | .Axiom | .Opaque | .Definition _ _ => True
  | _ => False

def PartialShape (ev : env.Environment) : Prop :=
  ∀ n d, lookupDeclInMap ev.decls n = ok (some d) → d.«partial» = true → plainKind d.kind

/-- Occupied slots, safe declarations and the type of each flagged declaration persist. -/
def RowsKept (evs evt : env.Environment) : Prop :=
  ∀ m d, lookupDeclInMap evs.decls m = ok (some d) →
    ∃ d', lookupDeclInMap evt.decls m = ok (some d') ∧
      (declSafe d → d' = d) ∧
      (¬ declSafe d → ¬ declSafe d' ∧ d'.ty = d.ty ∧
        (¬ plainKind d.kind → d.«partial» = false → d'.kind = d.kind ∧ d'.«partial» = false))

/-- The term slots of a physical row a check can enter, and the names its block metadata holds. -/
def declRoots (d : env.Decl) : List U32 :=
  d.ty :: match d.kind with
    | .Definition v _ => [v]
    | .Recursor _ _ _ _ rules _ _ => rules.val.map (·.rhs)
    | _ => []

def declMeta (d : env.Decl) : List U32 :=
  match d.kind with
  | .Constructor ind _ _ => [ind]
  | .Recursor _ _ _ _ rules _ ind => ind :: rules.val.map (·.ctor)
  | .Inductive _ _ ctors _ _ _ all _ _ => ctors.val ++ all.val
  | _ => []

inductive NodeBelow (nodes : Nat → Option expr_ast.Node) (root : U32) : U32 → Prop
  | root : NodeBelow nodes root root
  | child {e x c} : NodeBelow nodes root e → nodes e.val = some x → c ∈ nodeChildren x → NodeBelow nodes root c

def Spelled (ev : env.Environment) (nm : Lean.Name) : Prop :=
  ∃ (n : U32) d, nameGet ev (toStr (nm.toStringWithSep "." false)) = ok (some n) ∧
    NameKeyDenotes (arenaCell ev.name_keys) n nm ∧ lookupDeclInMap ev.decls n = ok (some d)

def LiteralAt (nodes : Nat → Option expr_ast.Node) (root : U32) (nm : Lean.Name) : Prop :=
  ∃ e, NodeBelow nodes root e ∧
    (((∃ k, nodes e.val = some (.Nat k)) ∧ nm ∈ natLitNames) ∨
     ((∃ x, nodes e.val = some (.Str x)) ∧ nm ∈ strLitNames))

structure LiteralAdmission (inp : parse.Input) : Prop where
  cached : inp.string_package = true → ∀ nm ∈ strLitNames, Spelled inp.env nm
  memo : ∀ root nm, DepMarked inp root → LiteralAt (arenaCell inp.t.scope.nodes) root nm → Spelled inp.env nm

/-- Every name a declared row mentions is declared, and a row with a literal has the literal's support rows declared. No typing, no cut, no safety. -/
structure DeclsClosed (t : term.Terms) (ev : env.Environment) : Prop where
  partialShape : PartialShape ev
  consts : ∀ m d, lookupDeclInMap ev.decls m = ok (some d) → ∀ root ∈ declRoots d, ∀ n,
    ConstReach (arenaCell t.scope.nodes) root n → ∃ d', lookupDeclInMap ev.decls n = ok (some d')
  blockMeta : ∀ m d, lookupDeclInMap ev.decls m = ok (some d) → ∀ n ∈ declMeta d,
    ∃ d', lookupDeclInMap ev.decls n = ok (some d')
  nat : ∀ m d, lookupDeclInMap ev.decls m = ok (some d) → ∀ root ∈ declRoots d, ∀ e k,
    NodeBelow (arenaCell t.scope.nodes) root e → arenaCell t.scope.nodes e.val = some (.Nat k) →
    ∀ nm ∈ natLitNames, Spelled ev nm
  str : ∀ m d, lookupDeclInMap ev.decls m = ok (some d) → ∀ root ∈ declRoots d, ∀ e x,
    NodeBelow (arenaCell t.scope.nodes) root e → arenaCell t.scope.nodes e.val = some (.Str x) →
    ∀ nm ∈ strLitNames, Spelled ev nm

structure NativeVerifierRun (t ev ctx vs n t' vs') (owner : Option InputId) (used : Cursor pureSignature) : Prop where
  legal : AllReplies (LegalReply pureClosures owner) used
  returns : let body := Twin.Body.Kernel.native.verify t ev ctx vs n
    body.eval body.entry used = ok ((true, t', vs'), [])

inductive NativeMatch : term.Terms → env.Environment → synthetic.Context → U32 → Prop
  | run {t t' ev ctx rows k vs vs' n owner used} :
      StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t → EnvOK t ev ctx rows →
      FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base →
      nbe.Known.new ev ctx = ok k → KnownResolutions ev ctx k → DeclsClosed t ev →
      (∀ m, (m, true) ∈ vs.contents.entries → NativeMatch t ev ctx m) →
      NativeVerifierRun t ev ctx vs n t' vs' owner used → NativeMatch t ev ctx n
  | grow {ts tt evs evt ctxs ctxt n} :
      TermArenasExtend ts.scope tt.scope → ArenaExtends ts.u.levels tt.u.levels →
      IndexExtends evs.name_keys evt.name_keys → IndexExtends evs.names evt.names →
      HeadsKept evs ctxs evt ctxt → RowsKept evs evt →
      NativeMatch ts evs ctxs n → NativeMatch tt evt ctxt n
  | shrink {ts tt ev ctx rows n} :
      StoreOK tt.u.levels tt.scope → LevelArenaWF tt.u.levels → EnvOK tt ev ctx rows →
      TermArenasExtend tt.scope ts.scope → ArenaExtends tt.u.levels ts.u.levels →
      NativeMatch ts ev ctx n → NativeMatch tt ev ctx n

def VerdictsOK (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (vs) : Prop :=
  ∀ m, (m, true) ∈ vs.contents.entries → NativeMatch t ev ctx m

def NativeOK (W : World) (R : Rd) : Prop :=
  ∀ (n : U32) (yes : Bool), (n, yes) ∈ R.s.native.contents.entries → yes = true →
    ∀ op, W.natOp n = some op → W.authorized n
```

The origin of a receipt is a run of the generated verifier (`NativeVerifierRun`, `layered/Layered/Check/VerdictProvenance.lean`): a list `used` of replies, each legal for the simple host, on which the body of `native.verify` at the origin's terms, environment, context and map returns `true` and consumes all of `used`. It is not the equation `native.verify … = ok (true, …)` of the extracted function, because the verifier's engine reads the cancellation flag and capacities, and what a run of an entry body gives about a call inside it is that call's run on the replies it consumed. `NativeVerifierRun.of_run` cuts that segment out of any legal cursor on which the verifier returned `true` with a suffix left, so every caller supplies it: the miss of `authorized` in a query or a worker, and the `record` passes at the start of an inductive block (`take_package_store`) and in `freeze`.

The fourteen fields follow `GenKnownMatch` (Motives:90–104). `KnownOK` at EnvOK:99–110 constrains twelve slots. At a live context unfold the successful `Known.new` and `Known.resolved`; at a job use its captured `Context.new` resolution array. Both give the additional `eagerReduce` and `And` equations. When a lemma accepts an arbitrary context with an arbitrary cached `known` record, carry these two equations explicitly at the run, just as for the other twelve. In the definition of `NativeMatch.run` they are the premise `KnownResolutions`. `NativeMatch` keeps its place in `engineWorld.authorized` (`layered/Layered/Check/EngineWorld.lean:64-65`), so the `nativeSound` field of `WorldAgreesC` and `NativeAt` above keep their statements. `VerdictsOK` is unguarded because `verify` caches dependencies it finds by normalized spelling (`native.rs:165, 181-187`), which may have no engine-facing operation name; the engine's `NativeOK` is guarded because the engine tests the display name before it reads the map.

`Spelled` takes the text of `nm` as its components joined by dots, without quoting (`layered/Layered/Check/EnvInvariant.lean:199–202` at `e53aa5d7e8`). It is used at the names of `natLitNames` and `strLitNames`, whose components are plain, so for them the join is the text the kernel displays. For each literal support name, `bv_strLit` and `denotes_display` identify the bytes of the joined text with the display bytes at the slot denoting that name.

**The origin premise and the transport of rows.** `Closure::of` skips a constant that has no declaration (`87d700b16a:kernel/src/native.rs`, the `continue` after `env.decls().get(&n)`), and `EnvOK.tyClosed` says only that a row's terms have no free variable, so a run by itself does not say that what a row mentions was declared when it ran. `DeclsClosed t ev` says it: constants and projection owners below a row's type, definition body and rule right-hand sides (`ConstReach`, `layered/Layered/Check/NdjsonDeps.lean:30-33`), the names in its block metadata, and for a literal cell the rows spelled by the literal's support list. It is the physical image of `RowsClosed` and has the same sources.

*Producer (`declsClosed_of_cut`).* Let `c` be a cut with `CutWF index c`, `RowsClosed index c` and every row's cells below the cells of `(t, ev)`; take `PartialShape ev` from the owner’s `InputCore.partialShape`, and let every declared row of `ev` be the row of `c` at the slot naming it (`PhysicalCatalogueEq` against the entries of `c`, with `NameKeysOK ev`). Then `DeclsClosed t ev`. Proof: a declared row `d` at slot `m` is a row `r` of `c` with `viewRow d = r.row.toInfo`; `declRoots d` and `declMeta d` are `r.row.termRoots` and the metadata list of `mentions` under the view; by `treeIn` and `CellsLe r.cells` the cells at and below a root are the same in `r.cells` and in `t`, so `ConstReach` from a root in `t` is `Below` followed by a constant or owner cell in `r.cells`, a literal cell below a root in `t` is `hasNatLit` or `hasStrLit`, and `RowsClosed` gives a row `r'` of `c` with the mentioned slot decoding to `r'.name`, or named by the support name; `r'` is a declared row of `ev` at the slot that decodes to its name, which for a mentioned slot is that slot (one slot per name, `NameKeysOK`), and for a support name is the structurally named slot returned by `nameGet` (`NameKeysOK.spelling` and the fixed spelling display calculation). For the ten literal names the components are nonempty ordinary letters, there is no numeric component, and the renderer quotes a component containing a dot. Invert successive unquoted components of the display to recover precisely the indicated dotted key. The theorem and opaque rows expose only their types on both sides of the view. Their separate submitted bodies are job inputs. At the callers of `authorized`: a worker runs on the dispatch snapshot, whose declarations are the owner's at the dispatch (`BatchReach.call`, `submit_jobs_ok`), where the catalogue is the cut with its queue, plus the row being installed when the dispatch is the automatic one inside a `declare`, whose own walk has just succeeded; its fork has the dispatch cells. First prove closure in the dispatch owner with its full `NameKeysOK`. Copy the lookup and key-cell derivations to the snapshot using equality of the declaration map, display map, name cells and term trees (`env.rs:354–370`). Only the owner needs the inverse interning table. Keep this result in `BatchReach.origin` for the worker and any cold replay. A query runs after its flush on the settled cut. A package records before it reserves a name (`inductive.rs:572`, `quotient.rs:21`), on the catalogue of the cut and queue. In each case `c` is `v (ij.H.appendSubmitted ij.Q)`, extended by the one record in the automatic-dispatch case, and its facts are `InputReady.cut`. In Lean the producer is `declsClosed_of_cut` (`layered/Layered/Session/DeclsCut.lean:350` at `e53aa5d7e8`), and `InputReach.declsClosed` (`:363`) applies it at a ready input coupled to its journal, with the catalogue equation taken from the coupling's settled catalogue; `InputReach.declareEntry` (`:375`) has its `DeclsClosed` from there.

Classify each row in the environment of the original verification. Each safe origin row persists identically. Every flagged origin row stays flagged with its original type. For a plain origin kind the only footprint edges are through that type: `CRowEdge.defVal` requires safety. For a nonplain flagged origin kind, `DeclsClosed.partialShape` gives a false partial bit. Each `grow` preserves the kind and the false bit, so the same implication applies at the next transport. A `shrink` keeps the environment and preserves the rooted cells below the surviving declarations by its target `EnvOK`. Thus every edge of a flagged origin row is present at the consumer, through arbitrarily many transports. Apply this statement about the original row when transferring a footprint.

The empty catalogue satisfies `PartialShape`. Single and mutual definitions are the only typed admission arms that set the partial bit (`declaration.rs:263–335`); the block’s local frame gives this fact for installed rows on both return paths, including provisional debris. Reads and arena growth preserve the row map. Copy the property to the dispatch snapshot and restore it from the saved checkpoint on rollback. Outside this alphabet the artifact decoder excludes partial on every nondefinition in the accepted kind/identity/group match (`artifact/decls.rs:551–581`). The packed snapshot decoder reads independent flag bits (`snapshot.rs:515–603`); a producer using such a base for a fresh verification owes its catalogue evidence.

**Contract of the verifier's runs.** The three statements are about returning runs of the generated bodies on a cursor of legal replies, of which the run may leave a suffix (`layered/Layered/Check/NativeVerdicts.lean`). Each takes `StoreOK`, `LevelArenaWF`, `InstOK t`, `EnvOK t ev ctx rows`, `FlatBaseOK` for `ev.name_keys.base`, `nbe.Known.new ev ctx = ok k`, `KnownResolutions ev ctx k`, `DeclsClosed t ev` and `VerdictsOK t ev ctx vs`. Their common conclusion is `NativeRecordPost t t' ev ctx rows vs'` for the returned terms `t'` and map `vs'`: `StoreOK`, `LevelArenaWF`, `InstOK`, `EnvOK` and `DeclsClosed` at `t'`; the term cells and the level cells of `t'` are those of `t`, and the six term arenas hold the same values (`TermArenasEq`); each base keeps its flat backing (`PackingKeep`) and the free-bound arena is the entry's; and `VerdictsOK t' ev ctx vs'`. (a) `native_verify_frameP`: a run of `native.verify`, with either verdict, gives the post. Its map is the one after the dependency loop, so its positive entries beyond the entry's are those the dependency subruns recorded. (b) `authorized_verdictsP`: a run of `native.authorized` returning `b` gives the post and `b = true → NativeMatch t' ev ctx n`. A hit returns the entry terms and the same map, and the receipt is the map's. A miss contains the run of `verify`, and (a) gives the post before the insertion. When that run returned `true`, `NativeVerifierRun.of_run` cuts its consumed segment, `run` applies at the entry state with the provenance of the entry map, and the receipt moves to `t'` along the equal cells; the insertion at `n` adds this receipt, and the other positive entries are those of the post. A `false` adds no positive entry. (c) `record_frame_verdictsP`: a run of `native.record` gives the post, by (b) at each operation. `PackingKeep` keeps the flat base of each of the seven storage arenas and of the level arena exactly, and that of the level map under the law of `Arc.get_mut`. The post has no clause for lease counts, the hint index, the storage base length, or which fork an arena belongs to ([stateful-layer-frame.md](stateful-layer-frame.md), Step 6).

**Existing lemmas.** `NativeMatch.mono_ctx`, `mono` (`layered/Layered/Check/NativeMatches.lean:416-436`), `nativeMatch_of_safe_decls` (`layered/Layered/Check/M4Views.lean:363-372`) and both directions of `authorizedAgrees` (`layered/Layered/Check/Transaction.lean:839-848`) are `grow`; `NativeMatch.of_extends` (NativeMatches.lean:495-499) is `shrink`; `NativeAuthorizedFrame` (`layered/Layered/Check/TermStep.lean:30-34`) is `shrink` one way and `grow` the other. Their declaration-row hypotheses stand, with one exception: `nativeMatch_of_safe_decls` assumes only that safe rows persist, which no longer suffices; its hypothesis `hdecl` becomes `RowsKept evs evt`. In the backward authorization step of `worldAgreesC_of_safe_decls_eq` take `RowsKept ev' ev`. Both mask callers (M4Views:1472,2332) prove it using domain equality and the mask frame. At a changed slot the two physical rows have equal type and are flagged. Selection transports from the masked axiom to the original, so the source kind is plain. Restoration transports from the original to the masked axiom, so the source partial bit is true. At an unchanged slot use row equality. The outer mask, view, restore and idle commit results therefore have their world transfers for arbitrary selected originals. `mono_ctx` and `mono` keep every row and `authorizedAgrees` has equal lookups, using `TermArenasEq` for the six physical term columns in both directions.

For `flush_metalean_sound` and `flush_derives_certs` at an arbitrary nonempty dispatch, take `DeclsClosed inp.t inp.env` and `HolderOK` for the incoming store maps at their recorded keys, including the base map used to seed a store. These are entry facts for the actual verification and the cache-hit branches. The session supplies them from its dispatch owner. In the registered in-view declaration/flush/commit chain, expose these premises at the pre-flush input `inp2` (M4Artifacts:7784, Claims:240). Forward them through the wrappers that perform successful nonempty checking. The failed-flush/rollback claim uses the physical error frame and its saved world; the import claim uses the physical/journal conclusions (Claims:318,435). Neither uses the origin contract. The legacy input-coupling predicates retain their domains.

**An engine run.** The owner holds `VerdictsOK en.t en.env en.context store.native` when it builds the engine, which gives the guarded `NativeOK (engineWorld en) R`. The run's postcondition states `en'.s.native = en.s.native` on either verdict (the read at `nbe.rs:3386` is the engine's only access), and `VerdictsOK` moves to the returned terms by `grow`. `NativeOK.mono_world` needs `natOp` reflected at its call site, or the target is built from the transported `VerdictsOK`.

**Clause of the reachable invariant.** Write `HeadsAt ev ctx hs` for: every head `hs` records is resolved alike by `ctx` in `ev`.

```lean
def HeadsAt (ev : env.Environment) (ctx : synthetic.Context) (hs : nbe.Known) : Prop :=
  ∀ i text m, knownTexts[i]? = some text → (knownOptions hs)[i]? = some (some m) → synthetic.resolve ev ctx text = ok (some m)

def HolderOK (t : term.Terms) (ev : env.Environment) (hs : nbe.Known) (vs) : Prop :=
  ∀ ctx, HeadsAt ev ctx hs → VerdictsOK t ev ctx vs
```

On a nonfailed input: `HolderOK inp.t inp.env s.verdict_known s.native` for every pooled store `s`; `HolderOK tb e₁ s.verdict_known s.native` for the store of every worker of the pending batch, at the dispatch terms `tb` and snapshot `e₁`; for the package store `HolderOK inp.t inp.env inp.checks.verdict_known inp.checks.native`, which the `for_context` of each package stage consumes under its recorded key; and for the base verdicts `HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2`, which an input of this alphabet meets with the empty map of `Input::new`. A failed input keeps dispatch-time verdicts through `FinishReady` for handles it may still join; its rollback empties the pool and the package store (`parse/transaction.rs:596-598`).

Preservation, use the constructors of `NativeMatch` at the states specified below. Builders extend the term and name cells. A successful `declare` adds rows and interns names, so safe rows and resolved heads persist; under `LIVE` the name map only grows. Dispatch moves a pooled store to a worker at cells and rows equal to the input's. In a worker, `for_context` retains the map when the stored `Known` equals the new context’s `Known`. This equality implies `HeadsAt` for that context. The contract’s (ii) covers each retry. When a job ends its terms have the fork’s cells (previous section). A joined store returns at the dispatch cells, which the input's terms extend, and at a snapshot every row of which the input still holds unchanged. An insertion under a context `ctx₀` whose `Known` equals the store’s key gives the holder property. For any `ctx` satisfying `HeadsAt`, `HeadsKept ev ctx₀ ev ctx` follows because `KnownResolutions` identifies the recorded options with the resolutions of `ctx₀`. Release keeps each store’s map and its `Known` key (`3cedaf4a3f`, `Store::release_values`). Rollback clears the stores. A failed call can forget current-owner verdicts while retaining the dispatch receipts in `FinishReady`.

For transport to a different environment, fix an arbitrary target context witnessing `HeadsAt`. Build a source non-live context with the recorded fourteen options in the corresponding positions of the 25-entry array and none elsewhere. The fourteen spelling positions in `synthetic::resolve` are independent of the source environment. The old holder property at this source context gives a receipt at the old cells. The target's `HeadsAt` supplies exactly the positive resolutions in `HeadsKept`; use it together with the actual name, term and level extensions and `RowsKept` in `NativeMatch.grow`. At each package stage `for_context` compares the store's key with the `Known` of the stage's captured context and clears the map on a difference, before the map is used; under an equal key the holder property gives the receipts at that context. The rollback branch drops both stores before names can be reused. `record_package_verdicts` runs before `reserve_names` and before any provisional row of the typed block is installed (`3ddc6d87ca`, `inductive.rs:571`). Its entry therefore has the preceding physical catalogue, and it is the only verification in a package: a receipt it adds reaches every later stage of the package by row and cell extension, the map restored after the auxiliary pass being the saved one. A quotient check holds no verdict. Modified provisional worlds used later by inductive checking require their own frames in milestone 2.

A pending batch also retains the pool entries that were *left* on the owner at dispatch, interpreted over its saved environment and fork cells. If a join fails, the cold replay obtains a store from the owner but checks against the saved batch environment (parse.rs:1847–1862). Induct through the join loop: an untouched pool entry has the saved receipt; an appended returned entry has its actual worker's receipt at the same dispatch base. Lifting that receipt to the recheck fork uses node and level extension, with fixed batch environment. A lost worker contributes no store. Partial-spawn cleanup uses the same join transport; with the spawn error selected it certifies no job. During a busy interval subsequent declarations can enlarge the owner's row map. They preserve the separate saved receipts by leaving the old stores untouched. A certificate in the enlarged owner environment alone would not justify checking against the older snapshot.

**Native milestone obligations.** The equal cells of statement (a) need that `Verifier::op` only appends above the checkpoint `verify` rewinds to (`native.rs:194-203`). That `NativeMatch` implies the native equations is `NativeAt`, by induction on `NativeMatch`: the reading of the safe rows passes backwards through `grow` and `shrink`, and at `run` engine soundness on the run's footprint gives the schema equations. This milestone uses both only through `NativeAt` and the cell frame of the previous section.

## Dependencies and composition

The theorem uses the actual checked image. The query-root guard before the retry loop, the engine’s schema-only string typing, the worker’s signature validation/rewind, the stateful Nat verifier, the B5 owner map and the checkpoint-after-flush seam must each occur in its transitive extraction. The concrete `mapErrDiag` link must prove both displayed equations in “Returned worker diagnostics”, including propagation of Aeneas failure/divergence. These are dependencies on definitions and theorems imported from the image. No additional universal host law for `map_err` or map cloning is needed. When the old native initializer is excluded, check the absence of that exact external site and its initializer from the image and the closure under audit. The §5 links for other live sites remain subject to their own checks.

**Worker and allocator inputs from milestone 4.** Use the [recorded host graph](host-interface.md#the-resource-log) at the actual run, wait and catch sites. A successful wait consumes the matching delivery. The usable callback evidence is its executed segment on the same log that witnesses reachability. With the typed record projections defined in the host interface, the two implications are

```lean
def ReturnedWorkersAt (b : BuildIdentity) : Prop :=
  (∀ log, ValidLog b log → ∀ run wait, MatchingSuccess log run wait →
    ∃ ticket reusable, Delivered log wait.handle ticket ∧
      CallOnceAt log ticket run.closure () (wait.value, reusable)) ∧
  (∀ log, ValidLog b log → ∀ ticket f s o r o', CaughtOK log ticket f s o r o' →
    CallOnceAt log ticket f (s,o) (r,o'))

def OwnersAt (st : HostState) : Prop :=
  ∀ iid tid inp cp, st.inputs iid = some inp → st.tokens tid = some cp →
    (OwnsActiveCheckpoint st iid tid ↔ inp.transaction = some cp.owner)

def ReturnedOwners (b : BuildIdentity) (A : Call → Prop) : Prop :=
  UsesTransactions A → ∀ p ev, Reachable b A (p ++ [ev]) → OwnersAt ev.pre
```

2026-12-05 — The host refinement uses `ReturnedWorkersAt b` and threads the runtime through `ExecTo.snoc` for worker, block and transaction calls. Both witnesses select ordinary returning executions of this graph.

Derive `ReturnedOwners` from the process-wide draw correspondence. Maintain an association from each successful checkpoint event’s ghost owner to the actual `u64` it drew, injective across inputs. Relate a live token to its creating event’s raw checkpoint, including parent, via the allocation update. Relate each input’s active ghost stack through the association to its raw transaction and saved parent chain. Initial stacks are empty. A successful draw followed by returned checkpoint extends one stack and relates the new token. An exhausted draw returns no token; a successful draw followed by a later refusal burns that value and leaves the ghost success counter in place. Dropping inputs or tokens restricts possession without permitting owner reuse. On a correct commit pop the stack and retain the borrowed token; on rollback pop only on success and consume the passed token on either verdict. An unrelated input keeps its stack even if its token was the one consumed. The allocator correspondence must cover every draw at this process, including successful draws never materialized as tokens. This proof never identifies the event number with a raw counter value. Apply the result after the host’s between-boundary drops. A prefix relation that models the atomic draw as a repeatable, stateless optional constant cannot supply this theorem; milestone 4 must link the actual seam to the stateful host graph.

**Verifier inputs.** The structural input is statement (a) of "Native verdict maps", `native_verify_frameP`, and the two provenance statements (b) and (c) follow from it and the decomposition of the generated runs. The proof of (a) uses `native_verify_indP` for the nested authorizations and `verifier_op_step_frameP` for the verifier's actual rewind to its entry checkpoint, also on a parser with a nonempty tail, and for a run that returns `false` at any of its exits. Equality of the cells is stronger than preserving the old occupied cells and is used by the next checker attempt. In the dependency loop carry the post from the entry to the current terms: the initial map's positive witnesses and those inserted by earlier iterations, at the current terms. Apply the induction hypothesis to the run of each dependency authorization; the equal cells of its post transport `EnvOK` and `DeclsClosed` to the next iteration, and each rooted path and key witness in the closure proof reads identical cells. All exits from `verify` retain the current map. The induction is over the generated group of `authorized`, `verify` and the dependency loop, and each dependency authorization is covered by its induction hypothesis for `authorized`, not by (b) as a finished theorem. `nativeAuthorized_callsP` splits a run of `authorized` with either answer (a hit, or a miss with its `verify` run and the insertion). `nativeVerify_dependencies_startP`, `nativeVerifyLoop_dependenciesP` (the dependency authorizations in order, each with the cursor the previous one left) and `nativeVerifyLoop_tailP` (the schema check after the loop) split a run of `verify` that returned `true` (`layered/Layered/Check/VerifierCalls.lean`). The induction for (a) also covers the early exits and the refused schema check on runs that return `false`.

For the other input, define `NativeAt h W hE a Wp` by quantifying over the parameters, nodup proof and flags of `Lc W hE h a ps hnd u p`, and copying only the type of the field `nativeSound` from Motives:913–926, with this `L` and `Wp`. Thus the equation is closed and required whenever the named definition is authorized, both coordinates resolve, and `NativeResult` returns the stated result. Define the concrete producer by the following telescope.

```lean
def NativeChecks : Prop :=
  ∀ (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) (kn : nbe.Known)
    (rows : U32 → Option env.Decl) (h : Cut U32) (W : TWorld) (hE : EnvWF W.E)
    (g : GenContextC) (K : U32 → Prop),
    StoreOK t.u.levels t.scope → LevelArenaWF t.u.levels → InstOK t →
    EnvOK t ev ctx rows → KnownResolutions ev ctx kn → FlushNameTablesOK ev →
    CutWF index h → RowsClosed index h → CatOK index h W → CutSem index h W →
    Ready h (captureCheck t ev) (staticWorld t ev ctx kn) g K →
    NativeAt h W hE (captureCheck t ev) (staticWorld t ev ctx kn)
```

Unfold authorization in this concrete static world to recover `NativeMatch t ev ctx n`. The native theorem must relate that receipt’s operation, its schema reads and the five result heads to this world and the resolved row of this cut. Its proof uses the native-free verifier’s typed comparisons. A cache entry by itself carries no such equation. For a joined certificate rewrite by `JoinedOK.world` and `captured`, then use its `wf`, `env`, `known`, `display` and `ready` at the strict predecessor. At a returned query use the equality of the actual checker world with its static components, proved at creation and preserved by its term-write frames and overlays. Do this at the last attempt’s cells. The local theorem for a package must provide its own agreement at provisional rows; only its entry has the predecessor’s physical catalogue.

For the native milestone’s use of this interface, reason from the recorded verification. The physical premises at that origin must include presence of the dependencies of its row trees and block metadata, and of the structural-name slots used by literal reading. At transport, rows originally present must remain present with the same safety class, safe rows must keep their content, and dependencies through a flagged row must stay within the consumer cut. These requirements matter even where the consuming job has the full fourteen-slot cache key. The verifier may have checked synthetic terms above a checkpoint that was subsequently rewound.

Use induction on a receipt, following a successful run back through all its transports. For safe rows that survive, record the equal physical declarations and the equality of the occupied cells under each type, body and rule right-hand side. On growth use cell extension. In the contraction case find the complete row trees in the smaller store by `EnvOK.tyClosed/valueClosed/rhsClosed`; determinism of the rooted node traversal into the larger store gives equality of the two trees at corresponding slots. Recurse on their referenced universe cells using `StoreOK` and `LevelArenaWF`; use `EnvOK.resLevel` for the stored inductive result level. For flagged rows carry the original type, and for a nonplain flagged origin row also its original kind and false partial bit, through all transports. Keep the original verifier derivations in the node and level arenas in which they were produced. The final semantic comparison involves the closed Metalean terms denoted by the schema, so it requires no allocation of those temporary handles in a consumer.

Let `B` be the consumer’s checker table. In the world of the verifier’s schema derivation keep the consumer environment, coordinates and decorations. Give it the verifier’s actual temporary node and level cells. Retain `B.resolve n` exactly when the origin contains a safe physical declaration at `n`. For the fourteen known texts take the consumer observer's resolutions. Define support there as `B.support sp` when the selected slot has a safe origin row, and as absent otherwise. Set the observer and support to absent on the remaining signed spellings. The resulting observer inherits injectivity. `denoteCoord` uses only the environment and decorations (E/Syntax:487–516). Thus it is identical in these two tables. In particular a helper found under a private name retains its denotation.

The origin and consumer descriptors may be connected by abstract positive `HeadsKept` steps. To use the consumer’s known record in the verifier’s native-free derivations prove the following restricted version of `Derives.mono_world` (WorldMono:19–30,316–547). Keep nodes, levels, declarations, operation names and the constantly false authorization fixed. Replace equality of `known` by preservation of each successful slot and equality of `nat_succ`. In the constructor induction, `World.Known`, `ReservedSafe`, `StringTypeSchema`, `StringWrapper`, `NatZeroV`, `NatPredV` and the Boolean branches of `NativeResult` transport their positive slot equations. For the negative `SuccLit` test of `NeutralApplication` use the equality of `nat_succ` in both directions (WorldMono:252–259). The IO and full schema rules transport their ten positive resolutions. Other constructors use the same subproofs or unchanged fields. A successful `verify` must enter the branch where `known.nat_succ = some succ` (native.rs:190–196), so positive preservation along the receipt gives this equality. Physical equality of keys at the Rust cache sites is sufficient to construct the transports; the abstract receipt theorem needs only their stated implications.

For `declSound`, take a retained safe row. Its target reading through `B` exists by `CutSem.rows` and `Ready.rowAt`. In its type, body and rule readings, each successful constant or projection-owner lookup names a safe target row. Its existence at the origin follows from the origin row’s dependency presence. If originally flagged it would still be flagged, contradicting the target lookup at that slot. It therefore resolves in the restricted table. Repeat for the explicit constructor, owner and rule constructor lookups in `RowReadsAsC`. In the literal constructors unfold `litN`, `litL` and `litS` at E/Syntax:524–553. For each successful component support, `Spelled` at the origin supplies a declared slot and its finite structural key derivation. Transport the decoding derivation along key cell extension (`index_cell_iff`, NativeFrame:49). The consumer’s spelling and canonical-slot properties identify it with the support’s slot, and preservation of flag class gives origin safety. Those supports all belong to the fourteen. Transfer the node and level premises through rooted tree equality, including the constructor’s written Π prefix, terminal reading and `RawUses` equivalence by transporting both `PiBodyAt` and `NodesAvoids` in both directions on the same rooted cells. The typing, conversion, projection witnesses and decoration tests refer to the unchanged Metalean environment. This gives the entire origin row reading with the restricted resolve and support. `resolveSafe` is immediate from the filter.

For `resolvesSafeFoot`, induct on the origin footprint of the schema’s physical inputs, proving membership of each present row in the consumer cut, including flagged rows. A root operation being interpreted already has a resolved consumer coordinate. A helper selected from `Closure::of` has a discovery path from that root through definition bodies and their constant and projection slots. Starting with the safe interpreted operation, invert its consumer body reading at each such slot to get another safely resolved row. Origin dependency presence and preservation of flags give the same safe row at the origin. A duplicate normalized spelling produces no helper, and no assertion about replaying the closure search in later terms is required. The Boolean former used by the verifier is obtained from its two constructors’ parent fields. All other schema-generated key names come from these sources or from a known spelling. At `ofSpelling` use `Ready.spellIn`. At an edge transfer the origin edge to the corresponding consumer row, using exact content and rooted tree equality for a safe row and the footprint transport for a flagged row. `RowsClosed` supplies the child and `Ready.rowAt` identifies it physically. A safe terminal row thus has its consumer coordinate and passes the origin filter. For `spellingsAgree` use this result, `Ready.spellName`, and the definition of the filtered support. For the three Nat clauses prove the physical corollary of a positive receipt: for each of the three Nat names its context resolves a slot with an occupied safe row. In a base run for add, sub, beq or ble, the successful `holds` calls check the explicit Nat domain, zero constant and successor application in full mode (`native.rs:509–528,578–618,670–714`). Invert the constant typing steps for existence, then apply `EnvOK.reservedResolved` for safety. Every other operation requires a successful dependency authorization. Use its positive entry or the result for the nested verification in the returned-call induction, with the input map's positive receipts as induction hypotheses. Through `grow` use the three positive resolutions and preservation of safe rows. Through `shrink` the environment and context are the same. This gives all three retained supports at each origin even when a particular schema uses only one of them. Specialize the consumer’s reserved Nat typing fact to those identical supports. The `Bool` antecedent is false in this origin observer since `Bool` is outside the fourteen. `propProjMotiveOK` comes from `CutSem`, and `nativeSound` in the verifier world follows by eliminating its false authorization. For induction over recursively verified dependencies prove the semantic equations for the normalized operation on the actual resolved slot, including private operations without a recognized display name. For the engine-facing implication, invert the consumer’s `FlushNameTablesOK` rendering at the recognized display `Nat.<op>`. Its two unquoted nonnumeric components force the public structural key. At the origin, the successful normalization traverses occupied key cells. Their forward persistence and deterministic traversal identify that normalized operation with the consumer’s public one. This public-display argument applies only at the engine-facing root; a private dependency uses its own normalization proof. Milestone 4 supplies the per-operation derivations and the arithmetic proof relating those schemas to `NativeResult`.

**Block input from milestone 2.** Restrict the input to an actual fresh call to `add_typed` (the `.Inductive block` branch after the identical test in declaration.rs). It is convenient to put the physical conclusion at the surrounding `declare` event so the observed delta and record’s event index are fixed. Use the following proposition `BlockCalls fullInd b A`, quantified over the last event and pre-state. Here `sub`, `delta`, `q` are exactly the structures constructed at Journal:274–294, and `h := v (ij.H.appendSubmitted ij.Q)`. Take `Reachable b A (p ++ [ev])`, `ev.call = .declare iid (.Inductive blk)` (by dependent case split), the two input lookups, `(journal p).inputs iid = some ij`, its physical `InputCoupled`, the predecessor’s `InputReach fullInd p ij inp d`, and the actual extracted call equation for this branch. Quantify over all of these witnesses. On either Rust verdict supply the following local package frames; they are separate from the semantics of settling a block.

- There exists `rows'` with `InputCore inp' rows' d.frames.length`, `TermsPrefix inp.t inp'.t`, `NamesPrefix inp.env inp'.env`, and `MapKeeps inp inp'`. For live frames return `EnvJournaled inp'.env (d.frames.reverse.map (·.e0))` and `∀ s ∈ d.frames, DepUndoOK inp' s`. Preserve the input’s transaction, the pending batch and pending handles, waiting jobs, stores in the owner pool and the base verdicts. Transfer the owner-pool receipts and the histories of older jobs using its actual row and term extensions. Keep the saved snapshot for busy inputs. The checker used by the package is reset in the returned `finish_package`. Its verdicts have the live owner’s provenance from `record` before reservation and from the engine’s read-only use thereafter. On refusal `transaction_result` poisons the input. Earlier rows persist even if new provisional rows remain.
- On a fresh success return `ExactFreshRows (captureArenas inp) (preInputFingerprint inp) (.Inductive blk) delta`, absence of every installed key in the entry map, and `CutWF index (h.snoc (qv q)) ∧ RowsClosed index (h.snoc (qv q))` under the predecessor’s corresponding cut facts. The fresh layout includes generated recursors and nested auxiliaries as in Realizes:299ff. Closure for types and rule right-hand sides includes constant and projection dependencies and the Nat and string support names of every literal below them. Use their actual final validation and the reached parser flag or memo receipt. Closure for metadata establishes each parent, constructor, former and rule-owner name’s membership in the final layout or the predecessor. Supply `EnvOK inp'.t inp'.env synthetic.Context.LIVE rows'`, `EntryPhys inp'`, `CachedContextOK inp'`, and the post-call package-store fields of `InputReady`. Transport old contexts’ `EnvOK` by the unchanged dead resolutions and names, the safe validated reserved rows, and closure of the final row trees. No intermediate checker is given reserved safety of unvalidated formers. A successful flagged block returns the same physical conclusions.
- On a fresh success with `(qv q).submittedSafe = true`, also return `BlockArm index fullInd h (qv q)`. The checker inside this call produced that arm. Its result quantifies over each eligible predecessor diagram. The common adapter retains it on the queue until settlement. The flagged arm instead uses `CutWF`. The outer successful duplicate branch is already covered by the structural comparator and records no block arm.

Here are the dependent arguments and conclusions of the block input. `NamesPrefix`, `TermsPrefix`, `InputCore`, `EntryPhys` and the queue predicates above are interpreted on this specific input. The older cohort in `BatchReach` comes from the actual earlier dispatch. `inductive.add_typed` below denotes the generated path for Rust’s `inductive::add_typed`; the Lean keyword namespace is escaped. Fresh success of this branch is distinguished from a successful identical submission by the inner run and the outer identical test.

```lean
def blockRecord (i idx : Nat) (blk : declaration.InductiveBlock) (before after : parse.Input)
    (delta : RowDelta) : SubmittedRecord :=
  let decl := declaration.Declaration.Inductive blk
  ⟨i, ⟨idx, decl, captureArenas before, submittedPrimaryNames decl, declSubmittedSafe decl⟩,
    { delta with postArenas := captureArenas after }⟩

def BlockCalls (fullInd : Bool) (b : BuildIdentity) (A : Call → Prop) : Prop :=
  ∀ p iid blk pre post obs res inp inp' ij d,
    let decl := declaration.Declaration.Inductive blk
    let event : CallEvent := ⟨.declare iid decl, pre, res, post, obs⟩
    let delta : RowDelta := ⟨obs.installedDelta, obs.removedKeys, captureArenas inp'⟩
    let q := blockRecord iid p.length blk inp inp' delta
    let old := v (ij.H.appendSubmitted ij.Q)
    Reachable b A (p ++ [event]) → pre.inputs iid = some inp → post.inputs iid = some inp' →
    (journal p).inputs iid = some ij → InputCoupled p (pre.activeOwnerIds iid) ij inp →
    InputReach fullInd p ij inp d → inp.transaction_failed = false →
    declaration.Input.declare inp decl = ok (res, inp') →
    declaration.identical.Input.identical_redeclaration inp decl = ok (.Ok false) →
    (∃ temp, Kernel.«inductive».add_typed inp blk = ok (res, temp)) →
    ∃ rows', InputCore inp' rows' d.frames.length ∧ TermsPrefix inp.t inp'.t ∧
      NamesPrefix inp.env inp'.env ∧ MapKeeps inp inp' ∧
      EnvJournaled inp'.env (d.frames.reverse.map (·.e0)) ∧
      (∀ s ∈ d.frames, DepUndoOK inp' s) ∧ inp'.transaction = inp.transaction ∧
      inp'.jobs = inp.jobs ∧ inp'.pending = inp.pending ∧ inp'.pending_batch = inp.pending_batch ∧
      inp'.stores = inp.stores ∧ inp'.base_verdicts = inp.base_verdicts ∧
      inp.generations.val ≤ inp'.generations.val ∧ CachedContextOK inp' ∧
      (inp'.context = inp.context ∨ inp.generations.val < inp'.context.generation.val) ∧
      inp'.defer_submit = inp.defer_submit ∧
      match res with
      | .Err _ => inp'.transaction_failed = true
      | .Ok () => inp'.transaction_failed = false ∧
          (∀ x ∈ delta.rows, lookupDeclInMap inp.env.decls x.1 = ok none) ∧
          ExactFreshRows (captureArenas inp) (preInputFingerprint inp) decl delta ∧
          CutWF index (old.snoc (qv q)) ∧ RowsClosed index (old.snoc (qv q)) ∧
          EnvOK inp'.t inp'.env synthetic.Context.LIVE rows' ∧ EntryPhys inp' ∧ LiteralAdmission inp' ∧
          (∀ W' ev', NativeOK W' ⟨inp'.checks, ev'⟩ → StoreInv W' Ghost.init inp'.checks ev') ∧
          HolderOK inp'.t inp'.env inp'.checks.verdict_known inp'.checks.native ∧
          ((qv q).submittedSafe = true → BlockArm index fullInd old (qv q))
```

Each stage of an inductive package takes `Input::context()` (`parse/views.rs:802-818` at `3ddc6d87ca`), which either keeps the cached context, also when it only refreshes the cache source, or increments `generations` and allocates a context at the new count. Composed over the stages: across the call `generations` can only grow, the cached context satisfies `CachedContextOK` on either verdict, and the cached context is the entry one or has a generation above the entry count. Every newly allocated context therefore has a generation that no context captured by an earlier job has (`JobOf.dead` bounds those by the entry count), and with an unchanged cached context the entry `gensCached` applies as it stands. Derive the inner-run hypothesis by inverting the `declare` bind only after the actual identical test returned false. At that site all earlier checks on the caller input were reads. `finish_package` preserves the Rust verdict of `add_typed`, resets the package checker and increments count only on success. A refusal before this inner call uses the common declaration guard/comparator proofs. To use `InputCoupled` at `pre` transport along the host-drop step for this surviving input, keeping its owner stack. The graph’s `MapDeltaMatches` and empty removed list from `ExactFreshRows` show that the incoming rows and precisely these new rows form the returned catalogue. The old queue indices and the pending-batch witness transport by list-prefix equality and the store/row/arena frames. In the successful case all old row cells extend to `q.before`, and `q.after` is the current capture. In the error case transport only the physical batch witness.

This interface uses a local block frame and a single semantic arm. It supplies neither the induction hypothesis for an entire session nor the other four settlement arms. In particular, closure of earlier block rows is available at later constant checks through the stored strict-prefix proofs.

**Assembly.** Use the thirteen calls in tiers one through three and the four local call families from tier four.

```lean
def SessionCall (c : Call) : Prop :=
  tier c ≤ 3 ∨ match c with
    | .inspect _ _ | .viewOp _ _ | .releaseMem _ | .takeRelease _ => True
    | _ => False

theorem session_returns {b : BuildIdentity} {A : Call → Prop} (fullInd : Bool)
    (calls : ∀ c, A c → SessionCall c) (host : ExtractionAndHostPremises b)
    (workers : ReturnedWorkersAt b) (owners : ReturnedOwners b A)
    (native : NativeChecks) (blocks : BlockCalls fullInd b A) :
    SessionReturns fullInd b A
```

First invert each snoc of a reachable prefix using the physical induction. Factor the skeleton’s one-call proof through the last call’s returned physical conclusions so that the predecessor’s `SessionInv` and these conclusions construct the next `SessionInv` in the same induction. The six local M4 conclusions use the physical inspection, naming and memory arguments; use the two named worker laws to derive the dispatch and join frames as above. The transaction proof uses `owners` only in its token cases. Once the induction is available, project the one-call conclusions with their original binder order to build `pobl : PhysicalObligations b A`. Use that same induction’s constant certificates, inline receipts and query returns in the signed diagram adapter to build `sobl : SemanticObligations fullInd b A C M` for the displayed coupling. Neither structure is a caller premise. Conclude with the following term at the final existential.

```lean
  intro p hA he hl
  obtain ⟨D, hD⟩ := session_semantic pobl sobl p ⟨hA, he, hl⟩
  exact ⟨kernel_physical pobl p hA he hl, fun J => ⟨hD.family J, hD.familyOK J⟩⟩
```

For the full signed alphabet of this milestone instantiate `fullInd := true`; `false` gives the positional variant. At milestone 4 instantiate the returned-worker, allocator and native lemmas at the linked build and apply the checked host-to-graph theorem. Supply both returning transcripts of `M1Witnesses b` separately. The signed conjunction is then `⟨witnesses, returns⟩` at this alphabet. Coverage of the complete consumer inventory, including calls beyond this alphabet, belongs to its own milestone.

## Host execution at a deployed build

The execution of a deployed build is layer (B) of [stateful-layer-end.md](stateful-layer-end.md) §1.3: a run of the fine host of [host-interface.md](host-interface.md) is refined to a run of the simple host, call by call in return order. The stateful layer uses the per-call lemmas of this document as leaves of its simulation theorems ([stateful-layer-plan.md](stateful-layer-plan.md) §3.1).
