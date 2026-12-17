# Discharge table of the session theorem's open fields

Fields of `OpenObligations` (`Obligations.lean`, `SemanticObligations.lean`, `Semantic.lean`). Lemma references are to `layered/Layered/Check/` unless a path is given; EPS is `EntryPointsSoundness.lean`. "PhysInv" is the reachable physical invariant of `ideas/kernel-soundness/session-coupling.md` (draft on `session-theorem-wip`); "C" and "M" are the concrete coupling and cursor of that page. Owners: W4 session, W1 inductive, W2 M4, W3 extraction. Order is the column `#`; equal numbers can run in parallel.

## Owed immediate proofs (not open fields in the agreed list)

| Field in the tree | Producing proof | Missing | Owner | # |
| --- | --- | --- | --- | --- |
| `declarationName` | outside a view `view_declaration_name` returns `(n, self)` (`generated/Kernel/Funs.lean`, `parse.views.Input.view_declaration_name`); proved as `declaration_name_no_view` on `session-theorem-wip` | that no reachable input has an active view, from PhysInv | W4 | 1 |
| `releaseMemErr` | both refusals return the input unchanged; proved as `release_checking_memory_err` on `session-theorem-wip` | — | W4 | 0 |
| `takeRelease` | `take_large_checking_release` is a one-field update; proved as `take_large_checking_release_eq` on `session-theorem-wip` | — | W4 | 0 |
| `inspect` | `get_decl_spec`, `name_key_spec`, `name_text_spec`, `name_count_spec`, `get_level_spec`, `get_node_spec`, `term_counts_spec`, `visible_constant_spec`, `declared_spec`, `view_generation_spec` (`M4Framing.lean`, deleted; last at a0442e9e2c) | PhysInv clauses: `EnvRows` with dense-cache agreement (`env.rs:628-638`), `InMemoryArenaWF`, arena bounds below `2^64` for the exact counts; a `repeated` lemma | W4 | 1 |
| `displayName` | `display_name_coupled` (`M4Framing.lean`, deleted; last at a0442e9e2c) | PhysInv: no installed or minted copies on a view-free input; induction on the valid name-key prefix to `DisplayOf n n` | W4 | 1 |
| `releaseMemOk` | `release_checking_memory_coupled` (`M4Framing.lean`, deleted; last at a0442e9e2c) with `arcGetMutLaw` (`Layered/Check/ArcLaw.lean`) for `ArcGetMutLaw` | PhysInv: `InputUnpacked`; handle and row preservation read off that lemma | W4 | 1 |
| image `decode` on a written stream | `fresh_writer` (`Image/FreshProof.lean`, `FreshWriter`): the stream's directory loads and its catalogue is the input's | that `Image.decode` (`Image/Decode.lean`) returns the input's rows on the stream: every record decodes and `DerivedAgree` holds (the three hash tables resolve every key as the records do, `DECL_INDEX` is the index of the declaration records, every hinted node has a bucket key, `FREE_NAMES` is the free-variable nodes with one per variable, `MetadataAgrees`, distinct name keys, strictly increasing declaration keys; for a bootstrap image written with a registry, the registry's level entries with byte `0` are closed levels and its owner table is two-sided, `RegistryLevelsClosed` and `RegistryOwnership`). Until this is proved, the flat external-bytes premise is known to be satisfiable only through this lemma | W5 | 1 |
| image `decode` on a written stream: statement | `FreshWriterDecodes` (`Layered/Check/WriterDecodes.lean`), rows in `Image/WriterRows.lean` | the fresh branch with an empty registry over an in-memory input with the checker's invariants (`WriterTablesOK`); the shared-base branch and the bootstrap registry of `write_bootstrap` are separate obligations, as is `WriterTablesOK` at the input `create` writes, `NamesUTF8` from every name entering as a Rust `str`; the consumer statement `encRows (formatOf source fp) S = r` is owed before `WriterRows` is checked against the external-bytes premise; `declK_injective` (`Image/WriterRows.lean`) makes `WriterRows.decls` determine the declaration rows | W5 | 1 |
| trusted reader has no module view | `snapshot::create` calls `read_trusted` on `Input::new` (`snapshot.rs:84`, kernel pin `f7b82d7bdb`); `input_new_no_view` (`WriterDecodes.lean`) gives `views.current = none` there | that the in-module branches of the trusted reader are therefore not reached (`Export/Format.lean`, the trusted export premise) | W5 | 1 |
| module journal marks | `ModuleJournal` (`EndStatement/ModuleJournal.lean`) | that every frame on a reachable input's stack has a recorded `SavedMark` (so `lift` and `survivors` never take their discrepancy branch), and that a restoration across an import leaves a registry that no longer lists the dropped segments' modules | W5 | 2 |
| restored view data | `views.rollback` in `Input::rollback` (`parse/transaction.rs:590`, kernel pin `f7b82d7bdb`) | that the view data the module journal restores from a rolled-back mark equals the post-state's registry, owners and view (amendment A5) | W5 | 2 |
| no mask on a session-only run | `SessionMasksEmpty` (`EndStatement/ModuleStatement.lean`) | from `ViewsIdle.partialDefs` of `InputCore` (`layered/Layered/Session/Core.lean`) at every live input of `SessionReach` of the session projection, and from the run correspondence of a session-only `ModuleExec` with `ExecPinned` | W5 | 2 |
| module boundary and product clauses | `ModuleBoundaryEffects`, `ModulePhysicalAt` (`EndStatement/ModuleStatement.lean`) | each clause at every returned module call; an import's decoded section (`decodeSection`) from the replay that accepted its bytes; the statement of the remaining `PhysicalAcquisitionAt` clauses at a successful import (`module-interface.md`: `registryProjection`, `installedMembers`, `framesMatch`); at a successful import, that the delta is a rearrangement of the rows in directory order (`orderedRows`), since the opening flush installs no rows (`declare` installs eagerly) and the replay installs each directory member at a fresh key (`artifact/decls.rs:350,736-741`) | W5 | 2 |
| overlapping public spans on distinct receivers | signed amendment in `lab/ideas/kernel-soundness/host-interface.md` (`DisjointLivePublic`, `ExecToConcurrent`, `ExecTo.toConcurrent`, `ExecToConcurrent.leave_at_endState`, `returned_concurrent_adequate`, `linked_concurrent_lifts`, four-field `OpeningArc` exclusivity) and `image-interface.md` (rename-keyed writer selection `t_ren(w) < t_acq(r)`) | Lean proofs over `Leap.Host.Occurrence` / `Leap.Host.Generated` (lifting seriality in `PublicOps` / `ExecTo` to `ExecToConcurrent`, proving `ExecTo.toConcurrent`, `ExecToConcurrent.leave_at_endState`, `HostRepConcurrent` adequacy, rename-keyed file product selection, and four-field outer-`Arc` exclusivity across concurrent `thaw`/drops) | W3, W2 | 3 |
| `ExportIndAdmit`, `WrittenCtorTele` (`Check/InductiveObligations.lean`) | built at the introduction of a level-zero, index-free, single-constructor member from its stored constructor type (`theory/SessionTheory/Rows.lean:234`, `session-interface.md:396–400`) | the producer | W4 | 3 |
| `ExportIndAdmit`, `PropProjMotiveOKForDecor` per decoration | the admission's prop-projection check (`theory/SessionTheory/Rows.lean:398`) | the producer | W4 | 3 |
| `ExportIndAdmit`, `TypedFieldExchange` per constructor | the admission's `fieldExchanges` (`theory/SessionTheory/Block.lean:207`) through `rowFieldExchange_of_typed` (`Nbe/FieldExchange.lean`) | the application at the admission | W1 | 3 |
| trusted-reader agreement (§A4): on every file the export grammar accepts (`Export/Format.lean` `decode`) and `read_trusted` returns on, the installed rows are the grammar's `ExportDecl`s | `ingest::lines`, the NDJSON term records; `fast_line` and `fast_declaration` against the general reader; the trusted installs (`trusted_entry`, `trusted_unsafe_inductive`, `inductive::add`) | the lemma, after its plan section is signed | W4 | 9 |
| `GenerateNestedOK` (`BlockDecls.lean`) | at `check_block`'s call, from the block front facts: the rows `generate_nested` adds (`block_tail_declsClosed`'s new-row clause) and, at its output, what `generate_inner_ok` gives without nesting; `hNested` in `add_typed_phys_ok` is the same obligation seen at `add_typed`'s output and becomes a theorem from it and the tail when the nested route is composed | the walk of `generate_nested`'s nested arm (`inductive.rs:3069-3119`): `generate_auxiliary` under `with_saved_decls`, then `declare_inductives` through `install_rules`; on `nnested = 0` it is `generate_inner_ok` | W1 | 1 |

## Physical fields (20)

| Field | Producing proof | Missing | Owner | # |
| --- | --- | --- | --- | --- |
| `newInput` | `input_new_coupled_init` (EPS:11735) | drained and empty-map facts stated off its coupling | W4 | 1 |
| `strName`, `numName` | `str_name`/`num_name` builder arms of `M1EntryStep` (EPS:9347), `InternName.lean` | the stored-cell equation and `MapSame` under PhysInv | W4 | 1 |
| `level`, `node` | builder arms of `M1EntryStep`, `worldAgreesC_of_builder_step` (EPS:1002) | the stored-cell equation under PhysInv | W4 | 1 |
| `declareOk`, inductive | none | a producing proof; `inductive_add_typed_runP` and `declare_inductive_armP` (`Stateful/InductiveRunP.lean`, open) state the arm over `Rep` on the generated run and are not connected to `PhysicalObligations.declareOk` (the §3.2 role layout of `ExactFreshRows`: formers, constructors, primary and auxiliary recursors from the installed rows) | W1 | 3 |
| `declareOk`, mutual and flagged | none | a producing proof; `declare_mutual_armP` proves the arm over `Rep` and is not connected to `PhysicalObligations.declareOk` (its observed fresh rows, removed keys and duplicate cases) | W4 | 2 |
| `declareErr` | `transaction_result` sets the poison | row-keeping on every partial-install `Err` path (constants, quotient, mutual; inductive with W1) | W4, W1 | 2 |
| `flushOk` | none | a producing proof; MapErrOkLaw | W4, W3 | 2 |
| `flushErr` | `transaction_result` | row-keeping of `check_queued_with_order` and `settle_batch` on error | W4 | 2 |
| `checkpointOk` | `Transaction.lean` checkpoint lemmas, `flush_idle` (`Transaction.lean:382`) | non-idle opening flush | W4 | 2 |
| `checkpointErr` | as above | the refusals after a successful flush (identity exhaustion, `begin_transaction`) | W4 | 2 |
| `commitOk`, `commitErrOwned` | `Transaction.lean` commit lemmas, `nested_transaction_trace` (`Transaction.lean:1142`) | the owned refusal is the flush's | W4 | 2 |
| `rollbackOk` | `input_rollback_world` (`Transaction.lean:989`) | the busy case (`finish` before rewinding); PhysInv's per-frame snapshot agreement (`EnvJournaled`) with the checkpoint event | W4 | 2 |
| `whnfOk`, `inferOk`, `defEqOk` | `query_simP` (`Stateful/FlushP.lean`): `QueryPost.growth` and `QueryPost.answer` (`FlushFrame`, `k.FlushOK`, `FlushInput out k.flushed g`), through `QueryLoopPost.toFlushFrame` | the bridge from the source calls `whnf_under`, `infer_under` and `is_def_eq_under` to these physical fields, giving `SettledPost ∧ ArenasKeep` (`Obligations.lean`) including `.Ok false` for `defEqOk` | W4 | 2 |
| `whnfErr`, `inferErr`, `defEqErr` | the queries' opening flush | the split into drained-after-flush and poisoned | W4 | 2 |

## Semantic fields (23)

| Field | Producing proof | Missing | Owner | # |
| --- | --- | --- | --- | --- |
| `init` | — | the definition of C | W4 | 4 |
| `newInput` | `input_new_coupled_init` (EPS:11735), `cutOK_fresh` (`Fresh.lean`) | C | W4 | 5 |
| `builder` | builder arms of `M1EntryStep`, `worldAgreesC_of_builder_step` | C; `hAuthEq`/`hStoreAuth` derived from PhysInv (`nativeAuthorizedFrame`, `NativeAuthorization.lean:44`) | W4 | 5 |
| `declareOkFresh` | `coupled_install_safe`, `coupled_install_unsafe` (`NdjsonCouple.lean`) | C's queued certificate (blueprint open question 1); the `RowPremises` (`hResolvesFoot`, `hSpellings`, `hKnown`, `hReservedStep`) derived, not supplied; `hNatStep` | W4, native-Nat worker for `hNatStep` | 6 |
| `declareOkDuplicate` | identical arm of `M1EntryStep` | C | W4 | 5 |
| `declareErr`, `flushErr`, `refusalPoisoned` | — | C on a poisoned input (settled cut and frames only) with PhysInv tolerating debris rows | W4 | 5 |
| `refusalUnchanged` | input unchanged by the graph | C stable under the prefix advancing | W4 | 5 |
| `rollbackOk` | `input_rollback_world` | C's saved targets | W4 | 6 |
| `inspection`, `viewNaming`, `memory` | `display_name_coupled` (6346), `declaration_name_coupled` (6852), `take_large_checking_release_coupled` (3423), `release_checking_memory_coupled` (4237) in `M4Framing.lean` (deleted; last at a0442e9e2c) | C | W4 | 5 |
| `openSettle`, `closeSettle` | `FlushBatchAdmit.run` (EPS:9129), `flush_batch_stepF` (EPS:10825) | M; the automatic-submit batch's certificates | W4 | 7 |
| `settleConstant` | `FlushBatchAdmit` axiom/definition/opaque/theorem arms (EPS:8770) | the axiom arm without `hAxOK`, the reserved axioms (`propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`) included, for which the discharge uses the Rust check of the canonical shape (`builtins::validate`, `reserved_shape`); the bridge from a target to a diagram world (`CatalogueEq`, `AxiomLedger`); `hNatStep` | W4 | 7 |
| `settleQuotient` | `declareQuotType` arm of `M1EntryStep`, `quotient_package_entry_sound` | `hPropProj`/`hHeadTy`/`hCkBridge` derived; the bridge | W4 | 8 |
| `settleFlagged` | `coupled_install_unsafe`; flagged arm of `StepDeclCore` | the bridge (zero logical entries) | W4 | 7 |
| `settleInductive` | `InductiveEndToEnd.lean`, `RecursorIH.lean`, `CheckBlock.lean` | the recursor bridge for `ctors ≠ []`; restriction (B); literal-Π families | W1 | 9 |
| `settleNestedInductive` | `NestedPrefix.lean`, `GenerateNested.lean`, `NestedRestore.lean` | the nested frames (`NestedPrefixFrameAt`, `RestoredFrame`) | W1 | 10 |
| `queryWhnf`, `queryInfer`, `queryDefEq` | `query_answer_soundP` (`Stateful/QueryLoopP.lean`), which concludes `Model.Answers`, with the `queryPeel*` lemmas (`Stateful/Query.lean`) | the bridge at C's target | W4 | 8 |

## Closed transcripts

| Field | Producing proof | Missing | Owner | # |
| --- | --- | --- | --- | --- |
| `M1Witnesses b` | Open. | both transcripts through the real builders, comparator, validator and settlement on the build-indexed graph. Construction needs the successful exclusive borrow of the fresh universe interner’s allocation at its actual `Arc::get_mut` call, with the writeback installed in that allocation, and the actual vector capacity reads on each nonempty-tail `Base.append` during the first checkpoint; allocation identity is implemented on the borrowing side only (`Arc::get_mut` / `OpeningArc`), not yet on the allocating side (`alloc.sync.Arc.new` is not yet an instruction site, and the closed first-open replay waits on it) | W3 | 11 |
