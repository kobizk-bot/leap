# NDJSON Entry Soundness (M5)

`Input::read` checks a `lean4export` NDJSON stream into an input. The [stateful call alphabet](kernel-soundness/stateful-layer-plan.md) excludes this reader. The M5 proof goal is to extend the typed entry trace with successful reads and derive a declaration stream that accounts for each safe installed row in order. Line references to the extraction use `generated/Kernel/Funs.lean` with Rust at `9f5a5d8b4d`. The rewind argument below uses the node-only rewind in `parse.rs`.

## The entry

`read` refuses on a failed transaction, runs `read_inner` and passes its result to `transaction_result`, which sets `transaction_failed` on an error. `read_inner` reserves capacity, sets `defer_submit` and `recording_deps` (`parse.rs:526-527`), runs `ingest::lines` over the stream with a closure whose state is `(lines, Input, Document)` (`Types.lean:3552`), rejects an empty stream (`"missing metadata"`), releases the ingest scratch tables, and flushes. The closure (`parse.rs:528-548`, `Funs.lean:104058`) handles line `n` of the stream:

1. For `n > 1`, `fast_line` (`parse.rs:649-744`, `Funs.lean:102779`) commits an application, binder, constant or name line of the common layouts directly: index-map lookups and `Terms::import_compound` (`term.rs:197-207`) or `import_node` (`term.rs:187-193`). A name line may set `views.read_copy_component`.
2. Otherwise, for `n > 1` and no mutual block in progress, `fast_declaration` (`parse.rs:1562-1614`) reads a theorem or safe definition of the common layout, and the closure calls `declaration` (`parse.rs:1179-1181`) on it, without a checkpoint.
3. Otherwise `general_line` (`parse.rs:606-619`) decodes the line. Line 1 goes to `metadata` (`parse.rs:148-168`), which only validates. Every other line goes to `commit` (`parse.rs:620-624`): `transaction_ready`, `commit_inner`, `transaction_result`. `commit_inner` (`parse.rs:625-632`) commits name, universe and expression records through `commit_term` (`name_record`, `level_record`, `expr_record`, `parse.rs:928-1018`), and for any other record takes a checkpoint, runs `record` (`parse.rs:1021-1053`) and rewinds.

`record` checks that the value is a one-key object and that no mutual block is interrupted, then dispatches:

- `inductive` to `inductive::add` (`inductive.rs:474-482`) and `finish_package`;
- `quot` to `quotient::add` (`quotient.rs:9-15`) and `finish_package`;
- `axiom`, `def`, `opaque`, `thm` to `constant` (`parse.rs:1065-1131`). It builds the declaration with `base_decl` (`parse.rs:464-484`) and installs it with `declaration`. An unsafe or partial definition with a multi-member `all` list, or any definition while a block is open, goes to `clique_member`, which declares the block with `mutual_definition_block` (`declaration.rs:296`) when its last member arrives. A block still open at the end of the stream is rejected.

With `defer_submit`, `install` queues ordinary declarations as jobs and checks them only at the final `flush`. Inductive and quotient records are admitted during the stream, against declarations that may still be queued (`parse.rs:1034-1040`). With `recording_deps`, `install` checks at install time that every constant a queued declaration mentions is already declared, and records which job owns each node and the edges between jobs (`check_dependencies_for`, `parse.rs:1223-1236`, `1651-1672`, `1723-1825`).

## Headline

Extend the typed entry trace with a `read` step whose Rust transition is `read inst inp input size = Result.ok (.Ok (), inp')`. The step carries a `DeclStream S₀ S₁` and relates each endpoint to its checked world. For the typed trace with idle views, require an unfailed transaction and the physical invariants of the fold below at each boundary. Carry the stored context and generation of each queued job, with equal contexts for equal generations. Every safe row must either resolve in the world’s binding table or have a pending job for its declaration. Once the final flush empties the queue, every safe row must resolve. Compile the resulting `EntryTrace` to a `DeclStream` to obtain `entry_stream_sound`.

For `read_sound`, assume the shell laws and the line law below. Start with an input related to `S₀`, with `WorldAgreesC` and `EntryPhys`. `EntryPhys` requires live ingest index maps, dependency recording off, a closed dependency table and no open mutual block. For the pinned reader, also establish that the job owner table starts empty. Given a successful `read`, construct `S₁` and a `DeclStream S₀ S₁` that admits every safe installed row with its typing in stream order. Establish the same relation for `inp'` and `S₁`, together with `WorldAgreesC` at `S₁` and `EntryPhys inp'`. Derive the table facts along the trace by proving them at `Input::new` and preserving them at each entry point.

Unsafe and partial constants, mutual definition cliques (which Lean only admits unsafe or partial) and unsafe inductive blocks are installed without a logical step: their step is physical only and keeps the logical world. Nested blocks (`nnested > 0`) are admitted by `generate_nested`; the existing admission (`InductiveEndToEnd`) is for `nnested = 0`, and `CheckBlockNested` covers a nonempty nesting only at zero parameters, so nested blocks beyond that are an explicit scope condition of `read_sound` until their admission is proved.

The stream may declare any well-typed axiom, including one that refutes classical logic (`axiom bad : ∀ P : Prop, P`). Admission does not need a model. `entry_stream_classical_model_exists` and `entry_stream_consistent` are corollaries under the hypothesis that every step of the stream is `StepOK Entry.SetSupported`. For a step admitting an axiom, that is `ClassicalAxiomOK` of its type, a premise on the stream and not a check of the kernel.

`read_and_check` (`drop_ingest = true`) consumes the input and drops the environment's name interning (`env.rs:648-650`) before the final flush (`parse.rs:599-602`), which breaks the intern-inverse clause of `NameTablesOK`, so its settlement cannot use that clause. It gets a terminal theorem: the `DeclStream` and coupling at the flush, with no invariant on the consumed input.

## The line law

`ingest::lines` is external in the extraction (`FunsExternal.lean:1006-1022`). Its contract joins the shell laws of `InHouseShellOps` (`EndStatement/Statement.lean:998`):

`ingestLinesLaw`: if `ingest.linesT0read_innerclosure inst inst input s₀ = Result.ok (.Ok (), c, c₁, c₂)`, there are states `s₀, …, s_k` and slices `ℓ₁, …, ℓ_k` such that each `call_mut s_{j-1} (j, ℓ_j)` returns `(.Ok len_j, s_j, …)`, the line numbers are `1, …, k`, and `c.1 = s_k.1`, `c₁.2.1 = s_k.2.1`, `c₂.2.2 = s_k.2.2`.

This is what `ingest.rs:363-397` does on success: it calls `consume` on consecutive lines numbered from 1 and stops at the first error. The law says nothing about which bytes the lines hold, and the proof needs nothing about them. An error from the stream is out of scope: `read` then only sets `transaction_failed` (below).

## Two passes

A logical step per line is not available during the fold: a queued declaration is not yet checked, so no `WorldAgreesC` holds for it until the final flush. `read_sound` therefore has two passes.

**Physical fold.** Over the closure states, an invariant `ReadInv` holds: the M1 invariants (`StoreOK`, `LevelArenaWF`, `InstOK`, `EnvOK`, `NameTablesOK`, `StoreInvAt`, `PinD2At`), `IngestTablesOK`, the views' state (`views.read_copy_component`, `views.local`), the dependency tables, and the pending facts of the installed rows. The pending facts are conditional per-record facts:

- a queued row has the typing obligation its job discharges when checked;
- a package row admitted during the stream has its typing given that every queued row it depends on is checked;
- the install-time dependency check gives the footprint property over `CFootprint`: every constant a row mentions, through fixed spellings and transitively through the rows it reaches, is declared earlier in the stream or in the same atomic block. This rules out cycles such as `thm f := g; thm g := f`. It covers both modes of the check (`check_dependencies` and `check_dependencies_for`) and needs the dependency tables (`dependencies`, `dep_graph.owner`) not to be stale for any node they mark.
- a queued job keeps only handles made before the record that queued it: its type and value come from the index maps, filled before the checkpoint, and `job.value` aliases the row's body.

**Assembly.** Once every queued job has been checked successfully, discharge the conditional typing obligations in stream order. The footprint property lets each step of the `DeclStream` use the preceding rows and the declarations in its own atomic block.

## The ingest-table invariant

`IngestTablesOK inp` says that each name index gives a handle with a key in `inp.env`, each level index gives a cell in `inp.t.u.levels` and each expression index gives a term that decodes with no free variables. This covers the identity prefix and both the dense and sparse parts of each map.

The stateful calls leave the maps at their initial contents. At rollback, `indexMapOK_of_idle` recovers the invariant from the root name at index zero, level zero at index zero and the empty expression map. The reader writes these maps. For each insertion, prove the property for the new handle and transport it for the old handles along arena growth. For names use `NameOK.mono` on the key arena. Show separately that `visible_constant` sends a valid name handle to a valid name handle. For the rewind, use the fact that `commit_term` updates the maps before the checkpoint for a declaration.

## Steps

**Builders.** `name_record` calls `env.str_name` or `env.num_name` and inserts the handle into the name map. A string part may set `views.read_copy_component`. `level_record` uses `t.succ` or `t.level`. `expr_record` and `fast_line` build nodes with `import_node`, which is `Storage.node` with sharing only for leaves (`scope_backend.rs:485-495`), and `import_compound`, which appends a compound node with `Meta.combine` of its children's metadata and no local (`scope_backend.rs:468-473`). When the children have no free variables, that is the metadata `Storage.meta_of` computes, so `import_compound` stores what `Storage.node` without sharing does. `MData` only aliases an index. For both parsing paths show that the builder leaves the declaration rows unchanged and preserves the store and environment invariants. Use the children’s readings to prove that each new expression has no free variables.

**Declarations.** Outside a mutual block, `constant` calls `declaration`. The fast path passes the output of `fast_declaration` to the same function. In both paths `declaration` calls `install` with the record’s theorem flag and `false` for the fingerprint flag (`parse.rs:1179-1181`). For `base_decl`, derive the name bound and closed type from the index lookups and the view’s name mapping. Use the duplicate check to establish distinct universe parameters. For `fast_declaration`, account for the preset theorem identity in redeclaration checks.

**Mutual definitions.** `clique_member` collects records into the input's `clique` and calls the typed path's `mutual_definition_block` on the complete block. Until then the record only changes `clique`. `record` refuses any non-`def` record while `clique` is set, and an open clique fails the stream.

**Quotients.** After `base_decl` builds a declaration with `Kind::Quot`, follow the call to `quotient::declare`. Relate the checked type and the roles of the quotient operations to the corresponding declaration steps.

**Inductive blocks.** `inductive::add` reads the types, constructors and recursors with `base_decl`, `uint`, `flag` and `constant_names` (`inductive.rs:639-720, 837-880`). Follow `block_header` and `ordered_ctors` to the call to `check_block` with `BlockRecords::Export(recs)`. Show that interning the header levels preserves the term nodes and the three index maps’ validity. Match the header names to the formers in order, establish the parameter and field count bounds and prove `DeclFacts` for the safe rows. Each supplied recursor must be total and have distinct universe parameters. The export path has five further obligations.

- *Supplied metadata*: the type records carry `numNested`, `isRec` and `isReflexive`. `generate_nested` checks the nested count against the computed one (`inductive.rs:2893-2902`), and `check_block` checks the flags (`inductive.rs:588-600`). These are pure checks. The record counts are `usize` where the typed path's are `u32`, so the bound `CheckBlock.lean:712` takes on the metadata is a premise the Export path establishes. `declare_inductives` (`inductive.rs:2973-3001`) installs the supplied per-type flags on restored nested blocks (`inductive.rs:1217-1230`).
- *String literals*: `check_block_literals` reads the supplied recursors' rules too and may set `string_package` (`inductive.rs:609-618`, `626-635`).
- *Reserved names*: `reserve_names` also reserves the supplied recursors' names, and the generated recursors are not added to the names `validate_all` (`inductive.rs:820-834`) revisits. In their place it validates the supplied recursors, installed by then.
- *Supplied recursors* (`verify_recs`, `inductive.rs:1878-1900`): each supplied recursor names a generated one. Its metadata equals the generated recursor's and its universe parameter count matches. Its type and rule right-hand sides, instantiated at the generated parameter levels (`param_levels` of the generated names), are `same_term` (`inductive.rs:120-145`) to the generated ones. When the parameter lists differ, `params_within` restricts the supplied terms to their own parameters. `declare_supplied` installs the supplied row with the generated recursor's `induct`. Instantiation normalizes levels (`substitute` through `make_max`/`make_imax`, `verified_level_subst.rs:99-105`), so the installed term may differ from the generated one syntactically (`Sort (max 0 v)` against `Sort u`) and agrees with it only up to level denotation. The installed row's reading is therefore derived by conversion: `instantiate_levels_ok` (`Instantiate.lean:806-813`) reads the instantiated term as the installed term's reading with the parameters substituted, `same_term` gives the generated term's reading, and universe parameters are positional in `Metalean`. Together these read the installed row as the generated recursor. The transport runs backward, from the generated handle to the supplied one, for the type and for every right-hand side zipped with its generated rule: `ExprDenotes` and `ExprProjTeleOK` of the supplied handle under its own parameters follow from those of the generated handle under the generated parameters, through `instantiate_levels_ok` with the positional renaming. `UnivDenotes` reads into `Metalean`'s level quotient by evaluation, so a level and its instantiation read alike under the positional renaming (`LvlDenotes.inst`, `LvlDenotes.unique`). The supplied and generated parameter lists differ in names but have the same length, and the transport states the generated reading as the supplied one instantiated at the renaming `i ↦ param i`, which needs no cast between `Expr ζ ps.length n` of the two lists. The transport proves that the two readings agree, not that the supplied side has one: a level such as `imax q 0` with `q` outside the parameters normalizes away under substitution. The supplied term's positional level readings come from `verify_rec`'s branch (`inductive.rs:1953-1959`); `declare_supplied` installs the row through `replace` (`inductive.rs:1915-1930`) and runs no universe-scope check of its own. When the parameter lists are equal, instantiation at the generated parameters is the identity (`instantiate_levels_identity`), so `same_term` makes the supplied terms the generated ones and their readings are the generated readings. When they differ, `params_within` accepts the supplied type and every rule right-hand side, and `base_decl` makes the supplied parameters distinct (`parse.rs:465-468`). In this case prove that every level in the checked terms uses only those parameters. Supply the resulting disjunction for each recursor.
- *Omitted recursors.* `reject_omitted_reductions` checks that no supplied rule’s right-hand side mentions an omitted recursor. This keeps the supplied rules closed over declared constants when `verify_recs` removes the omitted names from the declaration map. Apply `journaled_remove` at each removal to preserve the journal and the flat base. While the block is installed, `Environment::taken` uses `recursor_family` to reserve these names (`env.rs:575–584`). The unit test at `inductive.rs:3451–3463` shows that declaring `N.rec` fails before rollback and succeeds afterward. The logical step adds the full block. The physical correspondence relates exactly the installed rows to their block entries. The omitted recursors do not resolve in `WorldAgreesC`.

**Commit and rewind.** For a record returned by `commit_term`, `commit_inner` checkpoints the terms and logs the declarations the record writes. On success it rewinds the expression nodes and keeps the levels, including any result and index levels interned for an inductive. For each written name that still has a row, use the successful `check_kept_handles` assertion. Each type, definition value, rule right-hand side and body in the row’s identity lies below the node checkpoint, and each inductive result and index lies within the retained levels. Children precede their parents, so the checkpoint’s node readings suffice for these expressions. For queued jobs use the type and value handles read from the index maps before the checkpoint. To preserve the dependency marks, show that every walk starts below the checkpoint and follows only child edges. The set of checkpoint nodes is closed under those edges, so the walk adds no mark for a discarded node. Transport the conditional package facts along the same preserved readings.

**Errors.** `read` is claimed only on `.Ok`. An input that has already failed is refused by `transaction_ready`. Any other error passes through `transaction_result`, which sets `transaction_failed`, after `read_inner` may have submitted and finished a full batch of earlier jobs (framed by the existing batch theorems). Every later entry then refuses until a rollback, which `Transaction.lean` covers.

**Flush.** The pinned extraction ends `read_inner` with `flush`. The production reader calls `flush_with_order(monotonic_deps)`. For a nonempty queue, `dispatch_batch` takes the jobs and `settle_batch` checks coverage by original job index. To prove `read_sound`, show that a successful flush leaves the queue empty and that each queued declaration has a successful check for its own job in its recorded context. Use the worker results to discharge the typing obligations even when the jobs ran out of order.

## Reuse

- `DeclStreamSoundness.lean` defines `CheckedWorld`, `DeclStreamStep` and `DeclStream`. The stateful theorem `flush_with_order_simP` gives `FlushPost` under its session hypotheses. The stateful release excludes the reader.
- Prove that the builder steps preserve `WorldAgreesC`. For both kinds of package, invert a successful `finish_package` to recover success of its argument and preservation of the terms, environment and queued jobs. For `read_and_check`, use the name table facts that survive dropping the interning table (`FlushNameTablesOK`).
- For quotient records, use `quotient_declare_sound` under its store, environment and non-root hypotheses. Prove the premises of `quot_decl_step_type_sound` and `quot_decl_step_member_sound` for the resulting rows.
- For inductive records, prove the export obligations above before using the block argument for the installed rows.
- `Instantiate.instantiate_levels_ok`: the supplied recursors' readings.
- `Transaction.lean`: `transaction_ready` and `transaction_result`.

## Not covered

`parse/trusted.rs` and `parse/trusted/plan.rs` read trusted flat images, a separate entry point. Index statistics (`KERNEL_INDEX_STATS`) only print.

## Proof order

Pin-independent first:

1. `IngestTablesOK` and the builder records, including `import_node` and `import_compound`.
2. The footprint property of the install-time dependency checks.
3. `record`'s dispatch, `constant`, `clique_member` and `quotient::add`, over the install-level lemmas.
4. The Export branch of `check_block`: supplied metadata, `verify_recs` with the conversion argument, `declare_supplied`, omitted recursors and the partial correspondence.
5. The arena-shrink lemma.

After the re-pin:

6. `commit_inner`, the closure step, `ingestLinesLaw`, the two passes and `read_sound`.
7. `EntryTrace`, `entry_stream_sound`, the conditional corollaries and the terminal theorem for `read_and_check`.
