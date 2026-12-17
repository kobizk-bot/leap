# Stateful layer: the simulation relation, parts 2 to 4

This file gives the Lean text of the simulation relation `Rep` and of the failed-input relation `RepFailed` of the [stateful layer plan](stateful-layer-plan.md): the transactions and checkpoint tokens (part 2), the caches (part 3) and the pending jobs (part 4). Part 1, the term-store and name-table invariants and the denotation of handles, is in [stateful-layer-frame.md](stateful-layer-frame.md). The model correspondence is defined in `Layered/Sim/RepModel.lean` and assembled with the physical invariants in `Layered/Stateful/Rep.lean`.

Where the Lean text here and the Lean files differ, the Lean files stand. Existing predicates are cited with their file and line at the revision `4a07cef17c`, under `kernel/verification/refinement/layered/Layered/`. Rust references are to `kernel/src` at the frozen kernel `fd7185ea7f`. Each clause names the rows of the [field table](stateful-layer-fields.md) it covers.

State and Lean location: [stateful-layer-plan.md](stateful-layer-plan.md) §4.

## 1. Shape

```lean
/-- What the proof remembers of one open checkpoint. -/
structure SavedMark where
  inpC    : parse.Input                    -- the input the checkpoint call returned
  cp      : parse.transaction.Checkpoint   -- the token it returned
  tokenId : TokenId                            -- the host's name for that token
  e0      : env.Environment                -- the environment journal's snapshot
  rowsC   : U32 → Option env.Decl          -- the rows of `inpC.env`

/-- Ghost data of the relation: remembered by the proof, stored by neither the Rust nor the model. -/
structure RepGhost where
  rows  : U32 → Option env.Decl            -- the rows of the input's environment
  marks : List SavedMark                   -- the open checkpoints, innermost first

def Rep (s : parse.Input) (k : K) (g : RepGhost) (ctr : Nat) : Prop :=
  s.transaction_failed = false ∧ k.failed = false ∧
  RepPhys s g.rows ∧            -- part 1, physical half (stateful-layer-frame.md)
  RepRows s k g ∧               -- part 1, the rows denote the model's entries (section 6)
  RepMarks s k g ctr ∧          -- part 2
  RepCaches s g ∧               -- part 3
  RepJobs s k g                 -- part 4

def RepFailed (s : parse.Input) (k : K) (g : RepGhost) (ctr : Nat) : Prop :=
  s.transaction_failed = true ∧ k.failed = true ∧
  RepPhysFailed s g.rows ∧      -- part 1 (stateful-layer-frame.md)
  RepRowsForward s k g ∧        -- part 1, the model's rows are present and denote (section 6)
  RepMarks s k g ctr ∧          -- part 2, unchanged
  RepCachesFailed s             -- section 5
```

`ctr` bounds the owners of the input’s open checkpoints. Draws come from the process-wide counter `CHECKPOINTS` (§2).

## 2. Part 2: transactions and checkpoint tokens

Covers the rows `transaction`, `dependency_undo` and the journals of `env`, `names`, `levels`, `exprs`, `views` (field table 1.1, 1.2, 1.5) and the nine fields of the token (field table 7).

```lean
/-- What holds of the input a checkpoint returned, `below` marks older than it. It is what makes
the input a rollback restores satisfy `Rep` again. -/
structure MarkOK (below : Nat) (m : SavedMark) : Prop where
  phys       : RepPhys m.inpC m.rowsC
  views      : ViewsIdle m.inpC (below + 1)                               -- Session/Core.lean:66
  live       : EnvOK m.inpC.t m.inpC.env synthetic.Context.LIVE m.rowsC   -- Check/EnvInvariant.lean
  idle       : m.inpC.jobs.val = [] ∧ m.inpC.transaction_failed = false ∧
               m.inpC.env.checking_cache = none
  entry      : EntryPhys m.inpC                                           -- Check/EntryPhysCore.lean:24
  literals   : LiteralAdmission m.inpC                                    -- Check/NdjsonDeps.lean:1423
  stringPackageSafe : StringPackageOK m.inpC
  natLitVisible : NatLiteralVisibleOK m.inpC
  declsClosed : DeclsClosed m.inpC.t m.inpC.env                           -- Check/EnvInvariant.lean:206
  baseHolder : HolderOK m.inpC.t m.inpC.env m.inpC.base_verdicts.1 m.inpC.base_verdicts.2
  -- the token's fields, one clause each (field table 7)
  owner      : m.inpC.transaction = some m.cp.owner
  terms      : term.Terms.checkpoint m.inpC.t = Result.ok m.cp.terms
  names      : m.cp.names.val = arenaLen m.inpC.env.names
  memoLen    : m.cp.dependencies.val = m.inpC.dependencies.len.val
  count      : m.cp.count = m.inpC.count
  stringFlag : m.cp.string_package = m.inpC.string_package
  viewsMark  : m.cp.views.current = none
  -- the journal's snapshot is the environment at the mark
  agrees     : EnvAgrees m.inpC.env m.e0                                  -- Check/EnvTransaction.lean:133

/-- Unmarking the nodes logged since the mark gives the dependency memo the mark saved. -/
def DepUndoAt (s : parse.Input) (m : SavedMark) : Prop :=
  m.cp.dependency_undo.val ≤ s.dependency_undo.val.length ∧
  ∀ j : Nat, memoFlag m.inpC.dependencies j =
    (memoFlag s.dependencies j &&
      !(s.dependency_undo.val.drop m.cp.dependency_undo.val).any (fun e => e.val == j))

/-- A reader index map holding `init` and nothing else, with `k` open checkpoints and empty undo logs. -/
def IndexIdle (m : parse.IndexMap) (init : List U32) (k : Nat) : Prop :=
  m.identity.val ≤ init.length ∧
  (∀ i, i < m.identity.val → init[i]?.map (·.val) = some i) ∧
  m.dense.val = init.drop m.identity.val ∧
  (∀ i, KernelModel.FiniteMap.lookup m.sparse.contents i = none) ∧
  match m.undo with
  | none => k = 0
  | some u =>
      0 < k ∧ u.dense.val = init.length ∧ u.replacements.val = [] ∧ u.sparse.val = [] ∧
      u.checkpoints.val = List.replicate (k - 1) (u.dense, 0#usize, 0#usize)

structure RepMarks (s : parse.Input) (k : K) (g : RepGhost) (ctr : Nat) : Prop where
  mark        : ∀ i m, g.marks[i]? = some m → MarkOK (g.marks.length - 1 - i) m
  -- the journals of the current input that hold nothing: the module views and the reader's index maps
  views       : ViewsIdle s g.marks.length                                -- Session/Core.lean:66
  readers : IndexIdle s.names ([0#u32]) g.marks.length ∧
    IndexIdle s.levels ([0#u32]) g.marks.length ∧
    IndexIdle s.exprs ([]) g.marks.length
  -- the chain of tokens
  transaction : s.transaction = g.marks.head?.map (·.cp.owner)
  parents     : ∀ i m, g.marks[i]? = some m → m.cp.parent = g.marks[i + 1]?.map (·.cp.owner)
  owners      : (g.marks.map (·.cp.owner)).Nodup ∧ ∀ m ∈ g.marks, m.cp.owner.val ≤ ctr
  -- what rollback reads of the current input
  journaled   : EnvJournaled s.env (g.marks.reverse.map (·.e0))           -- Check/EnvTransaction.lean:145
  chain       : (g.marks.reverse.map (·.inpC.t) ++ [s.t]).Pairwise TermsPrefix      -- Session/Reach.lean:137
  nameChain   : (g.marks.reverse.map (·.inpC.env) ++ [s.env]).Pairwise NamesPrefix  -- Check/EnvTransaction.lean:140
  depUndo     : ∀ m ∈ g.marks, DepUndoAt s m
  outermost   : g.marks = [] → s.dependency_undo.val = []
  depUndoDesc : (g.marks.map (·.cp.dependency_undo.val)).Pairwise (· ≥ ·)
  outermostUndo : ∀ m, g.marks.getLast? = some m → m.cp.dependency_undo.val = 0
  -- fields no call in scope writes, equal at every mark
  constant    : ∀ m ∈ g.marks, m.inpC.base_verdicts = s.base_verdicts ∧ m.inpC.root = s.root ∧
                  m.inpC.threads = s.threads
  -- the model's marks (section 6): `g.marks.length = k.marks.length`, and the rows of
  -- the i-th mark's input denote the entries of `k` up to its i-th mark
  model       : RepMarksModel k g
```

Like `FrameReach` (`Session/Reach.lean:142-160`), `MarkOK` records the state at a checkpoint. The Rust prefix supplies `event` and `cut` in `FrameReach`. Here `MarkOK` records `count` and `viewsMark` for rollback (`parse/transaction.rs:604, 606`) and `natLitVisible` for the marked natural literals in the saved input (§3). `DepUndoAt` is `DepUndoOK` (`Session/Reach.lean:163-166`) on the new record. `chain` and `nameChain` are the prefix half of what [stateful-layer-frame.md](stateful-layer-frame.md) calls `ArenasExtend`; its cell half follows from them and the arenas' well-formedness at both inputs (`MarkOK.phys` and part 1), and a handle that denotes at a mark denotes the same tree in `s` by its `Denotes.mono`.

In `ViewsIdle inp k`, the local and minted maps have length zero and every lookup misses. The same holds for `copies` and `copy_of`, whose journals record the empty state at each of the `k` open checkpoints. `ViewsIdle.begin`, `ViewsIdle.commit` and `ViewsIdle.rollback` maintain these facts. The empty local map and the absence of a current view give `SpellingRouteTotal.idle`. [Copy-name screening](stateful-layer-plan.md#transfer-obligations) uses the backing of the name keys and names on a legal returning run.

**The dependency log during a declare.** `check_dependencies` outside recording writes `dependencies`, `dependency_undo` and `string_package` and no other field of the relation (`check_dependencies_rep_fields`, `Layered/Stateful/RepStep.lean`). When no transaction is open it leaves `dependency_undo` as it was, which is what `outermost` needs. With marks open it may append to the log, and whether it does or not `depUndo` is kept mark by mark: unmarking what was logged since a mark still gives that mark's memo (`check_dependencies_undo`, `Layered/Session/BlockDeps.lean`, as `UndoStep`). The first lemma says nothing of the log under an open mark and the second nothing of the other fields, so `RepMarks` needs both.

**The two idle clauses.** `views` is the clause `InputCore` carries for the current input (`Session/Core.lean`); it is in `RepMarks` and not in part 1 because its argument is the number of marks, and it holds of a failed input too, since no call in scope writes the views outside a module. `readers` covers the journals of `names`, `levels` and `exprs`, which a checkpoint opens (`parse/transaction.rs:517-519`), a commit closes (`:557-559`) and a rollback undoes (`:589-591`). No call in scope inserts into these maps: they hold what `Input::new` put there (`parse.rs:710-712`; `IndexMap::insert` of `0 ↦ 0` on an empty map lengthens the identity prefix to 1 and leaves the dense part empty, `push_fresh`, `parse.rs:67-73`, called at `:98`, *read*), and each open checkpoint logged nothing (`begin`, `commit`, `rollback`, `parse.rs:108-152`, *read*). So a rollback leaves their contents alone, and `IngestTablesOK` (`Check/NdjsonBuilders.lean:30`) of the input it returns follows from `readers` and part 1 alone: name 0 has the root key (`NameKeysOK`), level 0 is `Zero` (`LevelArenaWF`), and `exprs` is empty. The NDJSON reader is not an entry point of this layer: the signed call alphabet has no reader call (`Call`, `EndStatement/Calls.lean:98-120` on the trunk: creation, the four builders, declare, flush, the three checkpoint calls, the three queries, inspect, the view naming calls and the two memory calls; *read*), and the only writers of the three maps outside the journal calls are the reader's record functions and its release of the ingest tables (the fast reader's `push_fresh` at `parse.rs:1182, 1200, 1225, 1272, 1290, 1303, 1321, 1365, 1410, 1435`, the general reader's `insert` at `:1482, 1509, 1553, 1558`, and `release_ingest_tables` at `:868-870`; measured by grep over `parse.rs`, `parse/*.rs`, `declaration.rs`, `inductive.rs`, `quotient.rs`, `builtins.rs`). If the reader is ever added to the alphabet, `IndexIdle` becomes a journal clause with contents.

**The tokens the host holds.** A `Checkpoint` is a value of the host's state, not of the input. The clause that ties it to the marks is stated on the host's token table, once per session state `σ`:

```lean
def RepTokens (σ : HostState) (g : RepGhost) : Prop :=
  ∀ m ∈ g.marks, σ.tokens m.tokenId = some m.cp
```

The simulation theorem of rollback and of commit takes the token from that table. With `transaction` and `owners.1`, `owns_checkpoint` (`parse/transaction.rs:535-541`) returning `Ok` then identifies the token as the innermost mark's.

**The counter.** `Input::checkpoint` calls `flush`, draws from the process-wide `CHECKPOINTS` counter, then passes the result to `checkpoint_after_flush` (`parse/transaction.rs:508–533`). The update in `next_checkpoint` (`parse/transaction.rs:11–14`) uses `fetch_update` with `checked_add(1)`. It yields the successor of the value read on success and no owner on failure. Other inputs draw from the same counter. For this input, `owners.2` bounds each open owner by `ctr`. Only a successful checkpoint changes that bound.

In layer (A) ([stateful-layer-end.md](stateful-layer-end.md) §1.3), `simple_checkpoint_step` (`Layered/Stateful/PureSim.lean`) applies `checkpoint_simP` directly. For a live input, `checkpoint_simP` splits the generated run and its `SimpleReplies` at the flush. After a successful flush, the next reply is the draw. On checkpoint success, `checkpoint_after_flush_owner` identifies `cp.owner` with the drawn identity. By `DrawInv`, the entry bound is zero or at most an earlier draw for this input. By `FreshDraw`, the new identity is positive, distinct from all earlier draws and above all earlier draws for this input. This supplies `ctr < cp.owner.val` to `rep_checkpoint_okP` in `Layered/Stateful/FlushP.lean`. It returns `Rep` with the new mark and bound `cp.owner.val`. The caller uses the identity's membership in the final draws to restore `DrawInv` in `checkpoint_success_step`.

All refusals leave the marks and bound unchanged. For an already failed input, `failedCheckpointSimPost` gets the unchanged input from the failed flush. For a live input whose flush fails, `flush_simP` supplies `RepFailed`. Neither case reaches the draw. If the flush succeeds and `checkpoint_after_flush` fails, `rep_checkpoint_after_flush_errP` preserves `Rep` at the flushed state, even if a draw has already consumed an identity.

In layer (B), `Run.simpleStep` uses `Run.callDraws_fresh` (`Host/SessionDraws.lean`) to supply freshness against earlier draws of this call and draws of calls that returned earlier. The counter updates can take effect in a different order from call returns. `Run.returned_owner_pos` and `Run.returned_owners_ne` give positivity and distinctness. Within a call, `Run.ownerDraws_ordered` orders the updates. For successive calls on the same input, exclusive access gives the ordering needed by `Run.sameInput_owner_lt` (`Host/RunDraws.lean`). Only the identity a reply denotes is read (`replyDraw`, `Host/CheckpointLog.lean`). The value carried by an error reply is ignored.

## 3. Part 3: caches

Covers field table 1.3 (`stores`, `large_checking_release`) and 1.4, and the constant fields of 1.1 to 1.3.

```lean
structure RepCaches (s : parse.Input) (g : RepGhost) : Prop where
  -- spelling context: `context`, `generations`
  cached       : Layered.Check.CachedContextOK s
  -- the package's verdicts and the names they were checked with: `package_verdicts`
  packageHolder : HolderOK s.t s.env s.package_verdicts.1 s.package_verdicts.2   -- Check/VerdictProvenance.lean:44
  -- the base's verdicts: `base_verdicts`
  baseHolder   : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2
  -- the workers' pool: `stores`
  pool         : ∀ st ∈ s.stores.val, StorePoolEntryOK s g.rows st             -- Check/StorePool.lean:28
  poolPhys     : ∀ st ∈ s.stores.val, StorePhysOK st s.t.scope s.env.names       -- stateful-layer-frame.md 3.1
  -- dependency marks, reader tables and the open mutual block:
  -- `dependencies`, `names`, `levels`, `exprs`, `recording_deps`, `stream_memo`, `clique`
  entry        : EntryPhys s                                              -- Check/EntryPhysCore.lean:24
  -- the string-package flag and the literals of marked roots: `string_package`
  literals     : LiteralAdmission s                                       -- Check/NdjsonDeps.lean:1423
  stringPackageSafe : StringPackageOK s
  natLitVisible : NatLiteralVisibleOK s
  -- every installed row's constants, block metadata, and literal support are declared/spelled
  declsClosed  : DeclsClosed s.t s.env                                    -- Check/EnvInvariant.lean:206
  -- theorem fingerprints: `fingerprints`
  fingerprints : FingerprintsValidFor s s.fingerprints                    -- Check/Fingerprints.lean:519
  -- fields at their initial value on a session input
  constant     : s.recording_deps = false ∧ s.env.written = none
```

```lean
def CachedContextOK (s : parse.Input) : Prop :=
  KnownResolutions s.env s.context s.context.known ∧                    -- Check/EnvInvariant.lean:147
  s.context.live = false ∧ s.context.generation.val ≤ s.generations.val ∧
  ∀ text, SpellingText text → ∀ o, parse.views.Input.spelling s text = Result.ok o →
    synthetic.resolve s.env s.context text = Result.ok o
```

**The context and the package's verdicts.** `Input::context` is refreshed where the resolution of a spelling can change, and nowhere else: `refresh_context` (`parse/views.rs:815-824`) is called when a row is inserted at a spelling (`insert_decl_arc`, `parse.rs:2856-2861`), when `with_saved_decls` restores the rows (`:2873`), when a commit closes a module (`parse/transaction.rs:563`), at rollback, always with a new generation (`:607`), and at the view and mask changes (`parse/views.rs:609, 674, 759, 1002, 1047`; `parse/transaction.rs:626`). The healthy relation carries `CachedContextOK` from `Check/InputPrefix.lean`, and `PoolEligible.captured` (`Check/StorePool.lean:18`) has no premise on a reset flag. `package_verdicts` is a pair of the names the verdicts were checked with and the verdict map; a block takes it into its own store (`take_package_store`, `parse.rs:2695-2707`) and puts it back on either outcome (`return_package_verdicts`, `:2708-2710`; `inductive.rs:769-771`), and rollback empties it (`parse/transaction.rs:619`). Its one clause is the provenance of the verdicts.

**`poolPhys`.** A refused call that does not poison must return an input whose stores a later check can still use, and the physical frame lemma of [stateful-layer-frame.md](stateful-layer-frame.md) takes `StorePhysOK` of the store an engine starts from. `StorePoolEntryOK` gives it only through `StoreInv`, which a store of the first disjunct has in some world and not at the input. The clause is kept by growth of the term and name arenas, and a rollback empties the pool. A worker keeps its store across jobs only at the terms of its base (`check_one`, `parse.rs:3571-3605`: each of its three store actions rewinds the terms to the worker's base, and `Keep` clears the store first when they are above it), so a pooled store's string values are handles of frozen terms.

**Fields with no clause, and why.**

- **The six universe-scope fields** (`level_param_ids`, `level_masks`, `param_mask_table`, `param_mask_ids`, `expr_param_ok`, `param_todo`). The fast universe-scope test `params_within_fast` (`parse.rs:1871-2147`) is a filter in front of the engine's check of the same declaration, and no proof on the trunk uses its answer: the only fact proved about it and used is that it changes nothing but these fields (`params_within_fast_frame`, `Check/UniverseScopeFrame.lean:119-124`, used at `Check/InstallDecls.lean:462-465` and `Check/InstallFrame.lean:226-238`; *read*). A wrong entry can only make the kernel refuse or panic (`parse.rs:1861-1864`), never accept what the engine would refuse (*read*): only a safe declaration consults the tables (`check_universe_scope`, `parse.rs:1857-1866`, called at `:1794, 1798`), and the engine then checks it with every universe level of every constant (`check_constant`, `nbe.rs:5003-5042`, the test at `:5028-5040`) and of every sort (`nbe.rs:5329`, and `:5052` for a sort value) tested against the declaration's parameters. A flagged declaration and a mutual block use the structural scan, which reads the level arena and not the tables (`check_uninterpreted_expr`, `parse.rs:2177-2270`, called at `:1782, 1790, 1843-1844`). So these fields are unconstrained in `Rep` and in `RepFailed`, although three of them survive a rollback.
- **`dep_todo`**: emptied at each use before it is read (`parse.rs:2365-2366`).
- **`stream_memo`**: read and written only under `recording_deps` (`parse.rs:1896-1927, 2353-2383, 2389-2428`), which is false on a session input (`EntryPhys`); reset when a batch is dispatched and at rollback.
- **`large_checking_release`**: a flag for the caller, read by no check.
- **`threads`**: constant; it is in `RepMarks.constant`.

**What each clause is used for at the entry of a call**, from the read marks of the field table:

| Clause | Read by |
|---|---|
| `cached` | a deferred declare, a flagged declare, a mutual block, each stage of an inductive block. Not by a query or a quotient member, which run at the live context. |
| `packageHolder` | an inductive block (`take_package_store`, `parse.rs:2695-2707`). |
| `baseHolder` | an inductive block (`stage_store`, `:2684-2694`), a flush (`pooled_store`, `:2641-2646`), a query (`pooled_verdicts`, `:2648-2663`). |
| `pool`, `poolPhys` | a flush, for the stores handed to workers; a query, for their verdicts only. |
| `entry`, `literals`, `stringPackageSafe` | Declarations that mark dependencies, final block validation and the literal checks on query operands. |
| `natLitVisible` | A dependency walk that skips an already marked natural literal in the current view. |
| `fingerprints` | a declare of a theorem. |

**The store of a worker.** `StorePoolEntryOK` (`Check/StorePool.lean:28`) keeps both of its branches: `Store::for_context` resets a store only when it has a generation and that generation differs from the context's (`nbe.rs:878-885`), so a store of no generation is used as it is and the third conjunct of its branch, that its values hold in every world, is needed. `PoolEligible.batch` (`Check/StorePool.lean:20-21`) has no instance at a call boundary, since a batch lives inside one flush (`check_queued_with_order`, `parse.rs:2739-2747`).

**String admission.** `StringPackageOK s` relates the dependency memo to the current view. A marked `.Str` cell implies `s.string_package = true`. A true flag implies `StringPackageAdmitted s`. Every name in `Model.strLitNames` then resolves through `Input::spelling` at its exact text to a declaration with both flags clear. On a cache miss, `string_literal_support` checks the ten spellings and `canonical_string_package` checks their declarations before setting the flag. On a memo hit use the marked-cell implication and the cached admission. `clear_dependencies` clears the marks and flag together. Rollback restores the flag with the saved environment, view and dependency state. [Dependency walk](../../../kernel/src/parse.rs) · [String schema](../../../kernel/src/nbe/string_schema.rs) · [Rollback](../../../kernel/src/parse/transaction.rs)

**Natural literals in the current view.** For every dependency-marked `.Nat n` cell, `NatLiteralVisibleOK s` gives a handle for each of `Nat`, `Nat.zero` and `Nat.succ`. The handle denotes the name, has a declaration in `s.env.decls` and satisfies `s.views.visible h = .ok true`. With no active view, visibility follows immediately and `LiteralAdmission.memo` supplies the declarations. In an active view a declaration can belong to a module outside the import closure. A memo hit skips the spelling checks, so the proof needs visibility at the time of reuse.

With dependency recording off, `check_dependencies_stringPackageOK` maintains visibility for marked natural literals outside the pending worklist. When the walk pops a fresh natural literal, `nat_dependencies_spelled` supplies the declarations and `literal_dependencies_spellings` gives the successful spelling lookups from the same call. `spelling_some_parts` recovers visibility for each handle. Both proofs read the same name map at the same text, so they identify the same handle. On success the worklist is empty and the marked set is closed under children, so the result covers every natural literal below the checked root.

## 4. Part 4: pending jobs

Covers `jobs` (field table 1.3) and the job types (field table 6).

```lean
/-- What holds of one queued job. -/
structure JobOK (s : parse.Input) (rows : U32 → Option env.Decl) (job : parse.Job) : Prop where
  row    : rows job.decl.«name» = some job.decl
  safe   : job.decl.unsafe_ = false ∧ job.decl.«partial» = false
  params : job.decl.params.val.Nodup
  dead   : job.context.live = false ∧ job.context.generation.val ≤ s.generations.val
  known  : KnownResolutions s.env job.context job.context.known
  env    : EnvOK s.t s.env job.context rows
  closed : TermClosed s.t job.decl.ty ∧ ∀ e ∈ job.value.toList, TermClosed s.t e

structure RepJobs (s : parse.Input) (k : K) (g : RepGhost) : Prop where
  jobs       : ∀ j ∈ s.jobs.val, JobOK s g.rows j
  -- contexts of one generation are one context
  gens       : ∀ j ∈ s.jobs.val, ∀ j' ∈ s.jobs.val,
                 j.context.generation = j'.context.generation → j.context = j'.context
  gensCached : ∀ j ∈ s.jobs.val, j.context.generation = s.context.generation → j.context = s.context
  -- ordered queue, declaration and body, earlier rows, captured spellings and demanded support
  model      : RepJobsModel s k g
```

A queued job's name denotes none of the eleven reserved constant names (`constReservedNames`), the fact the constant arms take as `ConstNameOK`. It needs no field: `RepJobsModel` gives the job's entry and row `r` with `DenotesRow s job.decl r`, so the job's name denotes `r.name`; its `JobBodyMatches` holds only for the four safe constant declarations (`.axiom _ false`, `.definition _ _ _ .safe`, `.theorem`, `.opaque _ _ false`), on which `Inv.rows` gives the entry's layout as `RowsOfSafeConst`, which contains `ReservedOK` of `r`; and `ReservedOK.const_not_reserved_ind_or_quot` excludes the eleven names for a constant row. `validate_signature` establishes it at declare (`parse.rs:1817-1827`), before the row enters the model.

`JobOK` records the job's physical row, safety, parameters, captured context, known names, environment and closed terms. `RepJobsModel` (§6) relates its position, declaration, dependencies and captured resolutions to the model. The job's terms denote trees in the current arenas, and growth preserves those denotations.

**Support at submission.** For a job at entry `e` with index `idx`, put `before := k.entries.take idx` and `C := Model.cone e.spelled before e.decl e.rows`. A spelling is ready when it is a seed and has a safe earlier row.

```lean
let Ready (sp : Name) : Prop := sp ∈ e.spelled ∧ ∃ r ∈ logical before, r.name = sp
```

`RepJobsModel.entries` requires the following implications at this prefix.

- A ready `Nat` requires ready `Nat.zero` and `Nat.succ`. A ready `Bool` requires ready `Bool.true` and `Bool.false`.
- A natural literal in the submitted declaration or a row of `C` requires all three `natLitNames`. A string literal in either requires all ten `strLitNames`, including the three natural names. Inspect declaration types and values, including theorem and opaque bodies. For a row inspect its type, definition body and recursor rule right-hand sides.

In a session, `install_deferred_sim_of_pass` establishes these clauses using the reserved inductive layouts for the constructor pairs, declared literal dependencies and `Inv.safe_of_nat_bool` for naturals, and string admission for new strings. `string_literal_support_admitted` supplies admission on a cache miss and `check_dependencies_stringPackageOK` carries the cache invariant through a successful dependency walk with `recording_deps = false`. For a string in an earlier cone row use `RepRows.strLitSafe` on the pre-submission state. For a module use the support visible through the owner and the exact routing of the current view, including for imported rows ([M6 §§2.3, 4.2 and 5.1](stateful-layer-m6.md)).

**Use by the worker.** In `WorkerSoundP.worker_declDerivesCert_sound`, match the job position, deferred index and entry against `RepJobsModel.entries` using the jobs supplied by `FlushInput`. The snapshot may contain later rows. Use the job's strict prefix for every `Ready` witness, even if the earlier row containing the literal is itself unchecked. For a safe job referring to such a row with a string literal, an unsafe or partial `String.ofList` cannot supply its logical row. The canonical package check rejects that package at submission (`parse.rs:2509-2520`, `nbe/string_schema.rs:139-145`), and `StringPackageOK` supplies safety on a cache hit. Installing support after the job's cut cannot satisfy `Ready` either. `DeclsClosed` in the current environment alone gives no such prefix guarantee.

For each demanded fixed name, recover the captured resolution from the entry's equivalence on `Model.fixedNames`. Use `SafeRowsFor.prefix` for the physical witness of the earlier logical row. Identify its handle by name-key injectivity in the source and `EnvRows.names`. Transport the declaration, resolution and decoding to the fork using `EnvSnapshotOf` (same maps and name and key cells). The spelling is a seed, so `Model.cone_seed_mem` puts that row in `C` and `keepOfCone_eq_true_iff` keeps its handle. This supplies the constructor and literal clauses of `PhysWorldCoupled`. For `strLitInCone`, apply `HostBridge.termHasString_to_tree` at the witnessed type, definition body or rule right-hand side, obtain all ten bindings, then use `StrLitInCone.toHeads` for the particular text. Use the declaration clauses separately for literals in the job itself.

Keep `predBindingTable.support` restricted to the cone and `WorldAgreesC.spellingsAgree` exact, including absence for unresolved, undeclared or flagged spellings. The comparison of aliased `Char.ofNat` and `Nat.succ` handles in `L/Nbe/Sound/StringNativeRules.lean` uses the undeclared and flagged cases. The ten string bindings also give the seven slots of `StringKnownKept` for the worker's restricted world and the three natural slots. `GenKnownMatch` and `spellingsDecode` cover the full registry (`fixedSpellings` in the host, `Model.spelledNames` in the model). `spellingsInCone` requires membership in `Model.fixedNames` as well. [Worker](../../../kernel/verification/refinement/layered/Layered/Stateful/FlushP.lean) · [Host bridge](../../../kernel/verification/refinement/layered/Layered/Stateful/HostBridge.lean)

A batch exists only inside a flush. The deferred branch of `install` captures the context before insertion and appends the job afterwards (`parse.rs:1817-1827`).

**The shared rows.** The worker, settlement, ordered-flush and query rows of `L/Stateful/FlushP.lean` take `FlushInput s k g`, and where they conclude about the model also `SafeRowsFor s k g` and `Model.Inv k`. `FlushInput` is the two not-failed flags, the physical clauses `FlushPhysical`, `PartialShape`, the live `EnvOK`, `EnvJournaled`, `RepCaches` and `RepJobs`. `FlushPhysical` carries `LevelMapBaseOK` and `HintIndexOK`. The query transfer uses `nameMapFlat`, `declsFlat` and `closuresFlat` for any flat name and declaration maps and for the closures when a view is current. For a session, unpacked name and declaration maps and the absence of a current view discharge all three conditions. For a module, take the map backing from `RepPacked` and the closure backing from `RepViews.viewsBases.2`. Changing only the installed blocks preserves these three facts by `flushPhysical_congr_blocks`. `SafeRowsFor` relates the environment's rows to the safe rows of the entries in both directions. The safe rows suffice: the check evidence of a flagged declaration is trivial (`CheckEv`, `theory/Model/Step.lean`), a dependency cone is a sublist of the safe rows (`cone_sublist`), and `Answers` reads the safe rows. `session_supplier` gives both from `Rep`; `module_supplier` gives them from `RepM` and `KM.Inv`, by `KM.inv_effectiveRows_safe_eq`. The same obligation applies to each supplier. Use the generated worker and query loops of [frame §4.1](stateful-layer-frame.md#41-checker-runs-and-retries), proving the evaluator and frame postconditions on the actual attempt at its returned cursor. The representation supplies the physical premises for these proofs. It gives no constraint on the poll replies.

**The results and the output frame.** The two worker rows conclude about the worker's own term store and checking store, not about the input: `CheckJobPost` and `CheckOnePost`. The input-level frame is `FlushFrame s out g`. `BatchSettlementPost` and `FlushPost` contain it, `QueryLoopPost.toFlushFrame` derives it from the loop's result, and `QueryPost` gives it with a returned answer and in the two refusals that follow the start of the flush. `FlushFrame s out g` is: arena growth, `FlushPhysical` of the output, `TermsBackingKept` and `EnvBackingKept`, the exact backing of the universe map (`MapKeep`), an agreeing environment (`EnvAgrees`) with equal declaration, name and interning maps, equal views, transaction, reader indices, root, threads, base verdicts, dependency memo and undo, recording flag and written set, the holder of the base verdicts, the journal, and four implications: `HintChainsOK`, `SingleBaseImage` at each image, `ExtendingBaseOK`, and UTF-8 validity of the string cells. The frame states equality of backing for the maps only. A node or name arena keeps whether it is mapped, its image is carried by the implications and its `FlatBaseOK` comes from the output's `FlushPhysical`, because a freeze appends to the tail of a mapped base (`Base::append`, `storage.rs:218-226` at kernel `d7f53a9545`) and `dispatch_batch` freezes. The four wrapper implications take the frame, the entry relation and the premise of their branch. With `FlushInput` of the output at the flushed model, `FlushFrame.sessionReady` (`FlushP`) gives `Rep` and `FlushFrame.moduleReady` (`L/Stateful/ModuleFlush.lean`) gives `RepM`, both at the flushed model. With `out.transaction_failed = true`, `FlushFrame.sessionPoisoned` gives `RepFailed` and `FlushFrame.modulePoisoned` gives `RepMFailed`, both at the failed model. The batch invariant between dispatch and release is `ActiveBatch`, which carries the same facts relative to the entry, the owner's declaration and name maps among them (`snapshotOwnerMaps`, `ActiveBatch.releaseOwnerMaps`).

**Refusals of a query.** `QueryRefusal` has three cases, each with its model step: before the flush the input is unchanged (`refusedBefore`, `sessionRefusedBefore`); a refused flush returns the frame and the poison (`refusedInFlush`, `sessionRefusedInFlush`); a refusal after a successful flush returns the frame, `FlushOK` and `FlushInput` of the output at the flushed model (`refusedAfter`, `sessionRefusedAfter`). The loop changes only the term store (`queryLoopRecordUpdate`), so `QueryLoopPost.toFlushFrame` gives its frame and `FlushFrame.trans` composes it with the flush's. The physical frame of a returned error is kept where the settlement imports it (`CheckJobPost`, `CheckOnePost`, `WorkerOutcomeOKP`), not in the results of flush and query.

**Where the shared proof must not assume unpacked storage.**

| Step | What the proof uses, on either storage |
| --- | --- |
| the worker's rewind after a check (`check_one_phys_frameP`) | `checkedChildLevelMapBase` from the entry's `LevelMapBaseOK`, the fork relation `TermsForkEq` and the check's `MapKeep` |
| the recheck (`recheck_phys_frameP`) | the fork's `HintIndexOK` (`forkHintIndexOK`) and `ActiveBatch` in and out |
| retiring a worker's lease (`ActiveBatch.retire_store`) | `ActiveBatch` keeps the mapped-ness of the arenas, the map equation, the packed index, the base length and the image facts |
| releasing the batch (`releasedBatch_post`) | `release_batch_frame` gives the released input as an update of the leases and ledgers; the frame holds of that input, whose outer guard is still set, and `FlushInput` holds of it with the guard cleared; both follow from `ActiveBatch`, with `ActiveBatch.releaseOwnerMaps` for the owner's maps and `declared_agrees` for the declared set |
| the error import of a refused batch (`settlement_import_frameP`) | `error_import_terms_frameP` (`L/Stateful/ErrorImportP.lean`) gives the import's frame on the term store from `LevelMapBaseOK` of the target (`DiagnosticTermsFrame`: growth, kept backing, the exact backing of the universe map, the strings); `settlement_import_attachedP` lifts it to `FlushFrame`, with `HintIndexOK` of the result from the kept packed index |
| the query loop | the loop's record update and term frame, composed by `QueryLoopPost.toFlushFrame`; only the session wrapper concludes unpackedness |
| the freeze in `dispatch_batch` | `terms_freeze_src` recovers the source equation from the returning body on a legal cursor. `scope_freeze_src` takes the packed base and the universe freeze uses `LevelMapBaseOK`. `base_append_normal` splits mapped and unmapped storage. `ActiveBatch.of_dispatch_init` uses the freeze and `snapshot_for_checking_src` to establish the batch at zero worker leases |

**The page trim.** `release_checking_memory` is a separate call from flush, settlement and the queries. For a mapped input, `repM_release_checking_memoryP` in `ModuleReleaseMem.lean` handles both the unchanged input and a trim after releasing store values on a healthy input with an empty queue. In the trim case `InputSamePages` preserves the represented reads and lookups. The flat bases can change. For each open mark `rebaseSavedMark` copies the live flat bases of `decls`, `name_map` and `name_intern` into both `inpC.env` and `e0`. The overlays, map snapshots and undo logs are preserved. This gives `EnvAgrees` for the two saved environments and `rebaseEnvJournaled` for the live environment and the updated stack. `trimRepMarks` reestablishes the mark invariant for rollback. Each position retains its checkpoint and token, with arena extension in both directions for the saved input ([M6 §7](stateful-layer-m6.md#7-where-the-module-and-snapshot-work-lives-in-lean)).

## 5. The failed input

```lean
structure RepCachesFailed (s : parse.Input) : Prop where
  -- the base's verdicts are never written
  baseHolder   : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2
  -- fields no call in scope writes and rollback does not restore
  constant     : s.recording_deps = false ∧ s.env.written = none
```

**Nothing about the spelling context.** Rollback rebuilds it: after restoring the views it calls `refresh_context(true)` (`parse/transaction.rs:606-607`), which resolves every spelling against the restored rows and takes a new generation. The restored input therefore satisfies `CachedContextOK`. Both relations require `recording_deps = false` and `env.written = none`.

**The rows of a failed input.** A refused declare may leave rows behind (the nested route keeps the auxiliary rows when its run fails, `with_saved_decls`, `parse.rs:2867-2877`), and `get_decl` answers on a failed input (`:745-747`). `RepRowsForward` (section 6) says the model's rows are still there and still denote; the bounds that make every row of `env.decls` readable are in part 1, in both relations.

**What is absent, by field**, and what rollback does with it (`parse/transaction.rs:579-613`):

| Field | In `RepCachesFailed` | Rollback |
|---|---|---|
| `package_verdicts`, `stores` | nothing | emptied (`clear_checking_stores`, `:617-620`) |
| `views`, the reader index maps | `RepMarks.views`, `RepMarks.readers` | one journal frame closed, contents as they were |
| `context`, `generations` | nothing | recomputed with a new generation |
| `jobs` | nothing | cleared |
| `dependencies`, `dependency_undo` | nothing beyond `RepMarks.depUndo` | marks undone, memo truncated |
| `fingerprints` | nothing | cleared |
| `string_package`, `count`, `clique` | nothing | restored from the token, or cleared |
| the six universe-scope fields | nothing | two cleared, four kept; no clause in either relation (section 3) |
| `stream_memo`, `recording_deps` | `recording_deps = false` | memo cleared, recording disabled |
| `declsClosed` (`DeclsClosed s.t s.env`) | nothing (a refused mutual block can leave an installed member naming an uninstalled one) | restored from the saved mark (`MarkOK.declsClosed`) |

**Visibility after rollback.** A dependency walk marks a node before checking its literal names. A refusal can therefore leave a marked natural literal whose checks failed. `RepCachesFailed` makes no visibility claim for that memo. Session rollback recovers `LiteralAdmission` from the saved mark and uses the restored idle view (`NatLiteralVisibleOK.of_idle_literals`). For a module checkpoint, `MarkOKM.natLitVisible` records visibility in the saved view. `restorePackedCaches` transports it using the restored memo, term cells, name keys, declarations and view. When `clear_dependencies` disables recording and clears all marks, `NatLiteralVisibleOK.of_all_false` applies. The same argument covers saved marks whose memo pages are cleared by `clearMarkDeps`.

## 6. Model correspondence

`RepRows` ties `g.rows` to the input’s physical environment. Every row of `Model.allRows k.entries` has a denoting physical row, and every physical row denotes a model row. `DeclIdentityOK` relates declaration identities to their kinds and earlier theorem or opaque entries. `SafeBlockRefs` restricts the dependencies of safe formers and constructors. For every row in `logical k.entries` containing a string literal, `RepRows.strLitSafe` puts all ten support names in that same logical list. A failed input keeps the model-to-physical direction through `RepRowsForward`. A refusal can leave additional physical rows behind.

For the [shared inductive check](stateful-layer-m3-inductive.md#18-the-checked-block-without-the-idle-views), pass the two directions of row correspondence separately. The session supplies forward witnesses for `allRows` and uses `RepRows.safeBlockRefs` to prove `SafeRowRefs` for the nested route. A module supplies forward witnesses for `effectiveRows` and restricts the backward direction to safe rows using `KM.inv_effectiveRows_safe_eq`. Its [prefix argument](stateful-layer-m6.md#checking-an-inductive-declaration-in-a-view) supplies `SafeRowRefs` even with deferred work in the queue. On acceptance extend the session’s physical `SafeBlockRefs` as well. This requires projection owners as well as constant heads, since `MentionsName` includes the owner and `DExpr.constNames` descends only into the projection subject.

`RepMarksModel` equates the two stack lengths. Its cuts are bounded by the current entry count and are nonincreasing from the innermost mark out. At each cut, the saved input and rows satisfy `RepRows` for exactly the saved prefix. Every entry of that prefix was checked by the flush before the mark.

`RepJobsModel` pairs the physical queue with `deferredIndices k.entries` in order. Each unchecked entry has one row denoted by the job’s declaration and a matching body. The names its declaration mentions occur in earlier rows. Each successful resolution in the captured context denotes an earlier row at the exact text. For each `nm ∈ Model.fixedNames`, membership in `e.spelled` is equivalent to a captured spelling resolving to a handle denoting `nm`. Apply the support implications of §4 before appending the job. At flush, use the same prefix and captured slots even if later insertions have refreshed the input's context. [Queue correspondence](../../../kernel/verification/refinement/layered/Layered/Sim/RepModel.lean)
