# A Lean language server on leap

## Goals

1 (fast building and checking), 4 (developer tooling: "Bun, but for Lean").

## Sketch

Leap speaks Lean 4.35's Language Server Protocol (LSP) and RPC protocol the way stock `lake serve` and `lean --server` do, so the unmodified `vscode-lean4` extension (and any other Lean LSP client) works out of the box once a user switches a project's toolchain to leap. There is no custom VS Code extension. Projects that select the leap toolchain opt into leap downstream: the server reads and writes leap's content-addressed module artifacts (`.lake/leap/`, `$XDG_CACHE_HOME/leap/`), emits no `.olean` or `.ilean` files, and never mixes with stock build outputs.

Because leap builds all of Lean core (`Init`, `Std`, `Lean`, `Lake`) into its base dependency set and runs Lean code from IR and native code on `lean-rt`, the server splits cleanly: **native Rust** owns process management, JSON-RPC transport, workspace/dependency resolution, incremental parsing, command snapshots, and elaboration; **stock Lean code running on `lean-rt`** handles goal rendering, delaboration, hover formatting, go-to-definition resolution, interactive diagnostics, widgets, and RPC dispatch over leap's stock-shaped `InfoTree`s and `Environment`.

---

### 1. Protocol surface `vscode-lean4` actually uses

Checked against `vscode-lean4` (`vscode-lean4/src/leanclient.ts`, `infoview.ts`, `diagnostics.ts`, `utils/converters.ts`, `lean4-infoview/src/infoview/info.tsx`, `lean4-infoview-api/src/{lspTypes,rpcApi,rpcSessions}.ts`) and stock Lean v4.35.0 (`src/Lean/Server/ProtocolOverview.lean`, `Watchdog.lean`, `FileWorker.lean`, `FileWorker/RequestHandling.lean`, `FileWorker/WidgetRequests.lean`, `Data/Lsp/{Diagnostics,Extra}.lean`).

#### Transport, lifecycle, and capability negotiation

- **Framing**: JSON-RPC 2.0 over stdio with `Content-Length` headers.
- **`initialize` / `initialized` / `shutdown` / `exit` / `$/cancelRequest`**:
  - `vscode-lean4` sends `initializationOptions: { hasWidgets: true, logCfg? }` and custom client capabilities `capabilities.lean: { incrementalDiagnosticSupport: true, silentDiagnosticSupport: true, rpcWireFormat: "v1" }`.
  - `InitializeParams.rootUri` is ignored; the server uses its process working directory (note `vscode-lean4` passes the folder path or `"untitled"` as a trailing CLI argument for `ps aux` visibility).
  - `InitializeResult.serverInfo` must report a semver `version >= 0.2.0` (stock sends `{ name: "Lean 4 Server", version: "0.3.0" }`). Below `0.2.0`, `vscode-lean4` enables legacy stale-dependency string scraping on diagnostics.
  - `InitializeResult.capabilities` advertises:
    - `textDocumentSync`: `{ openClose: true, change: 2 (Incremental), save: { includeText: true } }`
    - `hoverProvider: true`, `definitionProvider: true`, `declarationProvider: true`, `typeDefinitionProvider: true` (from M2)
    - `colorProvider: {}` (with an empty `textDocument/documentColor` handler returning `[]`, which stock defines solely to suppress VS Code's built-in CSS color picker on Lean files)
    - `experimental.rpcProvider`: `{ rpcWireFormat: "v1", highlightMatchesProvider: {} }` (from M2)
  - Other LSP features (`completion`, `foldingRange`, `documentSymbol`, `documentHighlight`, `semanticTokens`, `inlayHint`, `codeAction`, `signatureHelp`, `references`, `callHierarchy`, `rename`, `workspace/symbol`, `experimental.moduleHierarchyProvider`) are omitted from `InitializeResult.capabilities` until implemented; `vscode-lean4` respects server capabilities and does not send requests for unadvertised providers.
  - After `initialized`, the server may send `client/registerCapability` for `workspace/didChangeWatchedFiles` (`**/*.lean`) to detect modified dependencies on disk.

#### Document synchronization

- **`textDocument/didOpen`**: Extended with `dependencyBuildMode?: "always" | "once" | "never"`. Normal file opens send `"never"` (or `"always"` when the user enables `lean4.automaticallyBuildDependencies`). VS Code's "Restart File" command sends `didClose` immediately followed by `didOpen` with `dependencyBuildMode: "once"`. Note `vscode-lean4` may send transient `didOpen`+`didClose` pairs for invisible files during Ctrl+hover.
- **`textDocument/didChange`**: Incremental UTF-16 `range` edits (or full-text replacement), with CRLF normalized to LF (`FileMap` semantics). Edits cancel in-flight requests on superseded content and restart elaboration from the earliest invalidated command.
- **`textDocument/didClose`** and **`textDocument/didSave`**: Close tears down the file worker (and invalidates its RPC sessions); save updates saved state / triggers dependency staleness checks for importers.

#### Diagnostics and progress

- **`textDocument/publishDiagnostics`**:
  - Extended `PublishDiagnosticsParams.isIncremental?: bool`: when the client advertises `incrementalDiagnosticSupport: true`, `isIncremental: true` appends new diagnostics for the same version instead of replacing the list; the first batch of a new document version (and any sticky-diagnostic update) sends `isIncremental: false`.
  - Extended `Diagnostic` fields:
    - `fullRange?: Range` — unclipped semantic range; the infoview filters cursor diagnostics against `fullRange ?? range` even if the squiggly `range` is truncated.
    - `isSilent?: bool` — when `true`, `vscode-lean4` omits the diagnostic from editor squigglies and "All Messages", while still showing it under cursor "Messages".
    - `leanTags?: (1 | 2)[]` — `1 = UnsolvedGoals` (`Tactic.unsolvedGoals`), `2 = GoalsAccomplished` (`goalsAccomplished`).
  - Empty diagnostic messages must be avoided (stock/converters substitute `" "` for empty strings).
- **`$/lean/fileProgress`**:
  - `LeanFileProgressParams { textDocument: { uri, version }, processing: [{ range, kind }] }` where `kind` is `1` (`Processing`) or `2` (`FatalError`).
  - Emitted incrementally as commands finish; `processing: []` signals completion. `vscode-lean4` uses this for editor gutter progress bars (`taskgutter.ts`) and infoview updating indicators (`useIsProcessingAt`).
- **`textDocument/waitForDiagnostics`**:
  - `{ uri, version } → {}`. Blocks until the server has received `doc.version >= version` and finished both elaboration and diagnostic publication for that version. Not called by VS Code itself, but essential for deterministic LSP tests and external tools.

#### Goals, hover, and go-to-definition

- **`$/lean/plainGoal`** and **`$/lean/plainTermGoal`**:
  - `TextDocumentPositionParams → Option PlainGoal { rendered, goals }` and `Option PlainTermGoal { goal, range }`.
  - Notably, `vscode-lean4`'s infoview does **not** call these; it uses the interactive RPC methods below. They are used by non-infoview editors (Emacs, Neovim) and interactive tests. In stock Lean (`FileWorker/RequestHandling.lean`), `handlePlainGoal` and `handlePlainTermGoal` are thin wrappers calling `.pretty` on `getInteractiveGoals` and `getInteractiveTermGoal`.
- **`textDocument/hover`**: `HoverParams → Option Hover` (Markdown contents with example-block rewriting + optional UTF-16 range). Checks parser docstrings and `InfoTree.hoverableInfoAtM?` → `Info.fmtHover?`.
- **`textDocument/definition`**, **`textDocument/declaration`**, **`textDocument/typeDefinition`**: `TextDocumentPositionParams → Array LocationLink`. All three share `handleDefinition (kind : GoToKind)`.

#### Infoview and widget RPC (`$/lean/rpc/*`)

The VS Code infoview is driven almost entirely by Lean's RPC layer (`lean4-infoview/src/infoview/info.tsx`):

- **Session management**:
  - `$/lean/rpc/connect` `{ uri } → { sessionId }`: creates a per-worker session with a random `UInt64` ID. **Wire detail**: Lean's `ToJson UInt64` / `ToJson USize` (`bignumToJson`) encodes 64-bit integers as JSON **strings** (for JS 53-bit safety), and `vscode-lean4`'s `rpcSessions.ts` checks `typeof o.__rpcref === 'string'`. Both `sessionId` and `v1` opaque object pointers (`{"__rpcref": "<decimal>"}`) must serialize as JSON strings.
  - `$/lean/rpc/keepAlive` `{ uri, sessionId }` (notification every 10 s; server drops sessions idle for 30 s).
  - `$/lean/rpc/release` `{ uri, sessionId, refs }` (batched client `FinalizationRegistry` GC; server decrements refcounts in `RpcObjectStore` and frees at 0).
  - `$/lean/rpc/call` `{ textDocument, position, sessionId, method, params } → Json`: dispatches a builtin RPC method or a user `@[server_rpc_method]` visible in the snapshot environment at `position`.
- **Error codes `vscode-lean4` branches on**:
  - `-32801` (`ContentModified`): document changed while request was in flight; infoview automatically retries.
  - `-32800` (`RequestCancelled`): request cancelled via `$/cancelRequest`.
  - `-32900` (`RpcNeedsReconnect`): stale/expired session ID; infoview reconnects and retries.
  - `-32901` (`WorkerExited`) / `-32902` (`WorkerCrashed`): infoview caches the failure until the next `didChange`.
  - `-32601` (`MethodNotFound`): tolerated gracefully by `Widget_getWidgets` (allows M2 to ship before M3 widgets).
- **Builtin RPC procedures called by `lean4-infoview`**:
  1. `Lean.Widget.getInteractiveGoals` (`PlainGoalParams → Option InteractiveGoals`) — tactic goals with tagged subexpressions and goal diffs.
  2. `Lean.Widget.getInteractiveTermGoal` (`PlainTermGoalParams → Option InteractiveTermGoal`) — expected type at cursor.
  3. `Lean.Widget.getInteractiveDiagnostics` (`{ lineRange? } → Array InteractiveDiagnostic`) — rich messages at cursor (falls back to plain LSP diagnostics if empty).
  4. `Lean.Widget.InteractiveDiagnostics.infoToInteractive` (`WithRpcRef InfoWithCtx → InfoPopup`) — subexpression hover popups inside the infoview.
  5. `Lean.Widget.getGoToLocation` (`{ kind, info: WithRpcRef InfoWithCtx } → Array LocationLink`) — Ctrl+click / go-to-definition from inside the infoview.
  6. `Lean.Widget.lazyTraceChildrenToInteractive` (`WithRpcRef LazyTraceChildren → Array InteractiveMessage`) — unfolding trace nodes.
  7. `Lean.Widget.highlightMatches` (`{ query, msg } → HighlightedInteractiveMessage`) — trace search in the infoview.
  8. `Lean.Widget.getWidgets` (`Position → GetWidgetsResponse`) — panel widgets active at cursor.
  9. `Lean.Widget.getWidgetSource` (`{ pos, hash } → WidgetSource`) — JS ESModule source for a widget by `javascriptHash`.
  10. `Lean.Widget.InteractiveDiagnostics.msgToInteractive` (`{ msg, indent } → InteractiveMessage`) — used by widgets converting `MessageData`.
- **Custom RPC procedures**: any constant tagged `@[server_rpc_method]` (stored in `userRpcProcedures` env extension) is evaluated via `evalConstCheck` in the snapshot environment at `position`.

---

### 2. Incremental re-elaboration in a leap file worker

#### Process architecture: coordinator + per-file workers

Like stock Lean, the server uses a lightweight **coordinator** (watchdog) process speaking LSP on stdio and one **file worker** process per open `.lean` file:

- **Fault isolation**: user metaprograms, `#eval`, runaway tactics, or stack overflows in one open file cannot take down other open files or the LSP connection.
- **Clean reclamation on import changes**: `lean-rt` compacted regions, persistent term stores, and loaded dependency images are freed cleanly by terminating and respawning the worker when a file's imports change or the user triggers "Restart File".
- **Fast startup**: unlike stock (which invokes `lake setup-file` per worker and maps `.olean`s), leap's coordinator resolves workspace configuration via its cached `LakeOptions` plan (`elab/src/build/plan_cache.rs`), builds any missing/stale workspace dependencies into `$XDG_CACHE_HOME/leap/artifacts/` and `.lake/leap/set`, and hands the worker a `DependencySet` directory plus module settings. The worker maps the dependency set's cached snapshot and kernel image (`elab/src/build/cache.rs`, `ideas/leap-build.md`) directly.

#### Header and import reuse

On every `textDocument/didChange`:

1. Apply incremental UTF-16 edits to the worker's `FileMap` (CRLF→LF normalized) and compute `firstDiffPos` (first differing UTF-8 byte offset between the old and new source).
2. **Fast path**: if the header parsed cleanly in the previous version and `firstDiffPos` lies strictly after the end of the second command following the header (stock's "go up two commands" rule from `Lean/Language/Lean.lean`, Note [Incremental Parsing], which accounts for backtracking across docstrings and adjacent token merges such as deleting whitespace between `private` and `def`), reuse the header and imported environment immediately without reparsing the header.
3. **Semi-fast path**: otherwise reparse the header (`parse::module::File::header`). If the parsed header syntax matches the previous header modulo trailing whitespace (`unsetTrailing`), update only the leading/trailing `FileMap` and parser start offset and keep the imported environment, `Info::module_view`, `Parsers` imported tables, `Kernel` imported state, and `lean-rt` runtime (with imported module initializers already executed).
4. **Header changed**: if imports or the `module` flag changed, notify the coordinator to rebuild/resolve dependencies (if `dependencyBuildMode` allows or cache hits) and respawn the worker on the new `DependencySet`.

#### Per-command snapshots

After the header, commands are parsed and elaborated sequentially (`for k in 0..`, as in `elab/src/build/driver.rs`), keeping a vector of `CommandSnapshot`s for the current version:

```text
CommandSnapshot[k]:
  stx: Syntax                 // command syntax (with byte span [start, end))
  parser_end: parse::Mark     // position, recovering, has_leading after command k
  parser_state: FrontendSaved // parser scope stack + file-local parser entries
  elab_checkpoint: CmdSaved   // full Elab + Meta + lean-rt Environment checkpoint
  info_trees: Vec<LeanTree>   // frozen stock-shaped Lean InfoTrees for command k
  messages: Vec<CachedDiag>   // Lean.Message + cached InteractiveDiagnostic (preserves UI identity)
  lint_commands: usize        // prefix length of frontendLintCommands
```

On an edit at `firstDiffPos`:

1. Find the largest command index `keep` whose end lies before `firstDiffPos`, then back up two commands (`keep = keep.saturating_sub(2)`) per stock's incremental-parsing rule (and verify syntactic equality of the reparsed boundary command before discarding).
2. Rewind the worker state to `CommandSnapshot[keep]`:
   - Keep `CommandSnapshot[0..=keep]` verbatim — including their frozen `InfoTree`s and cached `InteractiveDiagnostic` objects so reusing snapshots preserves client-side RPC object identity (preventing trace trees in the infoview from collapsing on unrelated edits below).
   - Restore `Frontend` parser state, `Elab` scopes/tables, `Meta` environment (`restore_environment`), `lean-rt` environment epoch (`restore_environment`), and kernel state.
3. Re-parse and re-elaborate commands `keep + 1 ..` against the new `FileMap`, streaming `publishDiagnostics` (`isIncremental: true` after the initial prefix publish) and `$/lean/fileProgress` after each command.

#### What leap already provides

- **Stock-shaped `InfoTree`s**: `elab/src/elab/info_tree.rs` already records `Term`, `PartialTerm`, `Command`, `Tactic` (capturing `before`/`after` `TacticState` projections), `MacroExpansion`, `Field`, `FieldRedecl`, `FVarAlias`, `Body`, `AsyncBody`, `ErrorName`, and all five `CompletionInfo` variants; grafts Lean-recorded trees (`Tree::Lean`); substitutes `InfoAssignment` holes; and converts them in `elab/src/elab/lean_meta/info.rs` into real stock `Lean.Elab.InfoTree` objects with materialized terms/local contexts/metavariable contexts (`FrozenContexts`). Mathlib's linters already read these trees via `Leap.runFrontendLinters`.
- **Declaration ranges and docstrings**: `declRangeExt` is already recorded (`Record::DeclRanges`), exported in module artifacts, and synced into `lean-rt`. `Elab::add_doc_comment` already populates `Lean.docStringExt` via `Leap.markdownDocCommand` / `Leap.versoDocCommand`, and its entries persist in the artifact's `Entries` compacted region.
- **Structured diagnostics**: `elab/src/elab/log.rs` and `elab/src/elab/lean_meta/messages.rs` already track severity, start/end positions, error names, `silent` flags, and retain `Option<LeanMessage>` (full `Lean.Message` with `MessageData` + contexts).
- **Environment and parser checkpoint primitives**:
  - `Meta::environment_checkpoint` / `restore_environment` (`elab/src/meta/realize.rs`) snapshots `Env` revision, `Info`, `Modules`, `inst_trie`, `wf`/`structural`, caches, overlays, and pending kernel declarations.
  - `lean_meta::environment_checkpoint` / `restore_environment` with `EpochTree` (`elab/src/elab/lean_meta/env/epochs.rs`) gives O(log n) branching environment epochs in `lean-rt`.
  - `parse::module::Frontend` (`elab/src/parse/module.rs`) already exposes `File::mark`/`rewind` and `Frontend::Saved` over persistent `Rc<Scope>` stacks.
  - `build/driver.rs` already elaborates command-by-command with `withLoggingExceptions` error recovery (continuing past failed commands) and per-command frontend linting.

#### What is missing

1. **Command-boundary snapshot and full rollback**: `Elab::save_env` / `restore_env` (`elab/src/elab/app.rs`) currently targets intra-declaration backtracking (tactics, `withoutModifyingEnv`). Cross-command rollback must additionally save/restore:
   - `Elab::scopes` and `Elab::scope` (`namespace`, `section`, `open`, `variable`, `universe`, `set_option`).
   - `Frontend` parser scopes, `Parsers` file-local dynamic parser registrations, and `parser_entries`.
   - Module-level accumulators on `Elab`: `module_records`, `consts`, `decl_refs`, `suppressed_decls`, `refused_consts`, `declaration_options`, `rec_eqn_infos`, `pf_eqn_infos`, `fun_ind_infos`, `height_overrides`, `deprecated_syntax`, `module_macros`, `macro_seq`, `extern_decls`, `marked_meta`, and `LeapMeta`'s `frontendLintCommands` ref.
2. **Kernel rollback across commands**: `kernel::worker::Kernel` currently supports `retract` of unsubmitted pending declarations and `rollback_module` of the whole module, whereas `build/driver.rs` submits declaration batches after each command. Two clean options:
   - **Option A (no kernel change needed for M1)**: in the file worker, check each command's declarations asynchronously; on edit rollback to command `keep`, issue `rollback_module` and re-submit only the lightweight committed prefix `0..=keep` (or defer kernel checking of unmodified prefix declarations whose hashes already passed).
   - **Option B (command checkpoints in `leap-kernel`)**: add per-command rollback checkpoints inside `leap-kernel`'s uncommitted module staging (requires kernel-proof coordinator approval under `kernel/AGENTS.md`). Option A unblocks M1 immediately without touching `kernel/`.
3. **Retaining per-command `InfoTree`s and `Lean.Message`s**: `build/driver.rs` currently keeps `info_readers > 0` only during each command, runs linters, and discards `info.trees` and `LeanMessage`s (flattening to `ModuleMessages` text lines) at `leave_top_level_command`. The file worker must keep frozen `InfoTree`s and `Lean.Message`s attached to each `CommandSnapshot`, and ensure native-only errors (parse errors, kernel refusals, native elaborator errors) also materialize a `Lean.Message` carrying `fullRange`, `isSilent`, and `leanTags` (`Tactic.unsolvedGoals`, `goalsAccomplished`).
4. **InfoTree gaps for interactive queries**:
   - Emit header `CommandInfo` nodes for `import` statements (needed by `GoTo.locationLinksFromImport`; `driver.rs` currently parses the header outside `elab_command` and does not emit header `InfoTree`s).
   - Verify `OptionInfo` (for hover on `set_option` names) and preserve `UserWidgetInfo` / `CustomInfo` carrying `Dynamic` closures (`WidgetInstance.props`) through `freeze_info_trees`.
   - Audit `TacticInfo` (`mctxBefore`, `mctxAfter`, `goalsBefore`, `goalsAfter`) and `TermInfo` (`expectedType?`, `isBinder`) on tactic blocks and binders against stock's `InfoTree.goalsAt?` and `termGoalAt?`.
5. **UTF-16 position mapping**: `elab/src/elab/log.rs` currently stores 1-based lines and UTF-8 columns; LSP requires 0-based lines and UTF-16 code-unit columns (critical for Unicode-heavy Lean files). The file worker must maintain a UTF-16-aware `FileMap` matching `Lean.FileMap.utf8PosToLspPos` / `lspPosToUtf8Pos`.
6. **Cooperative cancellation and request concurrency**: `build/driver.rs` runs synchronously to EOF. The file worker needs a non-blocking message loop that accepts `didChange`, `$/cancelRequest`, and LSP/RPC requests while elaborating:
   - Poll an atomic cancellation flag between commands and inside elaboration/tactic interrupt points (`Ex::Internal` interrupt) so edits abort stale elaboration promptly.
   - Because `lean-rt` (`Rt<MetaHost<C>>`) cannot be mutably aliased while elaboration runs, M1–M2 services queued read requests cooperatively between commands (yielding after every command or interrupt). For responsiveness during very slow tactics, a follow-up can run read-only request handlers in a secondary `Rt` sharing the immutable loaded images and reading frozen `InfoTree`s / committed `Env` epochs.

---

### 3. Native Rust vs stock Lean code on `lean-rt`

| Component | Implementation | Why |
| --- | --- | --- |
| Watchdog / coordinator (`initialize`, routing, worker supervision, file watchers) | **Native Rust** | Process management, stdio JSON-RPC framing, zero-overhead routing, no `.olean`/`.ilean` assumptions. |
| Workspace plan & dependency builds (replacing `lake setup-file`) | **Native Rust + `LakeOptions` on `lean-rt`** | Reuses leap's existing `LakeOptions` resolver, `build::plan_cache`, user artifact cache, and `DependencySet` snapshot cache. |
| File worker loop, UTF-16 `FileMap`, incremental edits, header reuse, `CommandSnapshot` store, cancellation, `fileProgress`, `publishDiagnostics`, `waitForDiagnostics` | **Native Rust** | Directly drives leap's Rust `Frontend` parser, `Elab`, `Meta`, and `Kernel`, and avoids replicating stock's `Language.Lean` promise/task machinery. |
| Module ↔ source URI mapping (`documentUriFromModule?`) | **Native Rust hook / `LEAN_SRC_PATH`** | Stock searches `.olean` paths; leap supplies exact module→file paths from the workspace `Plan` plus toolchain `src/lean/`. |
| RPC transport (`connect`, `keepAlive`, `release`, `call` routing & session expiry) | **Native Rust shell + stock `RpcObjectStore` on `lean-rt`** | Rust handles timeouts and routing; `RpcObjectStore` lives in `lean-rt` so `Dynamic`, `WithRpcRef`, and `RpcEncodable` work unchanged. |
| Goal rendering & diffing (`getInteractiveGoals`, `getInteractiveTermGoal`, `plainGoal`, `plainTermGoal`, `ppExprTagged`, `diffInteractiveGoals`) | **Stock Lean on `lean-rt`** | Depends deeply on Lean's delaborator, `@[delab]` / `@[app_unexpander]` / Mathlib notations, and `MetaM` pretty-printing. Already in leap's base dependency set. |
| Hover & Go-to-definition (`handleHover`, `handleDefinition`, `GoTo.locationLinksOfInfo`, `infoToInteractive`, `getGoToLocation`) | **Stock Lean on `lean-rt`** | Operates directly on `Syntax`, frozen `InfoTree`, `Environment`, `declRangeExt`, and `docStringExt`. |
| Interactive diagnostics & trace explorer (`msgToInteractive`, `lazyTraceChildrenToInteractive`, `highlightMatches`) | **Stock Lean on `lean-rt`** | Directly formats `Lean.MessageData` with lazy trace trees and tagged expressions. |
| Widgets & custom user RPC (`getWidgets`, `getWidgetSource`, `evalModule`, `evalWidgetInstance`, `@[server_rpc_method]`, `evalRpcProcedure`) | **Stock Lean on `lean-rt`** | Arbitrary user/ProofWidgets4 Lean code evaluated via `evalConstCheck` / `evalExpr'` on `lean-rt`. |

**Bridge design (`LeapServer.lean` in `elab/lean-meta`)**: rather than running stock's `Watchdog.lean` or `FileWorker.lean`, a small Lean adapter module built over leap's base dependency set constructs a `Lean.Server.RequestContext` (`EditableDocument` facade backed by leap's `CommandSnapshot` array, `rpcSessions`, `initParams`, `cancelTk`) and invokes stock's existing handlers (`FileWorker.handleHover`, `FileWorker.handleDefinition`, `FileWorker.getInteractiveGoals`, `FileWorker.getInteractiveTermGoal`, `FileWorker.handlePlainGoal`, `FileWorker.handlePlainTermGoal`, `Server.handleRpcCall`, `Widget.msgToInteractive`).

**`lean-rt` readiness**: `lean-rt` already implements `IO.getRandomBytes`, `IO.monoMsNow`, `IO.Ref`, `Thunk`, `Std.Mutex`, `IO.Promise`, and `lean_eval_const` (`evalConstCore`, which dynamically loads IR from `env`). Server startup additionally runs the `builtin_initialize` blocks of `Lean.Server.FileWorker.WidgetRequests`, `Lean.Server.Rpc.RequestHandling`, and `Lean.Widget.UserWidget` so `builtinRpcProcedures` and `builtinModulesRef` are populated.

---

### 4. Toolchain switching for users (`elan` custom toolchain)

Users switch a project to leap through `elan`, requiring zero changes to `vscode-lean4`:

```bash
elan toolchain link leap /path/to/leap-toolchain
# per project:
echo leap > lean-toolchain        # or: elan override set leap
```

In `vscode-lean4` (`utils/elan.ts`, `utils/leanCmdRunner.ts`), `elan dump-state --no-net` classifies a linked toolchain as `{ kind: "Local", toolchain: "leap" }`, so the extension skips remote download/update prompts and runs the toolchain's `lake` and `lean` binaries directly.

#### Toolchain directory layout

```text
<leap-toolchain>/
  bin/
    lean         -> leap-elab   (dispatched by argv[0] == "lean")
    lake         -> leap-elab   (dispatched by argv[0] == "lake")
    leap         -> leap-elab   (dispatched by argv[0] == "leap")
    leap-launch                 (executable launcher)
  src/lean/                     (Lean 4.35.0 Init/Std/Lean/Lake sources for go-to-definition)
  share/leap/base/              (leap-built base DependencySet: Init, Std, Lean, Lake, LeapMeta)
```

#### Entry points `vscode-lean4` invokes

1. **Server launch** (`vscode-lean4/src/leanclient.ts` & `utils/projectInfo.ts`):
   - When `lakefile.lean` or `lakefile.toml` exists: `lake serve -- <cwd> [extraArgs...]`
   - Otherwise (standalone or untitled file): `lean --server <cwd|untitled> [extraArgs...]`
   - Both enter leap's LSP coordinator. Under `lake serve`, the coordinator loads the Lake workspace plan (`LakeOptions`) in `<cwd>`; under `lean --server`, it runs standalone against the base dependency set (with optional `LEAN_SRC_PATH` / workspace discovery).
2. **Startup health checks** (`vscode-lean4/src/diagnostics/setupDiagnoser.ts`):
   - `lean --version`: must match `/version ([^,\s]+)/` (e.g. `Lean (version 4.35.0-leap, ...)`).
   - `lake --version`: must exit 0 and print a Lake version banner.
3. **Project operations** (`vscode-lean4/src/utils/lake.ts`, `projectoperations.ts`):
   - `lake build`, `lake exe`, `lake lean`: already implemented in `elab/src/cli.rs` (wired under `argv[0] == "lake"` as well as `"leap"`).
   - `lake clean`: removes `.lake/leap/` (and `.lake/build/` if present).
   - `lake resolve-deps` / `lake update` / `lake query :deps --json`: delegated to Lake's own Lean code via `LakeOptions` on `lean-rt`.
   - `lake exe cache` (Mathlib stock `.olean` cache): must exit nonzero when no leap cache executable exists, so `vscode-lean4`'s `isMathlibCacheGetAvailable` cleanly reports `CacheUnavailable` and never attempts to download stock `.olean`s.
4. **Standalone sysroot discovery**: `elab/src/cli.rs` currently resolves `toolchain_prefix()` via hardcoded `leanprover/lean4:v4.35.0` under `~/.elan/toolchains/`. For a custom `elan` leap toolchain, `leap-elab` resolves its sysroot relative to `std::env::current_exe()` (`../src/lean`, `../share/leap/base`, falling back to `$XDG_CACHE_HOME/leap/toolchains/`), so no stock toolchain needs to be installed alongside leap.

---

### 5. Test approach: differential scripted LSP sessions

A test runner spawns **both** stock (`lean --server` / `lake serve`) and leap (`<leap-toolchain>/bin/lean --server` / `lake serve`) against the same workspace and replays identical JSON-RPC scripts, comparing responses and notifications:

#### Harness and assertions

- **Scripted session driver**: sends `initialize` (with `vscode-lean4`'s exact `capabilities.lean` and `initializationOptions`), `initialized`, `didOpen`, `waitForDiagnostics`, query requests (`plainGoal`, `plainTermGoal`, `hover`, `definition`/`declaration`/`typeDefinition`, `rpc/connect` + `rpc/call` + `rpc/release`), incremental `didChange` edits (including UTF-16 multi-byte/surrogate positions, comment-only edits, body edits, header edits, parse-error introduction/recovery), `$/cancelRequest`, "Restart File" (`didClose` + `didOpen` with `dependencyBuildMode: "once"`), `shutdown`, `exit`.
- **Normalization & comparison**:
  - **Diagnostics**: compare UTF-16 `range`, `fullRange`, `severity`, `isSilent`, `leanTags`, and normalized message text (stripping `_uniq.*` mvar numbers and normalizing absolute `file://` URIs, as stock's `tests/server_interactive/run_test.sh` does).
  - **Progress**: verify `$/lean/fileProgress` reports valid UTF-16 ranges during processing, terminates with `processing: []` before `waitForDiagnostics` returns, and emits `kind: 2` (`FatalError`) on broken headers.
  - **Goals, hover, definition**: compare `PlainGoal`/`PlainTermGoal`, `InteractiveGoals` (hypothesis names/types, goal types, diff status), hover Markdown + range, and `LocationLink` target URIs/ranges.
  - **RPC & widgets**: compare JSON payloads modulo alpha-renaming of opaque `{"__rpcref": "..."}` handles and `sessionId`s; verify `rpc/release` frees references and expired/invalid sessions return `-32900` (`RpcNeedsReconnect`).
  - **Incrementality check**: instrument the leap file worker (debug counter/log) to assert that editing command `k` re-elaborates zero commands `< k - 2` and performs zero header/import reloads.

#### Test corpora

1. **Focused differential suite** (in-repo, fast, run on every server change): synthetic files covering diagnostics, incremental edits, Unicode/UTF-16 offsets, multi-file workspace imports, broken headers, cancellation, and Restart File.
2. **Stock Lean's interactive test suite**: `tests/server/` and `tests/server_interactive/` from Lean v4.35.0 (`interactiveDiagnostics`, `interactiveGoalPopups`, `interactiveTermGoals`, `interactiveGoalGoToLoc`, `interactiveTraces`, widgets, RPC, hover, definition), run through the differential runner against both stock and leap.
3. **Real-world smoke & latency benchmark**: scripted open + edit + goal/hover sessions on real Mathlib, CompPoly, CompStark, and Aeneas modules, comparing first-diagnostic latency, incremental edit latency, and peak RSS against stock.

---

### 6. Milestones

#### M1 — Diagnostics, progress, incremental worker, and toolchain entry points

- **Delivers**:
  - `elan` custom toolchain wiring (`lean --server`, `lean --version`, `lake serve`, `lake --version`, `lake build`/`clean`/`exe`/`resolve-deps`).
  - Watchdog + per-file worker lifecycle (`initialize`, `initialized`, `shutdown`, `exit`, `didOpen`/`didChange`/`didClose`/`didSave`, `$/cancelRequest`, `textDocument/documentColor` stub, `textDocument/waitForDiagnostics`).
  - Streaming `textDocument/publishDiagnostics` (`isIncremental`, `fullRange`, `isSilent`, `leanTags`, UTF-16 ranges) and `$/lean/fileProgress`.
  - Header/import reuse and per-command snapshots on edits.
  - Differential LSP test harness comparing M1 sessions against stock.
  - Unmodified `vscode-lean4` shows live diagnostics, progress bars, and error messages on a leap-toolchain project.
- **Blocked by**:
  1. Full command-boundary `CommandSnapshot` save/restore for `Elab`, `Frontend`/`Parsers`, and `LeapMeta` state (extending `Elab::save_env`).
  2. Per-command kernel checking / rollback strategy (Option A: `rollback_module` + prefix replay, avoiding `kernel/` changes; or Option B: command checkpoints in `leap-kernel`, gated by the kernel-proof coordinator).
  3. Materializing `Lean.Message` (with UTF-16 `FileMap`, `fullRange`, `isSilent`, `leanTags`) for all native elaborator errors, parse errors, and kernel refusals.
  4. Cooperative cancellation in the elaborator loop on `didChange` / `$/cancelRequest`.
  5. Sysroot-relative toolchain and base-set discovery in `elab/src/cli.rs` (removing the hardcoded stock toolchain path).

#### M2 — Goals, hover, and go-to-definition in the infoview

- **Delivers**:
  - RPC session layer (`$/lean/rpc/connect`, `keepAlive`, `release`, `call`) with `v1` wire format (`__rpcref` strings) and `RpcObjectStore` on `lean-rt`.
  - Builtin infoview RPC handlers via stock Lean on `lean-rt`: `getInteractiveGoals`, `getInteractiveTermGoal`, `getInteractiveDiagnostics`, `infoToInteractive`, `getGoToLocation`, `lazyTraceChildrenToInteractive`, `highlightMatches`.
  - `$/lean/plainGoal` and `$/lean/plainTermGoal`.
  - `textDocument/hover` and `textDocument/definition` / `declaration` / `typeDefinition`.
  - Unmodified `vscode-lean4` infoview displays live interactive tactic goals with diffs, expected types, hoverable subexpressions, expandable traces, and go-to-definition across workspace modules and Lean core.
- **Blocked by**:
  1. Retaining frozen `InfoTree`s and `Lean.Message`s (plus cached `InteractiveDiagnostic`s for UI identity) per `CommandSnapshot`.
  2. Filling `InfoTree` gaps: header `CommandInfo` for `import`s, `OptionInfo`, and auditing `TacticInfo` / `TermInfo` fidelity against stock's `goalsAt?` / `termGoalAt?` / `hoverableInfoAtM?`.
  3. `LeapServer.lean` adapter building `RequestContext` / `EditableDocument` over leap snapshots and running `Lean.Server.*` / `Lean.Widget.*` builtin initializers in `lean-rt`.
  4. Source URI resolution (`documentUriFromModule?` / `getSrcSearchPath`) from leap's workspace `Plan` and toolchain `src/lean/`, plus verifying `docStringExt` loading from artifacts.
  5. Cooperative request servicing between commands so infoview queries don't starve behind elaboration.

#### M3 — Widgets, custom user RPC, and workspace dependency refresh

- **Delivers**:
  - `Lean.Widget.getWidgets`, `Lean.Widget.getWidgetSource`, `Lean.Widget.InteractiveDiagnostics.msgToInteractive`.
  - `@[widget_module]`, `@[builtin_widget_module]`, `savePanelWidgetInfo` (`UserWidgetInfo`), `show_panel_widgets` (`panelWidgetsExt`).
  - User `@[server_rpc_method]` dispatch (`userRpcProcedures` + `evalRpcProcedure`) for Mathlib/ProofWidgets4 interactive widgets and tactic code-action widgets.
  - File-watcher stale-dependency diagnostics and "Restart File" (`dependencyBuildMode: "once"`) rebuilding modified workspace dependencies incrementally via leap's artifact cache.
- **Blocked by**:
  1. Preserving `UserWidgetInfo` and arbitrary `CustomInfo` (`Dynamic` values, `WidgetInstance.props` closures) through `info_tree.rs` and `freeze_info_trees`.
  2. In-file `compileDecl` + `evalConstCheck` / `evalExpr'` in `lean-rt` for `@[server_rpc_method]` and `@[widget_module]` defined in the active document (not just imported artifacts).
  3. Handling `include_str` / asset paths and incremental workspace dependency rebuilds on `didOpen` (`dependencyBuildMode: "once"` / `"always"`).

#### Post-M3 (standard LSP features)

Once M1–M3 are solid, additional `vscode-lean4` features can be turned on incrementally by implementing their handlers (mostly stock Lean code on `lean-rt`) and advertising their capabilities: `textDocument/completion` + `completionItem/resolve` (leap already records all five `CompletionInfo` variants), `documentSymbol`, `foldingRange`, `signatureHelp`, `semanticTokens`, `inlayHint`, `codeAction`, and cross-file `references` / `rename` / `workspace/symbol` (using a leap-native reference index stored in module artifacts in place of `.ilean` files).

---

## Builds on

- [A Lean stack in Rust](rust-stack.md)
- [Native module artifacts](module-artifacts.md)
- [`leap build`: building Lake projects on the stack](leap-build.md)
- [Info's imported view and the module's overlay](info-view-overlays.md)
- [Memory architecture](memory-architecture.md)

## Open questions

- **Kernel rollback vs prefix replay on edits**: how fast is `rollback_module` + re-checking the prefix `0..=keep` vs adding command-level checkpoints to `leap-kernel`? Experiment: measure prefix re-check cost on a 1,000-line Mathlib file edited near the end; if >20 ms, propose command-level checkpoints to the kernel-proof coordinator.
- **Concurrent queries during slow tactics**: does yielding to queued requests between commands feel snappy enough in M2, or do slow tactics (e.g., long `simp`/`grind` calls) require a read-only query `Rt` sharing immutable `Env` epochs so earlier-command hover/goals return immediately? Experiment: measure query latency while a 2-second tactic elaborates on a later command.
- **Memory footprint of retained snapshots**: holding frozen `InfoTree`s and `CommandSnapshot`s for every command in a 4,000-line Mathlib file could grow peak RSS. Experiment: measure per-command snapshot RSS on large Mathlib files against stock's file worker; evaluate keeping only lightweight `InfoTree`s on disk/unfrozen or pruning intermediate tactic snapshots if needed.
- **Tactic-level incrementality**: stock supports incremental reuse *within* a `by` tactic block via `SnapshotBundle` promises. Is command-level reuse fast enough given leap's native elaborator speed, or do very long tactic proofs still need intra-command tactic snapshots? Experiment: benchmark edit latency inside the longest Mathlib tactic proofs once M1 lands.
