# `leap-kernel` Rust API and crate layout

Reference for the Rust library interface, binary snapshot format, transaction semantics, and import roots summarized in [README.md](README.md).

## Crate layout (`src/`)

| Module | Role |
| --- | --- |
| `parse.rs`, `ingest.rs` | Public `Input` API, NDJSON export ingest, and record decoding |
| `arena.rs`, `term.rs`, `scope_*.rs` | Term and universe handle storage (`Name`, `Expr`, `Level`, `Node`, `Univ`) and scope checks |
| `nbe.rs` | Normalization-by-evaluation engine, hash-consed values, and memoized conversion |
| `inductive.rs`, `quotient.rs` | Mutual and nested inductive block validation, recursor generation, and quotient primitives |
| `check.rs`, `parse/checkers.rs` | Declaration verification (`check.rs`), checking thread pool (`parse/checkers.rs`), and dispatch/settlement (`parse.rs`) |
| `snapshot.rs`, `storage.rs`, `storage/` | Bootstrap image serialization, memory mapping, and frozen bases (`storage::Base` and `storage::Map` in `storage.rs`) |

## Bootstrap images and frozen bases

The `leap_kernel::snapshot` module provides `write_bootstrap`, `load_bootstrap_mapped`, and `load_bootstrap_mapped_root` to persist and map a committed module-artifact replay, and `freeze` / `thaw` to share the same immutable base state in memory across sessions. `snapshot::path` keys base file names by the kernel build's ABI fingerprint.

The binary format contains fixed-width little-endian arrays, offset-based pools, a dense declaration index, and precomputed open-addressing tables using the kernel-defined `leap-splitmix32-v1` hash. Loading checks the header, section ranges, widths, counts, table capacities, and bootstrap replay registry, then reads aligned slices through safe `bytemuck` APIs over the caller's mapping on a little-endian host with no per-object decoding or rehashing at load time.

- **Storage boundary:** `storage::Base` and `storage::Map` form the storage boundary for translation and proofs. A base denotes an immutable sequence whose indexed references stay valid for its lifetime, and decoding a page preserves that sequence. Arenas append above the base, forks share it with independent mutable suffixes, and maps validate complete keys after probing while mutable entries and deletions shadow the base.
- **Lazy decoding and evaluation:** Pages decode on first access (names, declarations, and literal payloads). The evaluator borrows contiguous slices for ordinary frozen terms, arena lookup checks the ordinary vector and its private suffix directly (reaching packed records on a miss), and `Base::get_with_tail` indexes the concatenation of the frozen sequence and the supplied suffix, returning `None` outside its length.
- **Proof coverage:** The soundness proofs cover how the kernel uses storage and its snapshot load and write code under the documented file, mapping, host, and artifact-provenance rules (undisturbed staging files, byte-stable mapped backing, and matching bytes from an earlier successful write or commit; see [base assumptions](../lab/ideas/kernel-soundness/stateful-layer-premises.md)).

## Typed declarations

`parse::Input::declare(declaration::Declaration)` accepts kernel handles without export indices or JSON:

- **Handles and terms:** Names are interned through `input.str_name` and `num_name` (anonymous name is `0`), and terms and universes through `input.node` and `input.level` (zero universe is `0`). `term::{Name, Expr, Level, Node, Univ}` describe these handles and nodes. Every handle embedded in a node or declaration belongs to that input and must remain stored while referenced. Binders use de Bruijn indices, and binder names and elaborator metadata do not affect kernel expressions.
- **Declaration kinds:** `declaration::Signature` holds a name, distinct universe-parameter names, and a type. `Declaration` covers axioms, definitions with `env::Hints` and `declaration::Safety`, theorems, opaque constants, inductive blocks (`InductiveBlock`), `Declaration::MutualDefinitions`, and the four `QuotientKind` primitives.
- **Inductive packages:** An `InductiveBlock` gives the common parameter count and its types with their constructors (mutual-name lists and constructor indices follow their order). The kernel validates the package via `inductive::add_typed` and retains all generated recursors (including nested recursors) and their terms; callers cannot submit arbitrary constructor or recursor declarations.
- **Queuing and settlement:** Ordinary safe declarations are queued through the same safety, dependency, scope, and typing checks as NDJSON declarations. Call `input.flush()` before accepting a declaration sequence to finish queued checks and report the first failing declaration in submission order.
- **Unsafe, partial, and error state:** Unsafe and partial declarations (plain and mutual) are installed after scope, closed-syntax, and universe-parameter checks without a typing job, and inductive and quotient validators are shared by both interfaces. Candidates enter the environment before checking, and an error can leave candidates and partial inductive packages installed, so roll back an active checkpoint or discard the input after an error. Typed declarations never rewind generated terms, so handles retained by them stay valid.

### Structured diagnostics

`error::KernelException` exposes structured failures with expression handles imported into the returning input. Failed evaluator calls unwind every binder and retain immutable value codes and binder contexts, with diagnostic readback running at the public checking boundary.

- **Source binder handles:** Each local context entry carries `binder: Option<Expr>` (the source Π/λ/let node for a source opening, or `None` for an internal local), and `LetTypeMismatch` carries the source let node as `binder`, while kernel syntax stays nameless.
- **Provisional constants:** `Error::provisional_constants()` returns provisionally installed `Signature { name, params, ty }` entries in installation order (including nested auxiliaries).
- **Messages and CLI formatting:** `KernelException::Other` carries Lean 4.35's text for corresponding inductive and declaration checks (including constructor names and 1-based positions), while checks specific to export metadata and Leap's additional safety restrictions keep their own messages. The CLI formats the same errors via `Display`, adding declaration and NDJSON line prefixes outside the exception payload.

### Checkpoints, rollback, and handle lifetimes

`input.checkpoint()?` finishes earlier checks and opens a nested transaction over an accepted prefix. Tokens close innermost first (using another token is an error). `input.commit_checkpoint(&checkpoint)?` checks and folds its declarations into the enclosing transaction (so rolling back the enclosing transaction removes them too); on error the token stays usable with `input.rollback(checkpoint)?`. A failed transaction rejects further declarations, checkpoints, and flushes until rollback.

Rollback discards queued jobs, restores declarations, names, term/universe lengths, export indices, declaration counts, and dependency marks, resets value stores and scratch caches, and leaves the enclosing transaction active. Map and index journals record only changes, so checkpoint and rollback never copy or scan the base environment. Do not retain storage forks or environment snapshots across transaction operations.

- **Preserved and invalidated handles:** Handles created through `input.node`, `input.level`, and `input.str_name`/`num_name` survive `declare`, `flush`, freezing, and cache resets, and rollback preserves every handle created before its checkpoint (including immediately before it). Rollback invalidates handles created after the checkpoint and may reuse their numeric IDs, so callers must drop corresponding memo entries.
- **Rewinds, caches, and forks:** `Terms::rewind` similarly invalidates its removed expression/universe suffix, whereas NDJSON record-local and worker-private scratch rewinds preserve existing input handles. Clearing evaluation stores invalidates internal evaluation values, not public handles. Shared-prefix handles keep the same meaning in a storage fork, while newly appended handles belong to that fork.
- **Copy names on rollback:** Rollback forgets copy names minted by `Input::declaration_name` in the module view (even those minted before the checkpoint), so display names resolve to themselves again (`visible_constant`) and declaring a forgotten copy's handle fails screening; mint copy names again after rolling back.
- **Identical redeclarations:** An identical typed redeclaration (matching kind, safety, ordered universe parameters, type, body, and hints; for inductive blocks, matching every type and constructor, their order, and their mutual group) is accepted without queueing, installing, or incrementing the declaration count. A view that sees an imported definition as an axiom rejects redeclaration of the definition even if its body matches. Partial matches or differing fields error, and the NDJSON reader rejects all duplicates.
- **Comparison storage:** Terms compare by handle where possible and otherwise by memoized structural equality. For this check the environment and snapshots retain bodies of opaque constants and NDJSON theorems, a 128-bit fingerprint of each typed theorem's body, and inductive source metadata.

## Imported definition bodies

After installing a module and finishing its queued checks, call `Input::register_unexposed_defs(module, display_names)` outside any active view. Pass the display names of the module's non-partial definitions exported as axioms, including unsafe ones. The kernel resolves each display name to the copy owned by that module and validates the whole list before registering it. Registrations follow checkpoint commit and rollback. When loading a bootstrap image, supply the registrations for the modules in the image before replaying downstream sections.

Both `parse::artifact::Module` and `enter_root_view` take `expose_all` and `expose_private_of`. For a legacy file, set `expose_all` and pass an empty list. For a `module` file, clear it and list each imported module reached through a chain of `import all` edges once. The other registered definitions retain their installed bodies but appear as axioms of the same safety for duplicate resolution and do not unfold during checking or queries. Authorized native arithmetic can still compute on operands that reduce to numerals. Pass partial definitions separately in `partial_axioms`.

## Import roots

An import root is the environment a running Lean program creates with `importModules` or `mkEmptyEnvironment`. Its declarations are checked in its own `Input`, created by `Input::new_root` (no imports) or `snapshot::load_bootstrap_mapped_root` (over a dependencies image). The input imports the sections of the build's modules among the root's imports and enters its view via `enter_root_view` (passing the partial-axiom mask and body visibility); that entering checkpoint is never committed.

A root input publishes nothing (`write_bootstrap`, `freeze`, `begin_module_artifact`, `commit_module_artifact`, and the export reader all refuse it) and declares only in its view.

Names recognized by spelling (`synthetic::is_protected`: context spellings and names kept fixed by `builtins::fixed_artifact_name`) always take a fresh copy name in a root view, and fresh declarations at their exact keys are refused. Root-declared types therefore never become builtins (a root's own `Nat` has no numerals), while a root that imports the builtins uses them at their exact keys. Root quotient primitives are copies too and resolve `Eq` through the root's view, matching stock's `quotDecl`.

The elaborator runs each root's kernel in a worker process of its own, opened at the root's first check and closed when its module ends. A root's imports must be loaded in that process (dependencies plus build modules the process installed or built); importing a build module outside them is refused as not loaded.
