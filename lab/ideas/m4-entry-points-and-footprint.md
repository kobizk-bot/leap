# M4 Entry Points and the Dependency-Closure Footprint Theorem

This blueprint specifies two components of the `leap-kernel` soundness proof:

1. **M4 entry points** — the module-view, root-input, native-artifact, snapshot/freeze, inspection, limit, and memory-release operations that extend `KernelSound (Allowed 3)` to `KernelSound FullAlphabet` (`ideas/kernel-soundness/kernel-end-statement.md` §§1, 4, 6).
2. **The footprint / dependency-closure theorem** — split into:
   - **Part II.A (Structural Restriction):** extracting a concrete, well-formed, dependency-closed sub-environment `(ζ', E', ι, B')` from an unfiltered operational execution of a real library (which may contain `sorryAx`, unmodeled axioms, unsafe/partial rows, mutual blocks, and nested inductives), with exact forward and reverse coverage of `Keep` and exact target-entry and pre-erasure body transport; and
   - **Part II.B (Relative Soundness, Consistency, and Transfer):** building a set-theoretic model `m' : Env.Model.{0} E'` over that concrete `E'` (`Metalean/SetSemantics/Consistency/RelativeSoundness.lean`, `Builtin/False.lean`, `Arithmetic.lean`), yielding `E'.Con`, `Expr.falseTy` and public `False` exclusion via `Metalean.False.not_inhabited`, closed semantic validity, and first-order arithmetic transfer.

All Rust paths are relative to `kernel/src/`, Lean refinement paths to `kernel/verification/refinement/`, and Metalean paths to `kernel/verification/metalean/Metalean/`.

---

## Part I. M4 Entry Points

### 1. Call alphabet, state extensions, and current extraction boundary

#### 1.1 M4 call alphabet

M4 adds the `tier = 4` constructors to `Leap.EndStatement.Call` (`ideas/kernel-soundness/kernel-end-statement.md` §§1.1, 6):

| Group | Rust entry points | Role in `Call` / `HostState` |
| --- | --- | --- |
| **Root creation** | `Input::new_root` (`parse.rs`) | Creates a fresh settled input with `isRoot = true` for its entire lifetime. |
| **Module views & routing** | `Input::{name_native_module, base_modules, base_owner, enter_module, enter_root_view, declaration_name, visible_constant, declared, display_name, repeated, view_generation, declaration_identity}` (`parse/views.rs`) | Registers native module names and base ownership, opens/closes view scopes and partial-axiom masks, routes display names to structural keys (including copy minting and prefix relocation), and queries view metadata. |
| **Native module artifacts** | `Input::{begin_module_artifact, rollback_module_artifact}` (`artifact/mod.rs`); `Input::{commit_module_artifact, import_module_artifact}` (`artifact/io.rs`) | Opens a two-checkpoint module scope, hashes/serializes and registers a committed module section, rolls back an open module, or replays an immutable section into a receiver. |
| **Snapshots & freeze/thaw** | `snapshot::{path, create, write, load, load_mapped, write_bootstrap, load_bootstrap_mapped, load_bootstrap_mapped_root, freeze, thaw, thaw_root}` (`snapshot.rs`) | Computes ABI-qualified paths, ingests trusted flat exports, writes/loads flat and bootstrap images, and seals/restores immutable in-memory `Arc<Frozen>` bases. |
| **Inspections** | `Input::{get_decl, name_key, name_text, name_count, get_level, get_node, term_counts, count}` (`parse.rs`); `declaration::identical::fingerprint_of` (`declaration/identical.rs`) | Physical queries over arenas, rows, counts, and 128-bit structural fingerprints (`fingerprint_of` takes `&mut Input` to populate memoization caches and returns `Result<u128>`). |
| **Limits** | `limits::with_limits` (`limits.rs:24-32`) | Updates thread-local `DECLARING` for enclosed calls and restores previous limits via an RAII drop guard. |
| **Memory release** | `Input::{release_checking_memory, take_large_checking_release}` (`parse.rs:2061-2074`) | Drops pooled checking stores (`self.stores`) and trims decoded image pages when ready and idle; reports and clears `self.large_checking_release`. |

`HostState` carries, per live input `i`, its permanent `isRoot : Bool` flag, its view/ownership/mask state (`views`), its checkpoint stack, its published/acquired immutable byte buffers and `Arc<Frozen>` identities, and its file/rename I/O effects (`hostObs`).

#### 1.2 Current extraction and specification boundary

The current whole-crate Aeneas extraction (`kernel/verification/aeneas/translate.sh` `--mode=whole`, `generated/Kernel/Funs.lean`, `generated/Kernel/FunsExternal.lean`, `generated/Kernel/TypesExternal.lean`) and end-statement syntax (`src/LeapRefinement/EndStatement/Calls.lean`) partition M4 into three concrete layers:

1. **Already extracted transparently in `generated/Kernel/Funs.lean`:**
   - Root creation and queries: `parse.Input.{new_root, into_root, is_root}`.
   - Module views and routing: `parse.views.Input.{name_native_module, base_modules, base_owner, enter_module, enter_root_view, enter_module_view, declaration_name, visible_constant, declared, display_name, repeated, view_generation, declaration_identity}` and `parse.views.{subsumes, ModuleViews.select_all}`.
   - Artifact lifecycle and codec core: `parse.artifact.Input.{begin_module_artifact, rollback_module_artifact, commit_hashed_artifact, import_hashed_artifact}` and `parse.artifact.{encode, replay, arena.*, decls.*, manifest.*}`.
   - Inspections and memory release: `parse.Input.{get_decl, name_key, name_text, name_count, get_level, get_node, term_counts, impl.count, release_checking_memory, take_large_checking_release, freeze_views, thaw_views}` and `declaration.identical.fingerprint_of`.
2. **Currently excluded, unemitted, or opaque in `translate.sh` / `*External.lean` (extraction prerequisites for full M4):**
   - Charon-excluded modules (not present in `Funs.lean` or `FunsExternal.lean`): `parse::artifact::io` (`commit_module_artifact`, `import_module_artifact` Blake3 wrappers over `commit_hashed_artifact`/`import_hashed_artifact`, and the bootstrap registry codec), `parse::views::bootstrap`, and `parse::trusted`.
   - Opaque and unemitted module: `snapshot::*` is marked `--opaque` in `translate.sh` and currently has **no** emitted signatures in `FunsExternal.lean`.
   - Partly emitted opaque modules: `flat::*` (`flat.Image` in `TypesExternal.lean:49`; `flat.{Image.u32s, Image.records, NODES, NAMES}` in `FunsExternal.lean`), `storage::producer::*` (`storage.producer.Map.iter` in `FunsExternal.lean:1062`), and `storage::packed::*` (`Pages`, `HashSlots`, `MappedArtifactRows` in `TypesExternal.lean`; `Pages.{get, trim, bytes, is_shared, share, renewed}`, `HashSlots.{as_slice, clone}`, `MappedArtifactRows.*` in `FunsExternal.lean`).
   - The host boundary includes `parse.Input.ensure_quiescent` and `limits.{with_limits, DECLARING, NEVER, Limits.declaring}`. At Rust `1d988be105` the extraction also marks `CancelToken` and its `never`, `poll` and `clone` operations opaque. The linked image defines the token and all three operations. Each check attempt starts its own poll stream at the captured flag, and `Budget.beat` stores the successor token on every return.
3. **End-statement Lean syntax:** `Leap.EndStatement.Call` (`src/LeapRefinement/EndStatement/Calls.lean`) currently defines only M1–M3 constructors (`tier ≤ 3`). Extending `Calls.lean`, `HostState`, `StepPinnedSlice`, and `Statement.lean` with the M4 constructors (including `freeze`/`thaw`/`thaw_root`) and un-opaquing the pure M4 codecs (`ensure_quiescent`, `parse::artifact::io`, `parse::views::bootstrap`, `parse::trusted`, `snapshot::*`, `flat::*`, and packed-page/base storage) is the prerequisite phase of M4.

---

### 2. View-parameterized coupling (`M4InputCoupled`), views, and copy routing

#### 2.1 `M4InputCoupled`: safe projection, `Context::LIVE` vs. view-scoped support, and `fingerprints`

The coupling `M4InputCoupled inp T` tracks both the active view and the root flag. The idle case has `inp.views.current = none` and an empty `inp.views.local`. For `enter_module`, `enter_root_view` and calls to `declaration_name` that mint copies, use the bindings visible in the selected view. Track `inp.root` independently of that selection.

1. **Core physical invariants and root flag:** `StoreOK`, `LevelArenaWF`, `InstOK`, `NameTablesOK`, `EnvOK inp.t inp.env inp.context rows`, `KnownOK`, `StorePoolEntryOK` on `inp.stores`, fresh `StoreInv` on `inp.checks`, queued-job generation uniqueness, settled safe-declaration coverage, and explicit tracking of `inp.root = T.isRoot`.
2. **Physical `BindingTableAt` and its safe projection:**
   - The **physical** table `B_phys` at the active `ReadScope s` (`inp.views`) resolves every visible row in `s`, including visible `unsafe_` / `partial` rows (which carry `B_phys.coord occ = none`). `B_phys.resolve` never consults the current display-name winner, and `B_phys.support k = some o` holds iff `k ∈ fixedSpellings`, `o` is an installed visible member of `s` with exact key `k`, the captured view route fixes `slot(o)` (`route(s, slot(o)) = slot(o)` — never a copy), and `stageAllowsBinding(s, o)` holds.
   - Its **safe projection** `B_safe` restricts `resolve` to safe occurrences (`B_safe.resolve n = some occ` iff `B_phys.resolve n = some occ ∧ ∃ rc, B_phys.coord occ = some rc`, preserving `coord` and `indDecor`). `B_safe` feeds `WorldAgreesC.resolveSafe` (`Layered/Nbe/Motives.lean:864`), which requires every resolved name to satisfy `d.Safe`.
3. **Effective partial-axiom mask coherence:** every entry in `inp.views.partial_definitions` corresponds to a masked partial definition whose current row in `env.decls` is its unsafe-axiom presentation (`unsafe_ = true`) while its saved original row had `partial = true`. Neither presentation has a safe coordinate in `B_safe` (`B_phys.coord = none`), so masking and restoring (`restore_partial_definitions` on checkpoint commit/rollback) preserve `B_safe`, `E`, and `WorldAgreesC` (with `clear_checking_stores` and `clear_dependencies` invalidating stale caches).
4. **Copy and `subsumes` routing coherence:** every route in `views.local` maps a display name to either a visible existing key or a fresh uninstalled copy key (relocated under the longest proper prefix copied in the current view when it contains no `_leap_copy`, so constructors of a copied inductive stay inside its namespace), and `ModuleViews::select_all` / `subsumes` guarantees that no two distinct unsubsumed visible copies collide on the same display name.
5. **`Context::LIVE` vs. view-scoped `Input::spelling` coherence:**
   In Rust, ordinary queued declaration checks run against a view-scoped `job.context` (built via `Input::context` / `Input::spelling`), whereas inductive admission (`inductive.rs`), quotient admission (`quotient.rs`), and queries (`infer_under(0)`, qualified by §4.1 safe scoped operands and implicit literal support) run against `synthetic::Context::LIVE` (where `str_name` populates global name-map slots regardless of module visibility or copies). Under `M4InputCoupled` we bridge this split cleanly in three complementary ways:
   - **LIVE/scoped agreement on view-checked derivations:** under the active view's ownership-closure and protected-spelling invariants (non-root views never copy `fixedSpellings` over a safe builtin; root views reject exact protected spellings on fresh `declare` and route quotient prerequisites via `visible_constant`), every safe builtin slot actually consulted by `Derives` during a view-checked inductive, quotient, or §4.1-qualified query agrees between `Context::LIVE` and the view's captured scope.
   - **Bridging `Context::LIVE` to the restricted world for `WorldAgreesC.spellingsAgree`:** because `WorldAgreesC.spellingsAgree` (`Layered/Nbe/Motives.lean`) quantifies over all `fixedSpellings` (including unused ones), we keep the actual LIVE `g` and `W'.known = W.known` (preserving `GenKnownMatch W' g` under `WorldSubClosed.known_eq`), mask `W'.decl n = none` for dropped/invisible rows, and restrict `B'.support` to kept safe rows — so `WorldAgreesC.spellingsAgree` holds in both kept-safe and masked/absent cases for every fixed spelling.
   - **Conditional `KnownClean` in `Strengthen.lean`:** generalize `KnownClean` (`Layered/Check/Strengthen.lean:101-106`) from an unconditional requirement on all five `Nat`/`Bool` slots to a **usage-conditional** predicate (`NatKnownClean` required when `.Nat` literals, native arithmetic reductions, or `.Str` literals occur — `.Str` uses `Nat`/`Bool` via `stringFullSchema` at `Strengthen.lean:1347` — alongside `StringKnownClean` at `Strengthen.lean:109-116`). This ensures both view-restricted checks and M4 writer slices whose dependency closure omits unused `Nat`/`Bool`/`String` rows strengthen without forcing them into scope.
6. **`fingerprints` cache-validity clause (`parse.rs:1340`):** `parse.Input.install` calls `declaration::identical::fingerprint_of(self, value)?` when installing fingerprinted `Opaque` theorems (`parse.rs:1340`), mutating `self.fingerprints` (`exprs`, `levels`, `names`, `constants`). `M4InputCoupled` therefore includes a cache-validity invariant stating that every cached entry in `inp.fingerprints` equals the structural fingerprint computed from the current `(inp.t, inp.env, inp.views)` (invalidated by `forget_fingerprints` on `base_modules` and `rollback`, and preserved by `fingerprint_of` itself).
7. **Re-proved `declare` / `flush` / root-quotient steps over `M4InputCoupled`:** `declare`, `flush`, and `quotient::declare` are proved directly against `M4InputCoupled` (including `eqHead = ηEq` coherence on root inputs — §3 item 4 — and visibility-checked dependency lookup via `get_dependency`).

#### 2.2 Per-operation view contracts

1. **`name_native_module(module, name)` (`parse/views.rs:533-548`):** requires `transaction_ready`, `transaction.is_none()`, `name ≠ ""`, and fresh `module`/`name` in `views.{modules, native_modules, native_indices}`. Records the bidirectional index/name mapping and frames `t`, `env`, `jobs`, `pending`, `H`, `Q`, and `M4InputCoupled`.
2. **`base_modules(modules)` (`parse/views.rs:572-592`):** requires `transaction_ready` and `views.closures.len() = 0`. Inserts the base module DAG in topological order (rolling back all inserted base modules on any error), sets `views.base = modules.len()`, and clears `fingerprints`. Frames `t`, `env`, `H`, `Q`, and `M4InputCoupled`.
3. **`base_owner(n, module)` (`parse/views.rs:595-611`):** requires `transaction_ready` and a valid base module ordinal `o < views.base`. Idempotent if `owner[n] = some o`; if `n` is an unowned declared row, records `owner[n] = o`, clears `dependencies`, and sets `context_reset = true`. Frames `t`, `env`, `H`, `Q`.
   - **Ownership closure premise (base ownership and bootstrap registries):** reassigning ownership does not alter `E` or already-settled judgments at `H`. When a subsequent check runs inside a restricting view, `WorldAgreesC` over that view's visible rows requires the ownership assignment in force at that cut — whether supplied by caller `base_owner` calls or restored from a bootstrap image's section registry — to preserve dependency closure of every retained visible row's references (all constants, projection owners, literal support, and public package siblings, including after owner reassignment). This is proved automatically for kernel-installed rows and replayed sections, and is an explicit premise on caller-supplied base ownership and external bootstrap registries (`ideas/kernel-soundness/kernel-end-statement.md` §4.1).
4. **`enter_module(module, name, imports)` (`parse/views.rs:616-621`, `637-670`):** refuses when `self.root = true`, then forwards to `enter_module_view(module, name, imports, &[])`, which checks `transaction.is_some()`, `views.current = none`, agreement with any registered native module name, and then calls `add_module` followed by `select_partial_axioms` and `select_all`. Failures before `add_module` return early without modifying state; failures during `select_partial_axioms` / `select_all` undo only the newly created view (`restore_partial_definitions`, `views.current = None`, `remove_last_module`), leaving `t`/`env`/`H`/`Q` unchanged. Does not flush.
   - **Poisoned-input handling for `enter_module`:** in `parse/views.rs:616-621`, `enter_module` does not call `self.transaction_ready()?` (unlike `enter_root_view` at `parse/views.rs:626`). Before M4 formalization of `enter_module`, either add `self.transaction_ready()?` to `enter_module` (after coordinator soundness sign-off, aligning it with `enter_root_view`), or model the poisoned branch directly in `M4InputCoupled` (on a poisoned input, `transaction_failed` remains `true`, blocking `declare`/`flush`/`commit` until `rollback` clears both `views.current` and `transaction_failed`, so no new judgment is emitted while poisoned).
5. **`enter_root_view(module, name, imports, partial_axioms)` (`parse/views.rs:625-636`):** requires `transaction_ready`, `self.root = true`, `native_module_name(module) = none`, and (when `partial_axioms` is non-empty) empty `jobs` and `pending`. Activates the module view and partial-axiom mask via `enter_module_view` and sets `self.root_view = Some(module)`. Does not flush; preserves `H`, `Q`, and `M4InputCoupled` under the masked view scope.
6. **`declaration_name(n)` (`parse/views.rs`):** returns a live name handle in `env.names`/`env.name_keys` without mutating `env.decls`, `H`, or `Q`, preserving `EnvOK`, `NameTablesOK`, `StoreOK`, `H`, `Q`, and `M4InputCoupled` (minting a fresh uninstalled copy name under `views.local` when required, discarded on rollback if unused).
7. **View inspections (`visible_constant`, `declared`, `display_name`, `repeated`, `view_generation`, `declaration_identity`):** pure observers (except `display_name`, which may intern the display counterpart name into `env.names`/`env.name_keys`, preserving `NameTablesOK` and all existing cells). None alters `env.decls`, `H`, or `Q`, and none certifies a pending job.

---

### 3. Root inputs

An input has `isRoot = true` iff it was created by `Input::new_root`, `snapshot::load_bootstrap_mapped_root`, or `snapshot::thaw_root`; no operation flips `isRoot`. Four invariants govern root inputs:

1. **No publication:** `begin_module_artifact`, `commit_module_artifact`, `snapshot::write`, `snapshot::write_bootstrap`, and `snapshot::freeze` check `!self.root` (`ensure_publishes` / `ensure_quiescent`) before flushing, mutating state, or performing file I/O, returning `Err` with the input and host unchanged.
2. **View discipline:** `enter_module` is refused on a root input; `enter_root_view` is refused on a non-root input. `commit_checkpoint` refuses to close the checkpoint owning `self.root_view` before any flush (behaving like a wrong-token refusal).
3. **Protected spellings on `declare`:** on a root input, `declare` outside an active view (`views.current = none`), or a fresh `declare` whose submitted member key is the exact key of one of the 141 protected spellings (`synthetic::SPELLINGS` plus artifact-fixed names), returns `Err` before any installation or poisoning, leaving `H`, `Q`, and `transaction_failed` unchanged.
4. **Root-input `Quot` prerequisites (`quotient.rs:16-124`):** on a non-root input, `quotient::declare` resolves `Eq`, `Quot`, and `Quot.mk` through `B.support` (exact uncopied keys). On a root input, `quotient::declare` reads the primitive's display name via `input.display_name(d.name)` and resolves each prerequisite via `input.visible_constant(n)` (which may select a copy declared by the root). Because `Metalean`'s `EntryWF.quot` depends only on `(E₀.get ηEq).block = Eq.block` and permits multiple quotient entries over distinct `ηEq` heads, `quotient_declare_metalean_sound` generalizes over `M4InputCoupled` by parameterizing `ηEq` and `ηQuot` over the view-routed safe occurrences (maintaining `eqHead = ηEq` coherence with the captured view scope).

---

### 4. Native module artifacts

#### 4.1 Lifecycle and checkpoint framing

- **`begin_module_artifact(module)` (`artifact/mod.rs:163-203`):** requires `!self.root`, checks `opens(ev)` (direct imports installed with matching hash and toolchain, `transaction_ready`, `!in_module`, registered native module name match, `!has_unowned_declarations`), then opens two nested checkpoints (`publication`, then `module`) and calls `enter_module_view`. Any failure after `publication` rolls back the opened checkpoint(s), leaving `H` at the first retained opening settlement (`drained(post)`).
- **`rollback_module_artifact(checkpoint)` (`artifact/mod.rs:205-208`):** rolls back `checkpoint.module` then `checkpoint.publication`, restoring the exact pre-`begin_module_artifact` cut and clearing post-mark copy reservations, without publishing any section.
- **`commit_module_artifact(checkpoint, module, provenance)` (`artifact/io.rs:23-31`, `artifact/mod.rs`):** checks **`self.ensure_publishes()?` first** (refusing root inputs without touching the checkpoint stack), then delegates to `commit_hashed_artifact`, which checks `owns_checkpoint(&checkpoint.module)` (refusing without touching the stack on mismatch), then checks `module.toolchain == checkpoint.toolchain` and `artifact_commit_imports(module)` (rolling back both checkpoints on error). Next it takes `views.installed_blocks`, commits `checkpoint.module` (settling the module suffix and restoring any masked partial definitions), encodes and Blake3-hashes the section `(section, rows, addresses) = encode(...)`, registers the section in `views.artifacts`/`bases`, and runs the final `commit_artifact_checkpoint(checkpoint.publication)?` (`artifact/mod.rs:262`). Any error after `owns_checkpoint` and before `views.artifacts` registration rolls back `checkpoint.publication`; the final `commit_artifact_checkpoint(checkpoint.publication)?` runs after `views.artifacts` registration without explicit rollback (and succeeds unconditionally on a healthy `begin_module_artifact` checkpoint pair). Once returned, `section` is an immutable `PublishedProduct` whose producing cut is the settled module cut and outlives any later ancestor rollback.

#### 4.2 Writer reconstruction and receiver replay across differing import orders

Every native artifact section `Section { bytes, hash }` (`artifact/manifest.rs`, `artifact/arena.rs`, `artifact/decls.rs`, `artifact/mod.rs:397-418`) encodes a manifest (magic, format version, `toolchain` digest, `Provenance` tag `Source | StandIn | StockBootstrap`, module name, ordered direct import `(name, hash)` pairs — while the section's own Blake3 content digest `hash` is computed over the completed byte buffer and returned **out-of-band** in `Section { bytes, hash }`), local name/level/node/meta arenas, sparse dependency references qualified by owning module identity and row address, display-name directory, and ordered declaration blocks grouped by **`Group`** (`Single`, `Inductive`, `Unsafe`, `Partial`, `BootstrapInductive`, `artifact/decls.rs:13-39`, where ordinary single declarations and quotient rows use `Group::Single`). The writer rejects retained theorem-body identities, preserving erased `Opaque` rows with fingerprints.

**Import-order counterexample to order-preserving replay embeddings.** Suppose a writer installs two independent modules `A; B` and commits module `C` importing `[A, B]`, while a receiver installs the same independent modules in the opposite order `B; A` before calling `import_module_artifact` on `C`. Because `A` precedes `B` in the writer's dependency slice `S` and `B` precedes `A` in the receiver's environment `V.E`, **no order-preserving `SigsEmb` from `S.ζ` to `V.ζ` exists.**

Therefore the M4 writer/replay theorems cleanly separate two morphisms (Part II §3):

1. **Writer fidelity (`commit_module_artifact_sound`, order-preserving thinning `SigsEmb` via Theorem II.A):**
   For a healthy `commit_module_artifact` at settled cut `h_w` with world `W_w = D[h_w]`, the writer's dependency-closed slice `writerSlice W_w` (consisting of the module's declared dependency closure plus the ordered delta `views.installed_blocks`) is a **subsequence** of `W_w` in the writer's own order, so it embeds into `W_w.E` via an **order-preserving `EnvSub (writerSlice W_w).E W_w.E ι`** constructed by **Theorem II.A (`footprint_structural_restriction`)** — strictly **before** any model or `SetSupported`/`ClassicalAxiomOK` premises, because a validly committed module section may legitimately declare `sorryAx` or unmodeled axioms! The emitted `Section { bytes, hash }` satisfies `decode(.section, bytes) = some r`, `ExternalBytesEq b (writerSlice W_w)`, realization of every safe delta row at its source predecessor in `writerSlice W_w`, and closure of every explicit and implicit dependency of the delta inside the declared closure.
2. **Receiver replay (`import_module_artifact_sound`, arbitrary signature-preserving `EnvMap`):**
   Given a receiver input at settled world `V = D[h]` and acquired section `b` whose `EvidencePlan` selects either an earlier writer node (supplying `writerSlice W_w`) or an external leaf (`S = roots[b]` via `RootPremises`), a successful `import_module_artifact` satisfies `ReplayEq D h b hh`:
   - `import_module_artifact` validates `opens(ev)` (including checking `blake3(bytes) == expected_hash`), sparse references in the import closure, fresh destination keys respecting fixed-name relocation restrictions, closedness, universe arity/scope, row kinds/flags, literal support, `validate_inductive_links` for `Group::Inductive`, and re-checks `Group::Partial` blocks via `mutual_definitions` under any active partial-axiom mask.
   - Define the injective receiver placement map `φ = receiverPlacementMap(b, replay V)` on `S.dependencyAddresses ∪ S.localAddresses` (coalescing repeated references to the same qualified source address).
   - On `S`'s dependency slice `S.depE : Env ζ_dep`, `φ` induces an **arbitrary signature-preserving head renaming `ρ : HeadRen ζ_dep V.ζ`** (NOT required to preserve order!) satisfying **`EnvMap S.depE V.E ρ`**:
     - exact `Env.get` lookup naturality (`V.E.get (ρ η) = (S.depE.get η).mapHead ρ`) covering constants, definitions, opaques, axioms, quotients, inductive blocks, constructors, recursors, and nested auxiliaries, and
     - preservation of `RecAllowed` and `HeadRuleSet` permissions (`K_dep.MapsToHeadRen ρ K_V`).
   - Block-by-block across `S`'s ordered delta, `DefeqR.mapHead` along `EnvMap` transports each safe source `EntryWF` / `InductiveBlockWF` / `Quot` derivation from `S` into `V.E`, extending `ρ` step-by-step (`.here ↦ .here`, `.there η ↦ .there (ρ η)`) and building the genuine `Env.Prefix V.E W.E` (`actualDeltaExtension`). Flagged rows (`unsafe_` or `partial`, including re-checked `Group::Partial` blocks) add no logical entry to `E`, preserving `EnvOK` via `InstallUninterpreted` and matching the effective receiver mask.

*(See `ideas/kernel-soundness/kernel-end-statement.md` §4.1 for the matching `EnvMap` replay specification.)*

---

### 5. Snapshots, bootstrap images, and in-memory `Frozen` bases

#### 5.1 Flat snapshots and bootstrap images

- **`snapshot::path(export)`:** pure path computation; frames all kernel state.
- **`snapshot::create(export)`:** reads a trusted flat export, ingests rows via `parse/trusted.rs` (`trusted_dependencies` walking safe rows with `check_dependencies` and uninterpreted rows with `check_uninterpreted_expr`, followed by `trusted_entry`), and writes the flat image via `write_image`. Under `RootPremises` on the external export leaf, `snapshot::create` publishes an image satisfying `ExternalBytesEq` at the exact serialized projection.
- **`snapshot::write(input, export)` / `snapshot::write_bootstrap(input, dest, sections, toolchain)`:** require `input.ensure_quiescent()` (`parse.rs:380-389`: `ensure_publishes()`, `jobs.is_empty()`, `pending.is_empty()`, **`transaction.is_none()`**, `clique.is_none()`, and `!transaction_failed`). `write_bootstrap` additionally requires `encode_bootstrap_registry(input, sections, toolchain)` (exact ordered section registry and complete declaration ownership). Both borrow `input` immutably (leaving the caller's journal unchanged) and publish the serialized projection of `H ++ Q` at quiescence.
- **`snapshot::{load, load_mapped, load_bootstrap_mapped, load_bootstrap_mapped_root}`:** start a fresh epoch (`HistoryCut.loaded b`) with `BaseEq D b hh`. `load_bootstrap_mapped[_root]` verifies the bootstrap registry against `(sections, toolchain)` and restores `views` ownership/artifact metadata; `load_bootstrap_mapped_root` sets `isRoot = true`. When `EvidencePlan` links a load to an earlier writer in the same prefix, `BaseEq` needs no external typing premise; otherwise `RootPremises` supplies `roots[b]`.

#### 5.2 In-memory `freeze`, `thaw`, and `thaw_root`

`snapshot::{freeze, thaw, thaw_root}` (`snapshot.rs:213-345`) seal and restore a quiescent `Input` in memory without binary encoding/decoding:

- **Distinction from `write_bootstrap`:** unlike `write_bootstrap` (which requires a complete ordered section registry and records only its sections' module identities), `freeze` accepts inputs with **unowned declarations and caller-supplied `base_modules`** and preserves **every** named native module identity (`freeze_views`), matching an in-memory fork of the quiescent input's tables and views while dropping export indices, value stores, and traversal caches.
- **`freeze(input)` (`snapshot.rs:238-287`):** checks `ensure_quiescent()` (enforcing `!self.root`, idle `jobs`/`pending`, `transaction.is_none()`, `clique.is_none()`, `!transaction_failed`), `!input.in_module()`, and `leased()` / `held()` (`snapshot.rs:252`). On any pre-check refusal it returns `Err((error, input))` before sealing anything, leaving `input` unchanged. Once `leased()` / `held()` pass on a single-owner quiescent input, the `else` branches on `seal_shared()` / `frozen_map()` / `freeze_tables()` (`snapshot.rs:255-262`) are unreachable (and if reached would return `Err((held(), input))` without publishing any `Arc<Frozen>`). On success it consumes `input`, optionally calls `renew_pages()` if `shared_page_bytes() > budget`, and returns an immutable `Arc<Frozen>`.
- **`thaw(base, threads)` / `thaw_root(base, threads)` (`snapshot.rs:318-345`):** constructs a fresh `Input` sharing read-only `Base` handles to `base`'s sealed arenas, cloned maps, `count`, and thawed `views` (`thaw_root` sets `isRoot = true`). Because `Arc<Frozen>` has no binary byte encoding, `EvidencePlan` (`ideas/kernel-soundness/kernel-end-statement.md` §4.1) matches a `thaw`/`thaw_root` event by **`Arc<Frozen>` identity** directly to its earlier `freeze` event in the prefix (always a writer node, never an external byte leaf), establishing `BaseEq` with identity placement map `φ = id` and zero codec obligation.
- **Proved storage laws (not host-trusted):** per `ideas/kernel-soundness/kernel-end-statement.md` §5, cell-value preservation across `Base::share`, `renew_pages`, `seal_shared`, `frozen_map`, `freeze_tables`, and `Pages::trim` is an **in-house proof obligation** over the extracted/modeled storage implementation, NOT a host axiom in `ExtractionAndHostPremises`.

---

### 6. Inspections, `with_limits`, and memory release

- **Pure physical inspections (`get_decl`, `name_key`, `name_text`, `name_count`, `get_level`, `get_node`, `term_counts`, `count`):** take `&self`, leave `HostState`, `H`, `Q`, and all arenas unchanged, return the exact captured arena/map cell, length, or group count, and emit no semantic claim about pending jobs.
- **`fingerprint_of(input: &mut Input, e: Expr) -> Result<u128>` (`declaration/identical.rs:114-119`):** takes **`&mut Input`**, populates `input.fingerprints` memoization caches (`exprs`, `levels`, `names`, `constants`), and can return `Err` (e.g., if a referenced constant lacks a `declaration_identity`). It frames `t`, `env`, `views`, `H`, `Q`, and preserves `M4InputCoupled` (including the `fingerprints` cache-validity clause) on both `Ok` and `Err`.
- **`with_limits(heartbeats, max_rec_depth, cancel, f)`** (`limits.rs:24-32`) installs thread-local `DECLARING` for `f` and restores the previous value on drop. A worker checks with the limits captured in the job. `Budget::finish` overrides an attempt's verdict on a reached limit. If a native request is pending, the worker authorizes and starts another attempt even after cancellation. A successful declaration thus has a final successful typed check with `wanted = None` and `reached = None`. Derive the certificate from that generated run using the evaluator contracts and the open wrapper proofs in [frame §4.1](kernel-soundness/stateful-layer-frame.md#41-checker-runs-and-retries). The proof must transport the actual store across earlier attempts. The source theorem in `Layered/Check/CheckTyped.lean` alone cannot discharge this step.
- **`take_large_checking_release` (`parse.rs:2061-2063`):** reads and clears `self.large_checking_release`, framing every field of `M4InputCoupled`.
- **`release_checking_memory` (`parse.rs:2066-2074`):** requires `transaction_ready` and empty `jobs`/`pending`; it clears **`self.stores` only** (`self.stores = Vec::new()`) and trims decoded image page caches (`pages::trim_decoded_pages(self)`), leaving **`self.checks` untouched** as well as `t.scope.nodes`, `t.u.levels`, `env.*`, `views`, `H`, `Q`, and `M4InputCoupled` (an empty `stores` pool trivially satisfies `StorePoolEntryOK`, and `pages::trim_decoded_pages` preserves decoded cell values by the proved packed-page invariant).

---

### 7. Premises and proof order for M4

#### Explicit premises

1. **`RootPremises (unionLeaves J plans) roots`:** for each external byte leaf `b` not produced by an earlier writer in the prefix: `ExternalBytesEq b (roots b)`, `EnvWF (roots b).E`, `CatalogueAndLedgerAtRoot b (roots b)`, and `SharedDependenciesAgree roots`. Vacuous (`True`) whenever every acquisition has an earlier writer in the prefix (including every `freeze`/`thaw`/`thaw_root` pair).
2. **Host / FFI laws in `ExtractionAndHostPremises`:**
   - immutable mapped `Backing` lifetime (bytes behind a live `flat::Image` do not mutate while any `Input` or `Arc<Frozen>` references them);
   - `Arc` immutability / reference-count semantics and atomic/mutex/cancellation/thread-local `DECLARING` operational laws;
   - atomic rename / file-I/O observation coupling in `hostObs` for `snapshot::{create, write, write_bootstrap, load, load_mapped, load_bootstrap_mapped, load_bootstrap_mapped_root}`.
   *(Cell-value correctness of `Base::share`, `renew_pages`, `seal_shared`, `frozen_map`, `freeze_tables`, and `Pages::trim` is proved in-house, not placed in `ExtractionAndHostPremises`.)*
3. **Ownership closure premise:** any caller-supplied `base_owner` assignment or external bootstrap image section registry used to restrict visibility of a base preserves dependency closure of every retained visible row's references and package siblings (automatic for kernel-installed rows and replayed sections).

#### M4 proof order

1. **Extraction & `Call` extension:** extend `EndStatement/Calls.lean` and `Statement.lean` with M4 constructors (including `freeze`/`thaw`/`thaw_root`); un-opaque `ensure_quiescent`, `parse::artifact::io`, `parse::views::bootstrap`, `parse::trusted`, `snapshot::*`, `flat::*`, and packed-page/base operations.
2. **View-parameterized coupling (`M4InputCoupled`) & pure framing:** define `M4InputCoupled` (physical `BindingTableAt` + safe projection, `fingerprints` cache validity, `inp.root`, LIVE/scoped builtin agreement), re-prove `declare`/`flush`/root-quotient over it, and prove framing for inspections, `release_checking_memory` (`stores` only), `take_large_checking_release`, `Input::new_root`, publication refusal, and `declaration_name` / `name_native_module` / `base_modules` / `base_owner`.
3. **Views & partial-axiom masks:** `BindingTableAt` transport under `enter_module` / `enter_root_view` (including poisoned-input handling for `enter_module`), partial-axiom masking and restoration on commit/rollback, copy/`subsumes` routing, and `WorldAgreesC` under view visibility.
4. **`freeze` / `thaw` / `thaw_root`:** in-house proofs of `seal_shared`, `frozen_map`, `freeze_tables`, `Base::share`, and `renew_pages` cell-value preservation, and identity-linked `BaseEq` with `φ = id`.
5. **Native artifact writer & replay:** `begin_module_artifact` / `rollback_module_artifact` checkpoint framing, `commit_module_artifact` (`ensure_publishes` before `owns_checkpoint`) writer fidelity via Theorem II.A (`SigsEmb`), and `import_module_artifact` injective placement map `φ` + non-order-preserving `EnvMap` / `DefeqR.mapHead` replay.
6. **Flat & bootstrap codecs:** `decode`/`encRows` round-trip for `snapshot::{write, write_bootstrap, load, load_mapped, load_bootstrap_mapped, load_bootstrap_mapped_root}`, and `snapshot::create` trusted ingestion under `RootPremises`.
7. **Assembly:** extend `EvidencePlan` (`defaultPlan`, including identity-linked `freeze`/`thaw` nodes), prove `Coherent` and `FamilyOK` across the full M4 alphabet, and deduce `KernelSound FullAlphabet`.

---

## Part II. The Footprint / Dependency-Closure Theorem

### 1. Motivation and two-part architecture

Real Lean libraries contain `sorryAx` (`Init.Prelude` declares the safe axiom `sorryAx : (α : Sort u) → Bool → α` alongside `Bool.false : Bool`). In any realized environment `E` containing both, the closed term `sorryAx.{0} Expr.falseTy Bool.false` has type `Expr.falseTy` in `E[.nil]`, so `E.Con`, `¬ ∃ e, E[.nil] ⊢ e : Expr.falseTy`, and `Env.Model.{0} E` are all false/uninhabited at `E`.

Yet a `sorry`-free theorem `th` (or an entire `sorry`-free module) built atop `Init.Prelude` and `Mathlib` does not depend on `sorryAx`. We split the footprint construction into **two independent theorems** so that (i) M4 section writers can use structural restriction even on sections that contain `sorryAx`, and (ii) no model premise ever refers to an existentially hidden environment `E'` or model `m'`:

- **Theorem II.A (`footprint_structural_restriction`):** purely syntactic/operational restriction of a raw unfiltered operational trace `tr : RawOpTrace` along an occurrence-indexed, pre-erasure dependency-closed `Keep` to a concrete well-formed `(ζ', E', ι : SigsEmb ζ' ζ, B')`, with exact forward & reverse coverage of `Keep` and exact target-entry and pre-erasure body transport.
- **Theorem II.B (`footprint_relative_soundness_and_consistency`):** relative soundness, consistency, public `False` exclusion (`Metalean.False.not_inhabited`), closed semantic validity, and first-order arithmetic transfer (`Metalean.arithmetic_transfer`) over that **concrete** `E'`, assuming `SetSupported` / `NestedSupported₀` / `ClassicalAxiomOK` (or predecessor-model validity) **only on the concrete entries of `E'`** (and Lean's three standard axioms plus `Cardinal.exists_inaccessibles` at `Metalean/SetTheory/Cardinal/Inaccessible.lean:40`).

---

### 2. Why operational `Derives`-strengthening is the right mechanism (and comparison with replay)

#### 2.1 Two obstacles to naive `DefeqR`-level strengthening

Attempting to restrict `E` to `E'` purely by induction on `Metalean`'s declarative `DefeqR E` judgments hits two fundamental obstacles:

1. **Post-erasure closure breaks `EntryWF.opaque`:** in `Metalean`, a checked theorem `th : A := v` is stored as `Entry.opaque A` with its proof term `v` erased. If `v` used `sorryAx` (for example `th : False := sorryAx.{0} False Bool.false`), then `Entry.opaque Expr.falseTy` mentions zero occurrences of `sorryAx`. Any syntactic dependency closure computed *after* proof erasure retains `th` while dropping `sorryAx`, yielding an inconsistent `E'`. Dependency closure must therefore be computed **before proof erasure** (for external erased opaques, see §4.1).
2. **Unconstrained `DefeqR.trans` intermediates defeat naive endpoint induction:** even for pre-erasure closed terms, direct induction on an arbitrary `DefeqR E` derivation breaks at `DefeqR.trans` (and `app`/`beta`/`rec`), because intermediate terms in an unconstrained derivation may mention dropped constants (`sorryAx`, dropped definitions) that do not appear in the endpoints. Eliminating arbitrary intermediates from `DefeqR` would require proving full standardization/confluence metatheory for `DefeqR`.

#### 2.2 Operational `Derives`-strengthening vs. replaying the closed fragment

Both obstacles vanish when strengthening acts on the kernel's own syntax-directed NBE checking derivations (`Derives W Δ f`, `Layered/Nbe/Judgments.lean`) via the already-proved Stage-1 strengthening theorem **`Layered.Check.derives_strengthen_stage1`** (`Layered/Check/Strengthen.lean:1148`):

- Given `WorldSubClosed W₀ W S_drop`, conditional `KnownClean` (Part I §2.1), `LocalsSubClosed W₀ S_drop F_ok Δ₀ Δ`, and `CleanInputs W₀ S_drop F_ok f`, `derives_strengthen_stage1` yields `CleanOutputs W₀ S_drop F_ok f ∧ Derives W₀ Δ₀ (maskForm W₀ S_drop F_ok f)`.
- **No false `maskForm = id` rewrite:** we do **not** claim `maskForm W₀ S_drop F_ok f = f`. A closed sort (or closed term ignoring an avoided binder) can hold a captured `CEnv` cell containing a dropped constant (`CleanEnvFor` holds because the cell is avoided, while `maskCells` flips that cell from `some` to `none`). Instead, downstream soundness composes directly on `maskEnv W₀ S_drop F_ok σ` and `maskVal W₀ S_drop F_ok τ`, exactly as `stage1_strengthen_infer_term_sound` already does (`Layered/Check/InductiveSoundness.lean:642-726`).
- **Masked open local frames for inductive certificates:** for inductive-block certificates (`FormerCert`, `CtorCert`, positivity, recursors), `derives_strengthen_stage1` is invoked with `F_ok := fun _ => True` (not `fun _ => False`), the masked open local frame `Δ₀` obtained by mapping every local of `Δ` through `maskLocal W₀ S_drop (fun _ => True)` (`Layered/Nbe/Scoping.lean:463`) — not literal `Δ₀ = Δ` (which would falsely force `maskVal l.ty = l.ty` on a local whose type captures a dropped constant in an avoided cell) — and `LocalsSubClosed W₀ S_drop (fun _ => True) Δ₀ Δ`.

Comparing with replaying the closed fragment through a fresh `parse.Input` (`ideas/kernel-soundness/kernel-end-statement.md` §7): replay would require simulating arena interning, hash maps, worker scheduling, cache budgets, and `HostObs` across a second Rust `Input` execution **and** still proving every filtered check succeeds (which already amounts to `Derives`-strengthening). Operational `Derives`-strengthening operates directly on the single actual execution's certificates, needs zero Rust-state re-simulation, and applies uniformly to typed-API streams, pre-erasure NDJSON streams, and M4 section writer slices.

---

### 3. General `EnvMap` (for replay) and order-preserving `EnvSub` (for footprint thinning)

We build on existing `HeadRen`, `Expr.mapHead`, and `Ctx.mapHead` (`Metalean/Syntax/`), adding three new structural head-renaming maps in `Layered/Check/SigsEmb.lean`: **`Inductive.mapHead`**, **`Entry.mapHead`**, and **`RoleCoord.mapHead`**.

#### 3.1 Arbitrary signature-preserving `EnvMap` and `DefeqR.mapHead`

```lean
/-- Arbitrary signature-preserving environment homomorphism along `ρ : HeadRen ζ₁ ζ₂`:
every head in `E₁` maps to a head in `E₂` with the exact transported entry (preserving
constants, definitions, opaques, axioms, quotients, inductive blocks, constructors,
recursors, and nested auxiliaries). -/
def EnvMap {ζ₁ ζ₂ : Sigs} (E₁ : Env ζ₁) (E₂ : Env ζ₂) (ρ : HeadRen ζ₁ ζ₂) : Prop :=
  ∀ {sig : Sig} (η : Head ζ₁ sig), E₂.get (ρ η) = (E₁.get η).mapHead ρ
```

Because `DefeqR.map` (`Metalean/Typing/Map.lean`) uses `pre : E₁.as ⟶ E₂.as` exclusively through `Env.get_map`, `Expr.mapHead` functoriality, `RecAllowed` preservation on heads, and rule-set transport — never through order preservation — the exact same induction proves forward transport for **any** `EnvMap`:

```lean
/-- `K₁` maps into `K₂` under `ρ` (preserving allowed unfolding / recursor / quotient rules). -/
def HeadRuleSet.MapsToHeadRen {ζ₁ ζ₂ : Sigs}
    (K₁ : HeadRuleSet ζ₁) (ρ : HeadRen ζ₁ ζ₂) (K₂ : HeadRuleSet ζ₂) : Prop := ...

theorem DefeqR.mapHead {ζ₁ ζ₂ : Sigs} {E₁ : Env ζ₁} {E₂ : Env ζ₂}
    {ρ : HeadRen ζ₁ ζ₂} (hE : EnvMap E₁ E₂ ρ)
    {K₁ : HeadRuleSet ζ₁} {K₂ : HeadRuleSet ζ₂} (hK : K₁.MapsToHeadRen ρ K₂) :
    E₁[Γ] ⊢[K₁] e₁ ≡ e₂ : t →
    E₂[Γ.mapHead ρ] ⊢[K₂] e₁.mapHead ρ ≡ e₂.mapHead ρ : t.mapHead ρ
```

Transport of `EntryWF` and `InductiveBlockWF` along `EnvMap` follows directly, and extending `(E₁, E₂, ρ)` with a newly admitted block `e₁` in `E₁` and `e₂ := e₁.mapHead ρ` in `E₂` extends `ρ` by `.here ↦ .here`, `.there η ↦ .there (ρ η)` to `EnvMap (E₁.snoc e₁) (E₂.snoc e₂)`. This directly handles M4 artifact replay when independent imports `A; B` and `B; A` appear in opposite orders.

#### 3.2 Order-preserving `SigsEmb` and `EnvSub`

For thinning a writer history or full library execution (removing `sorryAx` and unkept declarations from the middle of `E` while preserving declaration order):

```lean
/-- Order-preserving signature embedding `ζ' ↪ ζ` (subsequence preserving `Sig`). -/
inductive SigsEmb : Sigs → Sigs → Type where
  | nil  : SigsEmb .nil .nil
  | skip {ζ' ζ : Sigs} {sig : Sig} : SigsEmb ζ' ζ → SigsEmb ζ' (ζ.snoc sig)
  | keep {ζ' ζ : Sigs} {sig : Sig} : SigsEmb ζ' ζ → SigsEmb (ζ'.snoc sig) (ζ.snoc sig)

/-- `E'` is the order-preserving sub-environment of `E` selected by `ι : SigsEmb ζ' ζ`. -/
inductive EnvSub : {ζ' ζ : Sigs} → Env ζ' → Env ζ → SigsEmb ζ' ζ → Prop where
  | nil : EnvSub .nil .nil .nil
  | skip {ζ' ζ sig} {E' : Env ζ'} {E : Env ζ} {e : Entry ζ sig} {ι : SigsEmb ζ' ζ} :
      EnvSub E' E ι → EnvSub E' (E.snoc e) (.skip ι)
  | keep {ζ' ζ sig} {E' : Env ζ'} {E : Env ζ} {e' : Entry ζ' sig} {e : Entry ζ sig}
      {ι : SigsEmb ζ' ζ} :
      EnvSub E' E ι → e = e'.mapHead ι.toHeadRen →
      EnvSub (E'.snoc e') (E.snoc e) (.keep ι)
```

Every `ι : SigsEmb ζ' ζ` induces an injective `ι.toHeadRen : HeadRen ζ' ζ`, and every `EnvSub E' E ι` satisfies `EnvMap E' E ι.toHeadRen` (`EnvSub.toEnvMap`).

---

### 4. Unfiltered `RawOpTrace`, occurrence-indexed `Keep`, and Theorem II.A (Structural Restriction)

#### 4.1 Unfiltered operational trace (`RawOpTrace`), `Quot` role steps, and erased proofs

`M1EntryTrace` / `FlushBatchAdmit.snocAxiom` (`Layered/Check/EntryPointsSoundness.lean:8767-8777`) requires `ClassicalAxiomOK` on **every** admitted safe axiom, so it cannot represent a library containing `sorryAx`. We therefore define an **unfiltered operational trace `RawOpTrace`** of settled admission steps starting from a seed `(ζ₀, E₀, preSeed, B₀)` (fresh `punitEnv`, or a loaded base `E₀`):

- **Allowed steps in `RawOpTrace`:**
  1. **Arbitrary safe axioms** (including `sorryAx` and unmodeled user axioms): checked by `check_typed` (`Derives` for type formation only — **NO `ClassicalAxiomOK` requirement on `RawOpTrace`**).
  2. **Safe definitions and pre-erasure theorems / opaques:** carrying both the submitted type and the **pre-erasure submitted value `v`** together with the kernel's `check_typed` `Derives` certificates.
  3. **Safe quotient steps (one logical entry + three role-only steps):**
     - `Quot` (the quotient type former) appends a logical entry `.quot ηEq` via `E.snoc (.quot ηEq)` (extending `ι` by `SigsEmb.keep` when kept) and records `eqHead = ηEq`;
     - `Quot.mk`, `Quot.lift`, and `Quot.ind` are **role-only steps**: they do **not** append an entry to `E` (`ζ`, `E`, and `ι` stay unchanged), only extending `B.resolve`/`B.coord` with `.quotMk ηQuot`, `.quotLift ηQuot`, and `.quotInd ηQuot` referencing the already-admitted `ηQuot` head.
  4. **Safe ordinary and nested inductive blocks** (including mutual blocks): carrying submitted/generated block data and `inductive::check_block` `Derives` certificates (with **NO `SetSupported` / `NestedSupported₀` requirement outside `Keep`**).
  5. **Flagged rows (`unsafe_` or `partial`) and physical-only steps:** installed via `InstallUninterpreted`, adding no logical entry to `E`.
- **Distinguishing producer proof provenance from external opaque semantic validity:**
  - On a single typed-API prefix, a pre-erasure NDJSON stream, or an M4 section whose `EvidencePlan` links to an **earlier writer** in the same prefix, `RawOpTrace` retains every submitted proof term `v` and its `Derives` certificate before erasure, so Theorem II.A verifies pre-erasure closure directly.
  - On an **external leaf** (`RootPremises`), already-erased `Entry.opaque A` rows have no recovered proof term in `RootPremises` (by design of `kernel-end-statement.md` §4.1). Consequently, an external leaf's erased opaque is NOT certified by pre-erasure proof inspection; instead, its soundness in Theorem II.B comes directly from the leaf's external `SourceWorld` + `ModeledPrefix` premise (certifying **semantic validity** of the leaf's retained seed `E₀'` directly, without claiming proof provenance).

#### 4.2 Occurrence-indexed `Keep` and `PreErasureClosed`

Because physical `U32` handles can be reused across rollbacks or distinct epochs, `Keep` is indexed by **`Occurrence`** (`Keep : Occurrence → Bool`), not bare `U32 → Bool`. At any settled step `k` with binding table `B_k`, the active name filter is `KeepName_k n := ∃ occ, B_k.resolve n = some occ ∧ Keep occ = true` and `S_drop_k n := !KeepName_k n` (well-defined because `B_k.resolve` is a partial function on the settled step's live keys).

**`PreErasureClosed tr Keep`** requires:
1. **Pre-erasure syntactic & `CRowEdge` closure:** for every safe step `b` with `Keep(occ(b)) = true`, every constant and projection owner occurring (`CTermNames`) in `b`'s submitted type, pre-erasure submitted value, inductive/constructor types, and recursor rule RHSes resolves to a kept occurrence (and is closed: `CTermFrees = False`); every `CRowEdge W n m` (`Layered/Nbe/CTermNames.lean:35`) from any kept name lands on a kept name (atomic mutual/inductive block closure); every nested-inductive auxiliary container block lies in `Keep`.
2. **Atomic 4-row `Quot` package closure:** whenever any of `{Quot, Quot.mk, Quot.lift, Quot.ind}` from a `Quot` package is in `Keep`, **every occurrence of all four primitives of that package present in the trace** (all four rows for a completed package; for a mid-package prefix trace before later primitives are declared, every primitive of that package already installed in the trace, always including the `Quot` type-former step) together with its companion `Eq` block (establishing `eqHead = ηEq` agreement in `E'`) lies in `Keep`.
3. **Conditional `KnownClean` / `StringKnownClean` closure:** whenever any kept checking derivation uses `.Nat` literals, native arithmetic reductions, or `.Str` literals (`CTermHasStr` / `stringFullSchema`, `Layered/Check/Strengthen.lean:1347`), the `NatKnownClean` slots (`Nat`, `Nat.zero`, `Nat.succ`, `Bool.true`, `Bool.false`, when populated in `W.known`) lie in `Keep`; whenever any kept term or derivation contains `.Str`, the `StringKnownClean` slots (`String`, `String.ofList`, `Char`, `Char.ofNat`, `List`, `List.nil`, `List.cons`) also lie in `Keep`.
4. **Authorized native arithmetic closure:** whenever a kept check invokes native reduction on an authorized `Nat` operation `cname`, `cname` lies in `Keep` (leaving `W'.authorized = W.authorized` intact for `WorldSubClosed.authorized_eq`, since dropped `cname` has `W'.decl cname = none`, making `W'.ClassIs cname .Definition` false and `nativeSound` vacuous on dropped `cname`).

**New lemma (`preErasureClosed_worldSubClosed` in `Layered/Check/FootprintClosure.lean`):**
`NdjsonDeps.ClosedB.reach` (`Layered/Check/NdjsonDeps.lean:847`) proves only `Declared inp n`, NOT `Keep` membership or `WorldSubClosed`. `FootprintClosure.lean` therefore proves directly from `PreErasureClosed tr Keep` that at every kept step `k`, setting `W' := { W with decl := fun n => if S_drop_k n then none else W.decl n }` satisfies **all twelve fields of `WorldSubClosed W' W S_drop_k`** (`Layered/Check/Strengthen.lean:740-756`), conditional `KnownClean` / `StringKnownClean`, `LocalsSubClosed`, and `CleanInputs`.

#### 4.3 Abstract `(World, certificate)` bridges, coordinated `ExprDenotes.proj` pullback, and `WorldAgreesC`

Each soundness bridge is factored into (1) physical-to-certificate extraction from Rust `Input`, and (2) **pure abstract-world soundness** taking ONLY `(W', g', K', L', WorldAgreesC W' g' K' L', certs')` — with zero `parse.Input`, `EnvOK`, or `Inv` arguments, covering ordinary definitions/axioms/opaques, `Quot` (both the logical `.quot` step and the three role-only steps), and both ordinary (`nnested = 0`) and nested (`nnested ≠ 0`) inductive blocks.

Three inductive obligations are discharged explicitly:

1. **Step's actual `(g, K')`, `spellingsAgree`, and `WorldAgreesC`'s `DefeqR` fields:**
   `WorldAgreesC W' g K' L'` keeps the actual LIVE `GenContextC` `g` and `W'.known = W.known` (preserving `GenKnownMatch W' g` under `WorldSubClosed.known_eq`) and uses the step's actual restricted key predicate `K'`. For `WorldAgreesC.spellingsAgree` (which quantifies over all `fixedSpellings`, including unused ones), masking `W'.decl n = none` on dropped rows and restricting `B'.support` to kept safe rows satisfies `spellingsAgree` in both kept-safe and masked/absent cases for every fixed spelling. The three `DefeqR`-bearing fields of `WorldAgreesC` (`Layered/Nbe/Motives.lean:890-955`) are maintained directly in `E'`:
   - `reservedBuiltins`: proved directly in `E'` when `Nat`/`Bool`/`String` are admitted and weakened along `Env.Prefix.step`;
   - `nativeSound`: vacuous for dropped `cname` (`W'.decl cname = none`), proved directly in `E'` for kept authorized `Nat` ops;
   - `propProjMotiveOK`: lifted across each kept step via `propProjMotiveOK_lift_step` (`Layered/Check/InductiveBridge.lean:8096-8112`), discharging **both** the new-head proof (when admitting a `Prop`-level single-constructor unindexed inductive in `E'`) **and** the old-head `GenericProjOK` reflection obligation (`GenericProjOK` for a previously admitted inductive head in `E'.snoc e'` reflects back to `E'`).
2. **Joint restricted-first realization & forward transport (including `ExprDenotes.proj`):**
   `ExprDenotes` uniqueness is defeq-only, not syntactic, and an arbitrary full-world `ExprDenotes.proj` derivation (`src/LeapRefinement/EndStatement/Syntax.lean:662-676`) can pick a dropped transparent alias `Tbad := T` in `ps_raw` (which `derivedProjTerm` stores literally), which would prevent literal syntactic equality `e = e'.mapHead ι.toHeadRen` in `EnvSub.keep` if `E` were fixed arbitrarily in advance. Therefore we construct **`(E', E)` jointly** from the raw operational trace `tr` (so every kept step's installed `ExprDenotes.proj` witnesses use only heads inside `Keep`, with the stronger per-entry minimal-support reading invariant also available if reading each entry inside its own pre-erasure closure):
   - At each kept step we construct the restricted reading `e'` directly in `(E', B')` **first** — building all coordinated `ExprDenotes.proj` witnesses jointly in `E'` (receiver typing in `E'`, stage permission, restricted block decoration `B'.indDecor`, and `TelescopeProjOK` in `E'`).
   - Forward transport **`ExprDenotes.mapHead`** along `EnvSub.toEnvMap` pushes `e'` syntactically to `e'.mapHead ι.toHeadRen` to form the corresponding installed entry of `E` (satisfying `EnvSub.keep` literally), while any arbitrary alternative full-world `ExprDenotes` reading `e_alt` of the same raw term in `(E, B)` is related to `e'.mapHead ι.toHeadRen` by **`Defeq`** (`E[Γ] ⊢ e'.mapHead ι.toHeadRen ≡ e_alt : T`) only.
3. **Composing on `maskEnv` / `maskVal`:**
   After `derives_strengthen_stage1` produces `Derives W' Δ₀ (maskForm W' S_drop_k F_ok f)`, the abstract soundness bridge consumes `maskEnv` and `maskVal` directly (matching `InductiveSoundness.lean:642-726`), with zero `maskForm = id` assumption.

#### 4.4 Theorem II.A: Structural Footprint Restriction

```lean
/-- **Theorem II.A (Structural Footprint Restriction).**
Given a raw unfiltered operational trace `tr : RawOpTrace` from seed `(ζ₀, E₀, preSeed, B₀)`
(which may contain `sorryAx`, unmodeled axioms, unsafe/partial rows, mutual blocks, and nested
inductives), an occurrence-indexed `Keep : Occurrence → Bool`, a structurally restricted seed
`(ζ₀', E₀', preSeed' : Env.Prefix punitEnv E₀', ι₀ : SigsEmb ζ₀' ζ₀, B₀')` agreeing with `Keep`
on the seed (`EnvSub E₀' E₀ ι₀` and `EnvWF E₀'`; specializing to `E₀' = E₀ = punitEnv` on fresh
runs, or dropping unrelated seed modules for M4 writer slices over loaded bases), and
`hClosed : PreErasureClosed tr Keep`, there exist a jointly realized full world `(ζ, E, pre, B)`
(whose installed entries satisfy the support-preserving reading invariant) and a concrete
restricted world `(ζ', E', pre' : Env.Prefix seed'.E₀' E', ι : SigsEmb ζ' ζ,
B' : BindingTable E' (seed'.preSeed'.trans pre'))` such that:
1. `EnvSub E' E ι`, `EnvWF E'`, and `EnvWF E` (with `ι` extending `ι₀`, and every kept step's
   installed entry in `E` formed as the forward `mapHead ι.toHeadRen` image of `E'`'s entry);
2. **Exact forward & reverse image of `Keep`:**
   - every safe occurrence `occ` with `Keep occ = true` resolved in `B` (`B.resolve n = some occ`,
     `B.coord occ = some rc`) has `B'.resolve n = some occ'` and `B'.coord occ' = some rc'` with
     `rc'.mapHead ι.toHeadRen = rc`;
   - conversely, every entry of `E'` above `E₀'` (and every resolved occurrence in `B'` above `B₀'`)
     arises from a kept safe step in `Keep` (zero fabricated or unkept entries);
3. **Target entry, transported type, and pre-erasure body transport:** for every kept safe
   declaration `th` with occurrence `occ_th` (`Keep occ_th = true`), installed coordinate `rc_th`,
   and installed entry type `T` in `E`:
   - `B'.resolve th = some occ_th'`, `B'.coord occ_th' = some rc_th'`,
     `rc_th'.mapHead ι.toHeadRen = rc_th`;
   - `∃ e_th' T' : Expr ζ' ℓ_th 0`, `T'.mapHead ι.toHeadRen = T` and `E'[.nil] ⊢ e_th' : T'`
     (and any arbitrary alternative full-world `ExprDenotes` reading of the raw type is `Defeq` to
     `T'.mapHead ι.toHeadRen` in `E`);
   - if `th` had a pre-erasure submitted body `v` at its declaring predecessor `(E_pre, E'_pre, ι_pre)`
     (a `Definition`, `Theorem`, or `Opaque` in `tr`), then
     `∃ v' : Expr ζ'_pre ℓ_th 0`, `E'_pre[.nil] ⊢ v' : T'_pre` and
     `E_pre[.nil] ⊢ v'.mapHead ι_pre.toHeadRen ≡ v : T_pre` (with exact syntactic equality
     `v'.mapHead ι_pre.toHeadRen = v` on the forward-transported reading). -/
def footprint_structural_restriction
    (tr : RawOpTrace E₀ preSeed B₀)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed E₀ preSeed B₀ Keep)
    (hClosed : PreErasureClosed tr Keep) :
    Σ (ζ : Sigs) (E : Env ζ) (pre : Env.Prefix E₀ E) (B : BindingTable E (preSeed.trans pre))
      (ζ' : Sigs) (E' : Env ζ') (pre' : Env.Prefix seed'.E₀' E')
      (ι : SigsEmb ζ' ζ) (B' : BindingTable E' (seed'.preSeed'.trans pre')),
      ...
```

*(Returning a `Sigma` data bundle makes the concrete `(ζ', E', pre', ι, B')` directly nameable in Theorem II.B and in M4's `commit_module_artifact_sound`, while `seed'` lets M4 writer slices drop unrelated seed modules from a loaded base `E₀`!)*

---

### 5. Theorem II.B: Relative Soundness, Consistency, and Arithmetic Transfer over Concrete `E'`

Let `R := footprint_structural_restriction tr Keep seed' hClosed`, with concrete environment `E' := R.E'`, signature `ζ' := R.ζ'`, prefix `pre' := R.pre' : Env.Prefix seed'.E₀' E'`, embedding `ι := R.ι`, and binding table `B' := R.B' : BindingTable E' (seed'.preSeed'.trans pre')`.

#### 5.1 Discharging `ModeledPrefix` along concrete `pre' : Env.Prefix seed'.E₀' E'`

Given a restricted-seed model `m₀ : Env.Model.{0} seed'.E₀'` (`punitModel` for fresh runs, or the restricted external seed model for a modeled loaded base):

1. **Non-axiom entries of `E'` above `seed'.E₀'`:**
   - `.def`, `.opaque`, and `.quot ηEq` satisfy `Entry.SetSupported E_p e'` trivially (`True`).
   - Ordinary inductives (`nnested = 0`) satisfy `I'.SetSmall E_p` (`setSmall_of_ordinary` in `Layered/Check/InductiveEndToEnd.lean`).
   - Nested inductives (`nnested ≠ 0`) satisfy `I'.NestedSupported₀ E_p` (covering both positive-level and vanishing-level nested blocks via `Metalean/SetSemantics/Consistency/NestedModel.lean` and `NestedZero.lean`).
2. **Retained safe axioms of `E'` above `seed'.E₀'`:**
   - Standard Lean prelude axioms (`Quot.sound`, `propext`, `Classical.choice`) and provable axioms satisfy `ClassicalAxiomOK E_p ty'` at their declaring predecessor `E_p` in `E'` (`Metalean/SetSemantics/Consistency/Axioms.lean`).
   - Any additional user-chosen consistent axiom `ty'` at immediate predecessor `E_p` in `E'` is discharged by supplying a validity witness **`∀ (m_p : Env.Model.{0} E_p) (ls : Fin ℓ → Level 0), ∃ v, v ∈ m_p.atoms[![]]⟦ty'{ls}⟧`** (definite quantification over predecessor models, feeding `ModeledPrefix.ax` directly without naming any hidden global model `m'`).

*(Trust base: constructing `m'` uses Lean's three standard axioms `propext`, `Classical.choice`, `Quot.sound` plus Metalean's inaccessible-cardinal axiom **`Cardinal.exists_inaccessibles`** at `Metalean/SetTheory/Cardinal/Inaccessible.lean:40`.)*

#### 5.2 Theorem II.B: Headline Consistency, Semantic Validity, and Transfer

```lean
/-- **Theorem II.B (Footprint Relative Soundness, Consistency, and Arithmetic Transfer).**
Over the concrete restricted environment `(ζ', E', pre', ι, B')` produced by Theorem II.A
(`footprint_structural_restriction tr Keep seed' hClosed`), given a restricted-seed model
`m₀ : Env.Model.{0} seed'.E₀'` and `StepOK`-or-predecessor-valid support on every entry of
`pre' : Env.Prefix seed'.E₀' E'` (i.e. `Entry.SetSupported` including `NestedSupported₀` on
non-axioms, and `ClassicalAxiomOK` or universal predecessor-model validity on retained axioms),
there exists `m' : Env.Model.{0} E'` such that:
1. `E'.Con` and `¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.falseTy`;
2. **Public `False` exclusion (`Metalean.False.not_inhabited`):**
   for every `ηF : Head ζ' (.inductive False.sig)`,
   `¬ ∃ e : Expr ζ' 0 0, E'[.nil] ⊢ e : Expr.false ηF`;
3. **Closed semantic validity (including every kept target `th`):**
   for every closed typing `E'[.nil] ⊢ e' : T'` and ground valuation `ls`,
   `m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧`;
4. **First-order arithmetic transfer (`Metalean.arithmetic_transfer`):**
   for any `H : ArithHeads ζ'` with `H.Valid E'` and any closed `φ : ArithFormula H 0`,
   if `∀ m : Env.Model.{0} E', φ.Sound m.atoms` (discharged automatically when every binary op
   in `φ` satisfies `NatBinOpSem` in `E'`), then
   `(∃ e' : Expr ζ' 0 0, E'[.nil] ⊢ e' : φ.toExpr) → φ.holds ![]`. -/
theorem footprint_relative_soundness_and_consistency
    {tr : RawOpTrace E₀ preSeed B₀}
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed E₀ preSeed B₀ Keep)
    (hClosed : PreErasureClosed tr Keep)
    (m₀ : Env.Model.{0} seed'.E₀')
    (hSupp : PreModeledOn (footprint_structural_restriction tr Keep seed' hClosed).pre') :
    let R := footprint_structural_restriction tr Keep seed' hClosed
    ∃ m' : Env.Model.{0} R.E',
      R.E'.Con ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
      (∀ ηF : Head R.ζ' (.inductive False.sig),
        ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF) ∧
      (∀ {ℓ : Nat} {e' T' : Expr R.ζ' ℓ 0}, R.E'[.nil] ⊢ e' : T' →
        ∀ ls : Fin ℓ → Level 0, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧) ∧
      (∀ (H : ArithHeads R.ζ'), H.Valid R.E' →
        ∀ (φ : ArithFormula H 0), (∀ m : Env.Model.{0} R.E', φ.Sound m.atoms) →
        (∃ e' : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e' : φ.toExpr) → φ.holds ![])
```

**Proof structure:**
1. Fold `hSupp` over `R.pre'` with `ModeledPrefix` / `Metalean.classical_model_exists_setSupported` starting from `m₀ : Env.Model.{0} seed'.E₀'` to obtain `m' : Env.Model.{0} R.E'`.
2. Apply `Metalean.model_sound R.hE' m'` for `R.E'.Con`, `¬ ∃ e, R.E'[.nil] ⊢ e : Expr.falseTy`, and closed semantic validity (items 1, 3).
3. For every `ηF : Head R.ζ' (.inductive False.sig)`, any closed `e : Expr.false ηF` yields `m'.atoms[![]]⟦e⟧ ∈ m'.atoms[![]]⟦Expr.false ηF⟧` by `Metalean.soundness`, contradicting `Metalean.False.not_inhabited m' ηF` (`Metalean/SetSemantics/Consistency/Builtin/False.lean:35`).
4. Instantiate `hφ m'` to get `φ.Sound m'.atoms` and apply `Metalean.arithmetic_transfer R.hE' m' hH φ (hφ m') he` (`Metalean/SetSemantics/Consistency/Arithmetic.lean:357`) for item 4.

#### 5.3 Implementation decomposition for the footprint theorem

1. **General environment homomorphisms & thinning (`Layered/Check/SigsEmb.lean`):** new `Inductive.mapHead`, `Entry.mapHead`, `RoleCoord.mapHead` (building on existing `HeadRen`, `Expr.mapHead`, `Ctx.mapHead`), `EnvMap`, `HeadRuleSet.MapsToHeadRen`, `DefeqR.mapHead` (for arbitrary signature-preserving `HeadRen`), plus order-preserving `SigsEmb`, `toHeadRen`, `toHeadRen_inj`, `EnvSub`, `EnvSub.toEnvMap`, and restricted-first `ExprDenotes` construction + forward `ExprDenotes.mapHead` transport (including `ExprDenotes.proj` and `TelescopeProjOK`, with `Defeq` comparison to arbitrary full-world readings). (Shared with M4 artifact replay in Part I §4.2.)
2. **Pre-erasure closure & conditional `KnownClean` (`Layered/Check/FootprintClosure.lean`):** unfiltered `RawOpTrace` (including `Quot` `.quot ηEq` + role-only steps), occurrence-indexed `Keep`, `PreErasureClosed tr Keep` (enforcing `CRowEdge`, pre-erasure values, atomic 4-row `Quot` and inductive-block closure, conditional `NatKnownClean` / `StringKnownClean` matching `stringFullSchema`), proving `preErasureClosed_worldSubClosed` (`WorldSubClosed W' W S_drop_k`).
3. **Abstract-world bridges & Theorem II.A (`Layered/Check/FootprintRestrict.lean`):** factor ordinary, quotient (`.quot ηEq` former + role-only steps), and ordinary/nested inductive soundness bridges over abstract `(World, g, K, L, WorldAgreesC, Derives)` certificates; run the `RawOpTrace` induction from a `RestrictedSeed` applying `Layered.Check.derives_strengthen_stage1` directly on `maskEnv`/`maskVal` with masked open frame `Δ₀` via `maskLocal W' S_drop (fun _ => True)` (`Scoping.lean:463`), maintaining `WorldAgreesC` (including `spellingsAgree` bridging and `propProjMotiveOK_lift_step`'s old-head reflection), and proving `footprint_structural_restriction` (exact forward + reverse coverage, target entry/type/pre-erasure body transport).
4. **Theorem II.B & concrete `sorryAx` witness (`Layered/Check/FootprintConsistent.lean`):** prove `footprint_relative_soundness_and_consistency` over concrete `R.E'`, and exhibit a non-vacuous witness over a trace containing `Bool`, `False`, `sorryAx : (α : Sort u) → Bool → α`, a poisoned theorem `bad : False := sorryAx.{0} False Bool.false`, and a `sorry`-free theorem `good : T := v`, proving `bad ∉ Keep`, `good ∈ Keep`, `R.E'[.nil] ⊢ good' : T'`, `v'.mapHead R.ι.toHeadRen = v`, and `¬ ∃ e, R.E'[.nil] ⊢ e : Expr.false ηF`.
