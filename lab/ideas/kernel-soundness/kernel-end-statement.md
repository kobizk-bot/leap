# The signed statement `KernelSound` and the definitions of `EndStatement/`

**What this page is.** The specification text that `kernel/verification/refinement/src/LeapRefinement/EndStatement/` transcribes: the statement `KernelSound` and the definitions it is built from. The files listed below transcribe it for the call alphabets of milestones 1 to 3 (`tier ≤ 3`, §6). The module operations, evidence plans and section sources of `EndStatement/Module*.lean` transcribe [module-interface.md](module-interface.md), the restriction of this statement to modules and artifacts. Where the page and the Lean files differ, the Lean files stand. In particular §4.2 quantifies over evidence plans and a root assignment under `RootPremises`, while `KernelSound` in `EndStatement/Statement.lean` quantifies over a selection `J` alone and yields a `WorldFamily p J`. It is not the kernel's end statement. That is `kernel_sound` (`kernel/verification/refinement/layered/Layered/Theorem.lean`), stated in leap's terms in [kernel-end-statement-leap.md](kernel-end-statement-leap.md), whose Part 2 compares the two statements element by element.

**What of it is in use.** The definitions as Lean has them, not the theorem of §4.2. The end statement’s `Runs b tr` requires `b.kernel = extractedImage` and quantifies over a well-behaved session host and a run on it with a well-behaved caller and transcript `tr` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.1). Of §5, `kernel_sound` takes one hypothesis, `ExtractionAndHostPremises b` as `EndStatement/Statement.lean` defines it: the library and target laws `StdLibraryLaws`, extended by the equation that the kernel of build `b` is the extracted image. The run-selection item, the host interpretation described under item 2 and the world item of §5 are not hypotheses of `kernel_sound`. `KernelConsistentStmt` in the same file is the statement of `kernel_consistent`, the form of §7 over a selection `J` and a `WorldFamily p J`. Lean outside `EndStatement/` imports its files for the call alphabet and boundary observations (§1), the readings of Rust syntax (§2), the declaration and realization judgments (§3), the statement-level definitions (§§4–7) and the module wire format (§4.1).

**Where each section is transcribed**, to the extent above. Paths are under `kernel/verification/refinement/`.

| Sections | Lean |
| --- | --- |
| §§1.1–1.2, the tiers of §6 | `src/LeapRefinement/EndStatement/Calls.lean` |
| §1.3 | `src/LeapRefinement/EndStatement/Journal.lean` |
| §§2.1–2.3 | `src/LeapRefinement/EndStatement/Syntax.lean`; the head specifications of §2.3 and §3.2 in `theory/SessionTheory/Heads.lean` |
| §§3.1–3.3 | `src/LeapRefinement/EndStatement/Realizes.lean` |
| §§4–7 | `src/LeapRefinement/EndStatement/Statement.lean` |
| The formats of §4.1 | `src/LeapRefinement/EndStatement/ModuleWire.lean`, `src/LeapRefinement/Export/Format.lean`, `src/LeapRefinement/Image/{Bootstrap,Decode,Directory,Hash,Index,Metadata,Records}.lean` |
| The separating counterexamples | `src/LeapRefinement/EndStatement/Separators.lean` |

Docstrings in those files cite this page by section, as `ideas/kernel-end-statement.md`.

**What this page does not do.** It plans nothing: the plan of the proof is [stateful-layer-plan.md](stateful-layer-plan.md). Where the page says prove, derive or supply, it states what a proof of `KernelSound` owes. The entry-point soundness statements of §4.2 and §5 take `ExtractionAndHostPremises` and no contract for in-house kernel code. The consistency statement of §7 has its own premises: a family satisfying `FamilyOK`, a support predicate with its model extension, and a modeled prefix.

## Goals

For every finite returned execution of leap-kernel’s incremental Rust API, derive each **settled fresh safe** submission’s type and supplied body at its declaring predecessor. Identify the public rows and computations the caller acquired, conditional on the external bytes supporting that observation. The consistency corollary concerns that same environment. `kernel/verification/README.md:3-16`

## Sketch

Fold actual calls, results, post-states and public I/O effects into an ordered history, provisional suffix and saved frames. At every return, including errors, require the compulsory observations for that boundary. For any finite selection and compatible evidence for its external roots, one diagram must realize all selected observations. A fresh safe inductive contributes both submitted-source and generated-operation correspondence. Queries use their return world. Four milestones restrict this same proposition to growing call alphabets. A separate result threads a set model along an actual realized prefix.

## Builds on

Unqualified source line references below are relative to `kernel/src/` at `fd7185ea7f` (the `kernel/` tree of `leap` `main` `5871502385`); a citation that carries a commit is at that commit instead. `M/` abbreviates `kernel/verification/metalean/Metalean/` at `9f5a5d8b4d5303784d5cb92ac1d38ac333911ad4` (Lean `v4.36.0-rc2`), and `X/` abbreviates `kernel/verification/aeneas/`. The wrapping refinement image is the unpatched whole-crate extraction of Rust `55f09f35085db719ad946eccc99fc6cd6b963ce7`. Its `kernel/verification/refinement/generated/Kernel/Generated.stamp` on `kernel-metatheory` binds source digest `b6eb7e142ca68afb21088b66d32c3020da58037b2365acadb1bb414966af0811` to generated digest `1c4ed2c391e7081cec2eef2c3f65f816489f7565b90490e8316e7aae2653ed34` under Charon `90d3f8dc`, Aeneas `03c159c3`, Lean `v4.36.0-rc2` and `-Coverflow-checks=no`. A production instance also identifies the deployed elaborator/worker executable and the deployed `leap` CLI executable, their build commands and the host interpretation in §5. The extraction stamp identifies the kernel image. Production coverage still requires the separate inventories from those two compiled consumers. What it excludes and holds opaque is listed in `lab/ideas/kernel-soundness/kernel-refinement.md` §6. The probe's artifact index is `kernel-refinement/aeneas-extraction-probe.md` §§2–4, 7–9 (notes repository, `docs/lean-kernel/`). Architecture and specifications live in `kernel/verification/README.md`, `kernel/verification/PROOF-STATUS.md`, `lab/ideas/kernel-soundness/kernel-entry-points.md`, `lab/ideas/kernel-soundness/calculus-boundary.md`, `lab/ideas/kernel-soundness/kernel-contract.md`, `lab/ideas/kernel-soundness/inductive-admission.md`, `lab/ideas/kernel-soundness/nested-inductive-metatheory.md`, and `lab/ideas/kernel-soundness/nested-inductive-consistency.md`.

## 1. Which execution and which acceptance

The theorem quantifies over finite normally returning executions of the specified fixed Aeneas extraction of the pinned Rust entry points, covering all supported incremental calls on owned `parse::Input` values and immutable cross-process products (`snapshot::Image`, artifact byte sections). In Aeneas's monad (`Aeneas.Std.Result`), every call yields `ok v` (normal return, carrying either Rust `.Ok x` or `.Err e` for fallible entry points), `fail err` (panic), or `div` (divergence). Only `ok` returns extend a finite execution prefix; panics and divergence end the modeled prefix and certify nothing there. A caller that catches an unwind from a call and goes on using the same `Input` is outside `ExecPinned`; that no caller does so is a premise on the caller (§5, run selection).

### 1.1 Concrete call alphabet and `ExecPinned`

For a build `b`, `LeapAlphabet b` contains every kernel ABI entry called by the Leap elaborator or the `leap` CLI across their supported entry points, including the in-process and worker paths. Derive and check the call-site inventory from compiler output for **both builds**, resolving indirect calls and callbacks. Record pool binding, per-call resource scopes and other host setup where they affect the enclosed calls. A missing site or a change to an inventoried operation's semantics invalidates coverage for that build. The theorem quantifies over arbitrary live interleavings of these entries and over every declaration payload and ordinary return. The inventory establishes coverage at the kernel ABI. Compiler and IPC fidelity have their own trust boundary.

The second consumer is the Lean Kernel Arena-style NDJSON export reader. Its scheduled theorem extends the first alphabet with its reader operations and covers their composition with the kernel. Kernel entry points serving neither consumer are removed after the inventory checks internal uses. M1–M4 below are proof slices. Each call constructor carries the corresponding Rust arguments and its dependent return type.

- **M1.** `Input::new`, `Input::{str_name,num_name,level,node}`, typed `declare` and `flush`. `Input.t` and `.env` are crate-private. Convenient applications, constants and successor levels at this interface are `node` or `level` calls. `parse.rs:349-357,706-743,778-799,2715-2722`, `declaration.rs:99-133,223-307`
- **Transaction calls (`M2`):** `parse::transaction::Input::{checkpoint, commit_checkpoint, rollback}` (`parse/transaction.rs:508-613`). At the pin, `commit_checkpoint(&mut self, checkpoint: &Checkpoint)` (`546`) borrows its token (retaining caller possession so a later reuse returns `Err`), whereas `rollback(&mut self, checkpoint: Checkpoint)` (`579`) consumes its token by value even on a wrong-owner refusal.
- **Query calls (`M3`):** `parse::query::Input::{whnf_under, infer_under, is_def_eq_under}` (`parse/query.rs:28-89`).
- **M4.** The module registration, ownership, entry, name routing and inspection calls of `parse/views.rs:534-868`, with `enter_root_view`; the four module artifact calls of `artifact/mod.rs:201-254`, `artifact/io.rs:17-41`; `snapshot::{path,write_bootstrap,load_bootstrap_mapped,load_bootstrap_mapped_root,freeze,thaw,thaw_root}`; root-input creation `Input::new_root`; the public row/syntax/count inspections, checking-memory notification and release. Root inputs: `parse.rs:405-410,651-691`, `snapshot.rs:138-145`, `parse/views.rs:630-641`. In every tier represent `with_limits` by projecting its enclosed calls with their actual per-thread declaring limits and cancellation observations; its generic callback is caller code. `snapshot.rs:39-46,102-145`, `snapshot/thaw.rs:39-91,130-205`, `snapshot/decode.rs:38-269`, `parse.rs:745-777,2619-2639`, `limits.rs:18-56`

```lean
namespace Leap.EndStatement
open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-- Input creation/acquisition event index; fresh even after rollback. -/
abbrev InputId := Nat

/-- Token return event and slot (two ordered checkpoint slots for a module token). -/
abbrev TokenId := Nat × Nat

/-- Concrete call alphabet; milestones `M1 ⊆ M2 ⊆ M3 ⊆ M4` are predicates `Allowed m`. -/
inductive Call where
  -- M1: core incremental declaration checking
  | newInput   (threads : NonZeroUsize)
  | strName (iid : InputId) (prefix : U32) (s : String)
  | numName (iid : InputId) (prefix : U32) (k : BigUint)
  | level (iid : InputId) (u : Kernel.level_ast.Univ)
  | node (iid : InputId) (e : Kernel.expr_ast.Node)
  | declare    (iid : InputId) (d : Kernel.declaration.Declaration)
  | flush      (iid : InputId)
  -- M2: transactions
  | checkpoint (iid : InputId)
  | commitCp   (iid : InputId) (tid : TokenId)
  | rollbackCp (iid : InputId) (tid : TokenId)
  -- M3: queries
  | whnfUnder  (iid : InputId) (params : List U32) (e : U32) (n : Usize)
  | inferUnder (iid : InputId) (params : List U32) (e : U32) (n : Usize)
  | defEqUnder (iid : InputId) (params : List U32) (a b : U32) (n : Usize)
  -- M4: module views, artifacts, snapshots, resource controls, root inputs
  | newRootInput (threads : NonZeroUsize)
  | viewOp     (iid : InputId) (op : ViewCallOp)
  | artifactOp (iid : InputId) (op : ArtifactCallOp)
  | snapshotOp (op : SnapshotCallOp)
  | inspect (iid : InputId) (op : InspectOp)
  | releaseMem (iid : InputId)
  | takeRelease (iid : InputId)

/-- Call-boundary record of one normally returning extracted call: pre-state, return value
(distinguishing `.Ok` from `.Err` for fallible entry points), post-state, and physical host
observations (emitted/acquired immutable byte buffers, file renames, nondeterministic host
choices resolving opaque library calls). No inner-bind instrumentation appears here. -/
structure CallEvent where
  call    : Call
  pre     : HostState
  ret     : CallReturn call
  post    : HostState
  hostObs : HostObs call

/-- A concrete finite prefix of normally returning calls. -/
abbrev RustPrefix := List CallEvent

/-- `ExecPinned p` holds iff `p` is generated inductively from the empty host state by
applying the fixed Aeneas-extracted Rust function for each `ev.call` to `ev.pre`, obtaining
`Aeneas.Std.Result.ok (ev.ret, ev.post)` at the recorded host choices (§5). -/
inductive ExecPinned (b : BuildIdentity) : RustPrefix → Prop where
  | nil  : ExecPinned b []
  | snoc {p ev} : ExecPinned b p → StepPinned b (endState p) ev → ExecPinned b (p ++ [ev])
```

The inductive above is `ExecPinned` of `EndStatement/Calls.lean`: one call after another from the empty host state. `KernelSound` and `M1Witnesses` are stated over it. Public calls on distinct receivers may overlap under Rust's aliasing rule. Every prefix `p` satisfying `ExecPinnedConcurrent b p := ∃ σ, ExecToConcurrent b p σ` (`Host/Concurrent.lean`, [host-interface.md](host-interface.md#overlapping-public-spans-on-distinct-receivers)) gives a run on the reference host with the same return-ordered transcript ([stateful-layer-end.md](stateful-layer-end.md#13-the-three-layers)). The serial restriction of the prefix predicate is `ExecToSerial b p σ := ExecToConcurrent b p σ ∧ SerialLog σ.log`, and `ExecToSerial.toConcurrent` is its first projection. It takes `ExecToSerial`, not the inductive above.

`HostState` comprises live input/owned-token stores, active owner identities, thread limits, and immutable products and their public I/O state. Each live input carries `isRoot`, set by its creating call (true exactly for `newRootInput`, `load_bootstrap_mapped_root`, and `thaw_root`) and changed by no later call; it is part of the `view` data of that input's state observations. A root input publishes nothing: `begin_module_artifact`, `commit_module_artifact`, `snapshot::write`, `snapshot::write_bootstrap`, and `snapshot::freeze` return an error on it before any flush, change to the input or file effect. `endState []` is the empty host; `endState (p ++ [ev]) = ev.post`. `ViewCallOp`, `ArtifactCallOp`, `SnapshotCallOp` and `InspectOp` are finite sums of the listed signatures, including the receiver ID wherever required. `CallReturn` uses each actual ABI return, including an owned handle for successful creation and an `io::Result` for files. Between boundaries allow caller-owned token/input drops, changes to external files and thread limits, and host scheduling; frame surviving kernel inputs and immutable mappings. Record those physical choices. `StepPinned b st ev` requires `ev.pre` equal to the resulting host state and the graph equation for that constructor’s **fixed** generated function in build `b` at the recorded physical host choices, returning exactly the recorded value, mutated arguments and host effects. Frame the other inputs; apply by-value moves and record fresh identities. `hostObs` includes actual file bytes read, successful destination renames and their bytes, and—where the extracted declaration map is backed by an opaque library map—the extensional physical pre/post map delta (added, replaced, and removed rows) constrained in `StepPinned` by total lookups through the extracted map’s lookup function without filtering executions, not inferred private control flow. Unsupported/missing generated bodies are extraction obligations (§5). The graph is independent of typing and of the proof of its adequacy. `Live p` holds exactly when, at each call, there are own-arena live argument slots, recursively valid handle references, Rust ABI length and representation bounds (`s.toUTF8.size ≤ Usize.max` for `strName`, `params.length ≤ Usize.max` for queries, and canonical `UniverseArgs`), actual caller possession of tokens, Rust borrows and immutable mapped backing. It does not require closed terms, matching top tokens or successful checks. `kernel/README.md:44-56`, `X/lean/Kernel/Funs.lean:41187-41199,43773-43787`

### 1.2 Call-boundary observations and embedded settlements

Let `drained(r) := ¬r.transaction_failed ∧ r.jobs.isEmpty` (an input holds no worker handle between calls: a flush settles every job it dispatches before it returns). For a returned query or `checkpoint`, `Ok` or (`Err` and `drained(post)`) identifies a successful opening flush: failure either propagates prior poison or sets it, and after success the remaining code neither queues checks nor sets poison. This equivalence is specific to those calls. `declare` also calls `transaction_result`. `commit_checkpoint` checks ownership first, and a wrong-token error can leave a drained input unchanged. `rollback` deliberately ignores the join’s verdict. `parse.rs:2544-2595,2711-2732,2739-2747`, `declaration.rs:223-245`, `parse/transaction.rs:175-204,492-613`, `parse/query.rs:28-89`

For artifact **begin/import** let `opens(ev)` be the conjunction on pre-state and arguments: direct imports are installed, non-self, and match hash/toolchain; input is ready, outside a module, registered module name matches, and declaration/owner counts agree. Begin additionally requires a non-root input. Import additionally requires matching section digest and a bounded, valid manifest prefix (magic/version, toolchain, provenance tag, module name and ordered direct names/hashes). These are the pinned pre-checkpoint tests. After they pass, an error with `drained(post)` retains the first successful opening settlement, even if temporary frames were subsequently rolled back. A failed preflight, including a hash mismatch on an already drained input, gives no such barrier. Artifact **commit/rollback** uses the supplied owner pair and surviving stack, as in the table. No semantic claim requires deciding whether discarded inner jobs passed. `artifact/mod.rs:39-42,143-163,187-240,242-302,318-357`, `artifact/manifest.rs:58-89`, `parse/views.rs:919-921`

Write `installed(q,h,t) := ∃ r, pre.registry[q] = some r ∧ (r.hash,r.toolchain) = (h,t)`. Then `opens(e) ↔ (e.call is begin(m) or import(m,b,h)) ∧ (for begin: ¬pre.isRoot) ∧ ready(pre) ∧ pre.currentModule = none ∧ pre.nativeName[m.index] = some m.name ∧ pre.declCount = pre.ownerCount ∧ (∀ (q,d) ∈ m.direct, q ≠ m.index ∧ installed(q,d,m.toolchain)) ∧ (for import: digest(b) = h ∧ ∃ tag end, manifestPrefix(b,0,end) = (magic,version,m.toolchain,tag,m.name,orderedDirectNamesAndHashes) ∧ tag ∈ {Source,StandIn,StockBootstrap})`. `manifestPrefix` consumes only the bounded header with the pinned field widths, UTF-8 names and ordered direct count; later replay can fail.

`declare` queues a check and dispatches no worker; a flush dispatches and settles. A snapshot destination rename is a host publication. Bare `(ret, Input)` cannot distinguish every such publication; the boundary graph includes the host file effect. A theorem about private worker successes or other inner settlements with identical observable effects would need a different observation surface. `parse.rs:1818-1822,2544-2595,2739-2817,3500-3605`, `snapshot.rs:63-114`

### 1.3 History fold (`Journal`) and compulsory observations (`observations`)

Use `scan [] = (empty, [])` and `scan (p ++ [e]) = (s′, os ++ [boundary(e)] ++ extra ++ current(p.length,e.post,s′))`, where `(s,os) = scan p` and `(s′,extra) = advance(s,e)` by the following cases. `journal` and `observations` are its projections. Erase dropped caller handles before advancing the next input operation; preserve prior observations and immutable products. `current(p.length,e.post,s′)` records the event index `p.length` and `e.post`, containing one state per live input and one observation per saved frame, each with its own captured physical cut. IDs are `(creation event, introduction event, row ordinal)`; use the public-role ordinal of §3.2 for inductive rows and retain the independent writer origin/address on import. Each fresh submission records its caller-supplied fields, the pre-call arenas, submission view and the ordered `H ++ Q` predecessor. Its row payload records the extensional physical pre/post map changes, including replacement and deletion: use the actual block/address order where available, and otherwise enumerate present expected roles in the fixed public role order followed by remaining changed keys in a fixed structural order; compare against the entire expected block in the conclusion, detecting all omissions, replacements and extras independently of enumeration, and never delete the submission or filter the execution on a missing match. Flags used to classify fresh declarations come from the argument. A boundary record exists even when no input survives. The journal reads physical status, registry and masks; a frame saves only journalled view data. A view generation or name reservation is distinct from an installed row. `parse/views.rs:118-181,223-287`, `declaration.rs:136-163,223-245`

| Call-boundary event | Effect on `journal` and compulsory `Obs` entries emitted |
| --- | --- |
| `newInput` / `newRootInput` (normal return) | Creates fresh `iid` with settled history `H = seed` and empty `Q` (`isRoot = true` for `newRootInput`). The current-state observation records the seed. |
| `declare` | On fresh `Ok` (none of the submitted former/constructor or ordinary member keys present at entry) append the original block and delta to `Q` and emit a fresh receipt; record inline/flagged completions provisionally. Otherwise `Ok` emits a duplicate receipt for the pre-existing occurrences; require full membership and zero installation delta. An `Err` retains `H` and the saved frames, leaves any working debris uncertified and reflects post-state poison. On a root input a `declare` outside a view, and a fresh one with a submitted key at the exact key of a protected spelling, return `Err` with the input unchanged and not failed. `declaration.rs:223-307`, `declaration/identical.rs:377-464,469-493` |
| `flush` (`Ok`) | Moves the entire ordered suffix `Q` into `H`, clearing `Q`; emits a settled-state observation for `H` (every fresh safe member now owes its judgment at its own predecessor). On `Err`: sets `failed`, leaves `H` unchanged, emits retained-prefix observation for `H`. |
| `checkpoint` / `commitCp` / `rollbackCp` | Promote `Q` in order on an opening settlement (§1.2); push a mark only on successful open. Successful commit promotes and pops the top mark, restoring a closing module’s partial definitions. Successful rollback restores that mark, discards `Q`, clears failure and drops scratch copy reservations; earlier raw syntax handles survive even if their reservation does not. A refused plain commit/rollback leaves the active frame, but rollback moves the supplied token even on refusal. A commit that would close a root input's view is refused like a wrong token, before any flush. `parse/transaction.rs:535-613`, `parse/views.rs:150-181` |
| `whnfUnder` / `inferUnder` / `defEqUnder` | On `Ok` (or `Err` with `!post.transaction_failed ∧ post.jobs.isEmpty`): settles `Q` into `H` and emits a settled-state observation; on `Ok`, also emits a query observation anchored at that post-flush `H`, captured operands in the pre-call arena (preserved unchanged in the post-call arena), and the result in the post-call arena. On flush `Err`: leaves `H` intact, emits no query observation. |
| Artifacts | Begin/import promote the prior suffix on the first retained opening settlement (§1.2). Successful begin saves publication then module marks. Successful commit promotes the module suffix, records its byte delta/registry, pops both marks and emits the returned section. Successful import appends its replay occurrence and installation delta with exact bytes, module/dependency plan and addresses. Explicit rollback restores the outer mark. Commit error before owner match leaves the stack intact; after match the error cleanup restores the publication mark. Read actual surviving owners on return, including by-value loss of the token. A failed import contributes no replay. `artifact/mod.rs:201-254,256-302,318-357` |
| Snapshots | A successful bootstrap or `thaw`/`thaw_root` load starts a new epoch with the exact acquired image or immutable `Arc<Frozen>` base (`isRoot = true` for `load_bootstrap_mapped_root` and `thaw_root`). On an actual destination rename (or successful `freeze`, which consumes a quiescent non-root input outside a module and preserves its tables, unowned rows, base modules, and all named native module identities without binary encoding), emit the writer's projection of `H ++ Q` at quiescence, including inline-only or already internally joined suffixes without an explicit flush; that product owes their ordered judgments. `write_bootstrap` borrows its input; keep its caller journal unchanged. `path` alone computes a path. `parse.rs:692-705`, `snapshot.rs:39-46,63-145`, `snapshot/thaw.rs:39-91,130-205` |
| Builders, views, inspection, limits, memory | Preserve `H,Q` and marks. A builder returns the live slot containing precisely the supplied constructor; a row/syntax inspection returns the captured cell, a count its actual size, a view result its selected structural key/identity or current generation. Registration, mask, routing and memory operations obey their own field updates. In particular direct module entry has no flush; a minted copy may still have no row. `enter_root_view` returns `Err` on a non-root input; `enter_module`, which returns `Err` on a root input, is compiled only for tests. On a root input `enter_root_view(m, …)` is the counterpart of `enter_module`: it needs `ready(pre) ∧ pre.nativeName[m] = none` besides the conditions of module entry (and empty `jobs` when the mask is nonempty), and applies the supplied partial-axiom mask. Inside a view of a root input `declaration_name` also mints a copy for a free protected spelling, and in any active view it relocates a declaration (other than a visible duplicate or a name containing `_leap_copy`) under the longest proper prefix copied in the current view so constructors of a copied inductive stay inside its namespace. The protected spellings are `fixedSpellings` together with the names an artifact keeps fixed (the reserved shapes and quotient names, literal support and the named reductions), 50 in all (`synthetic::is_protected`, `builtins::fixed_artifact_name`). A physical row inspection never certifies a pending job. `parse/views.rs:534-569,574-687,689-868`, `parse.rs:745-799,2619-2639`, `synthetic.rs:40-47` |

The fold is total on boundary data. Use an explicit discrepancy value with a compulsory failing structural obligation for missing IDs, incompatible frame effects or a missing mandatory delta. A prefix with no live inputs still records actual file products. A successful freeze moves the input into its in-memory product. A refusal returns the owned input with its rewind floor and journal. The implementation proof must account for each error exit after an earlier table may have been sealed. A thaw borrows the frozen handle and creates a fresh epoch with the producer’s row roles, numeric handles and its own mutable suffix. The frame covers sibling thaws, handle clones and drops, and renewal of decode caches. Shared effects require a serialization argument at the invocations that observe them. On poisoned inputs preserve the last settled cut; the extra working suffix need not form complete blocks.

## 2. Reading Rust syntax into `Metalean`

The least finite-derivation relation reads the actual name, universe and expression cells at the call, including the `Const` level vector. `expr_ast.rs:8-21`, `level_ast.rs:4-10`, `term.rs:241-243,281-283,471-496` Its output is the core syntax of `M/Syntax/Expr.lean:57-113`, including saturated inductive/quotient heads. `keys`, `levels` and `nodes` below are exactly the captured physical arena cells at the supplied index, or `none` outside its extent; mapped cells use the fixed byte-format equations. For declarations use the pre-call arenas for submitted syntax and the post-call delta/arenas for installed syntax. Named applications, literals and selectors use the derived terms of `lab/ideas/kernel-soundness/calculus-boundary.md:25-65`; no evaluator or unverified name table supplies a logical meaning.

### 2.1 Names, occurrences, and role-coordinate bindings

```lean
/-- Cell values use the represented UTF-8 string and exact nonnegative BigUint value. -/
inductive NameKeyDenotes (keys : Nat → Option Kernel.env.NameKey) : U32 → Lean.Name → Prop where
  | root {n}     : keys n.val = some .Root → NameKeyDenotes keys n .anonymous
  | str  {n p s m} : keys n.val = some (.Str p s) → NameKeyDenotes keys p m →
                     NameKeyDenotes keys n (.str m (stringContents s))
  | num  {n p k m} : keys n.val = some (.Num p k) → NameKeyDenotes keys p m →
                     NameKeyDenotes keys n (.num m k.toNat)

/-- Unique identity of a live installed row occurrence across epochs, rollbacks, and copies. -/
structure Occurrence where
  epoch      : InputId
  eventIdx   : Nat
  rowInBlock : Nat
  deriving DecidableEq

/-- Undecorated public logical coordinate in `E : Env ζ`: identifies the exact entry head and
component ordinal, without decorations (`onlyProp`, `Perm`) that could bypass injectivity. -/
inductive RoleCoord {ζ : Sigs} : Type where
  | const    (kind : ConstKind) (nlevels : Nat) (η : Head ζ (.const kind nlevels))
  | ind      {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
  | ctor     {ι : IndSig} (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s))
  | recr     {ι : IndSig} (η : Head ζ (.inductive ι)) (s : ι.SortIdx)
  | quotTy   (η : Head ζ .quot)
  | quotMk   (η : Head ζ .quot)
  | quotLift (η : Head ζ .quot)
  | quotInd  (η : Head ζ .quot)

/-- Per-inductive-block public decoration data (one fixed set per `η : Head ζ (.inductive ι)`,
shared coherently across all constructors and recursors of that block). -/
structure IndBlockDecor {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι)) where
  ctorPerm  : (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) → Perm (ι.allCtorArity s c)
  srcFields : (s : ι.SortIdx) → (c : Fin (ι.allNctors s)) →
              Ctx ζ ι.nlevels ι.nparams (ι.nparams + ι.allCtorArity s c)
  onlyProp : Bool       -- elimination convention of the mutual package
  -- §3.2 requires the typed exchanges and true public field/IH orders for these data.

/-- `pre` includes the known private seed, including through a loaded base. -/
structure BindingTable {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) where
  resolve   : U32 → Option Occurrence                       -- structural placements in the captured read scope
  coord     : Occurrence → Option (RoleCoord (ζ := ζ))      -- public logical coordinate of each safe occurrence
  indDecor : ∀ {ι} (η : Head ζ (.inductive ι)), Option (IndBlockDecor E η)
  -- Role-coordinate injectivity: distinct live safe occurrences never share a public coordinate,
  -- and no public occurrence ever binds to the private `PUnit` seed head `ηU := Head.here.map pre.sigs`.
  coordInj  : ∀ o₁ o₂ rc, coord o₁ = some rc → coord o₂ = some rc → o₁ = o₂
  seedPriv : ∀ o rc, coord o = some rc → rc.entryIndex ≠ ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position
  support  : Lean.Name → Option Occurrence   -- designated structural binding at this cut

structure World where
  ζseed ζ : Sigs
  seedEnv : Env ζseed
  E : Env ζ
  seedFromPUnit : Env.Prefix punitEnv seedEnv
  aboveSeed : Env.Prefix seedEnv E
  atScope : ReadScope → BindingTable E (seedFromPUnit ≫ aboveSeed)
```

`entryIndex` is the position of the underlying head for every role constructor; seed privacy covers constructor and recursor roles too. `ReadScope` is the captured epoch/event, arena, routing, visibility mask and package stage. All `atScope` tables at the same completed world share the same `coord` and block decorations. A view-only call may change `resolve` and `support` at the same logical cut. `resolve` is exactly the graph from captured arena name slots (via `NameKeyDenotes`) to permitted structural placements in the captured predecessor/stage, not a fresh display lookup. For each fixed spelling `k`, `support k = some o` exactly when `o` occupies a permitted, installed and visible row in this scope, `NameKeyDenotes` reads its receiver-side key as `k`, and the captured route for `k` selects that same key. Otherwise `support k = none`. Import may renumber a key while preserving its decoded components. Prove that the implementation’s `Known` selection and emitted constructors denote those coordinates; declaration references in older bodies retain their original binding. `Realizes` ties both graphs and the domain of `coord` to the catalogue; each public package has exactly its §3.2 decoration. Distinguish a copied row from its original even when both occur in the same judgment. `env.rs:85-99,539-579`, `nbe.rs:1227-1255,3951-3978`, `parse/views.rs:552-569,689-855`, `M/Checker/Value/RawSound.lean:65-69`, `M/Syntax/Sig.lean:73-98,287-291`

For a scope `s`, `slot(o)` is the physical name slot of the receiver placement, and `key(s,n,k) := NameKeyDenotes s.arenas.keys n k`. Take `rows(s)` from the actual pre-call installed map restricted to the recorded predecessor plus the allowed provisional members, or from the corresponding completed cut or saved mark. Assign occurrences by §1.3 and §3.2, including the recorded source-to-receiver addresses for replay. Define `member(s,o)` by membership of that row in this physical catalogue at that stage. Read its effective flags/kind through the recorded mask. For submitted source, use its already resolved structural slots and the submission visibility test; for references in a previously bound body, preserve the introducing occurrence through the actual scope embedding. In the effective physical catalogue a masked partial definition has its unsafe-axiom presentation at the same key. The lookup equations are required for every represented scope, using physical data independent of `B`:

```lean
BindingTableAt s B :=
  (∀ n o, B.resolve n = some o ↔
    ∃ k, key(s,n,k) ∧ member(s,o) ∧ key(s,slot(o),k) ∧ structurallyInScope(s,o)) ∧
  (∀ k o, B.support k = some o ↔
    k ∈ fixedSpellings ∧ member(s,o) ∧ key(s,slot(o),k) ∧ visible(s,slot(o)) ∧
    route(s,slot(o)) = slot(o) ∧ stageAllowsBinding(s,o))
```

Here `stageAllowsBinding` includes predecessor rows and, for the forming block, no new roles in the predecessor, just families in F, also constructors in C, also recursor constants in R₀, and the installed public members at completion. `structurallyInScope(s,o)` is this stage test and visibility of the bound slot at its source capture; for syntax transported from an earlier row use its recorded binding there and its image under the actual placement map. For a source handle already bound to a copy this tests the copy’s physical key directly. It never consults the current winner of its display name. Every `TypedRead` and `ExprDenotes` in a declaration, constructor, rule or query uses `W.atScope s` at its specified capture, with `BindingTableAt s (W.atScope s)` as a conclusion of realization at that cut or stage. All members of a stage share its table and block decoration. Use the per-role masks of §3.2 for permission to compute. `visible` is membership of the row owner in the captured import closure, including the current module, or the absence of a restricting view or owner. `route` is the captured module selection with identity on missing routes, including scratch reservations. `fixedSpellings` is exactly the set of structural component sequences independently looked up by the fourteen `Known` slots, the remaining reserved-signature and quotient prerequisites (`True`, `Bool`, `Eq`, `Nonempty`, `Iff`, `Quot`, `Quot.mk`) and the four binder gadgets: the kernel's one registry `synthetic::SPELLINGS`, 25 distinct spellings (`synthetic.rs:16-33` at `fd7185ea7f`; in Lean `fixedSpellings` of `theory/SessionTheory/Heads.lean`, tied to the registry by `Layered.Check.fixedSpellings_registry`). With the fixed artifact names the kernel protects 50 names (the test `protected_names_are_the_spellings_and_the_fixed_artifact_names` of `synthetic.rs`). The set is fixed independently of the installed names; installation changes only which of its keys resolve. The two graphs return `none` exactly where there is no matching row. Safe reading additionally needs the actual safe coordinate; an unsafe or partial placement has none. In particular the keys of two distinct axioms, the installed `False` former and a literal constructor remain distinguishable even if their types would permit another reading.

### 2.2 Universes (`RawUnivDenotes` and `UnivDenotes`)

```lean
/-- Raw ordered universe-tree reading under a duplicate-free parameter vector `ps` (`ps.Nodup`).
Preserves exact tree syntax for source comparison and nested specialization keys
(`level_ast.rs:4-10`, `M/Level/Raw/Basic.lean:15-28`). -/
inductive RawUnivDenotes (levels : Nat → Option Kernel.level_ast.Univ) (ps : List U32)
    (hnodup : ps.Nodup) : U32 → RawLevel ps.length → Prop where
  | zero  {l}     : levels l.val = some .Zero → RawUnivDenotes levels ps hnodup l .zero
  | param {l p} {i : Fin ps.length} :
      levels l.val = some (.Param p) → ps[i] = p →
      RawUnivDenotes levels ps hnodup l (.param i)
  | succ  {l a u} : levels l.val = some (.Succ a) → RawUnivDenotes levels ps hnodup a u →
                    RawUnivDenotes levels ps hnodup l (.succ u)
  | max   {l a b u v} : levels l.val = some (.Max a b) →
      RawUnivDenotes levels ps hnodup a u → RawUnivDenotes levels ps hnodup b v →
      RawUnivDenotes levels ps hnodup l (.max u v)
  | imax  {l a b u v} : levels l.val = some (.IMax a b) →
      RawUnivDenotes levels ps hnodup a u → RawUnivDenotes levels ps hnodup b v →
      RawUnivDenotes levels ps hnodup l (.imax u v)

/-- Calculus universe reading: projects the raw tree into `Metalean.Level ps.length`
(extensional equality at every natural valuation, `M/Level/Quot/Basic.lean:16-50`). -/
def UnivDenotes (levels : Nat → Option Kernel.level_ast.Univ) (ps : List U32) (hnodup : ps.Nodup)
    (l : U32) (u : Level ps.length) : Prop :=
  ∃ r, RawUnivDenotes levels ps hnodup l r ∧ u = ⟦r⟧
```

Both `RawUnivDenotes` and `UnivDenotes` are strictly functional (because `hnodup : ps.Nodup` pins `i : Fin ps.length` uniquely).

### 2.3 Let-bearing local telescopes (`LocalTele`) and `ExprDenotes`

Read every binder annotation. Preserve let syntax in the result, using the simultaneous substitution of local definitions in judgments about dependent selectors. A plain type-only context loses the meaning of `A` in `let A : Type := S; fun x : A => Proj S 0 x`. `M/Syntax/Expr.lean:321-341`, `M/Typing/Defs.lean:203-208`, `lab/ideas/kernel-soundness/calculus-boundary.md:106-109`

```lean
/-- Local telescope with genuine variables (`snocVar`) and local definitions (`snocLet`),
mapping `n` source binders into a variable-only `Metalean` context `toCtx : Ctx ζ ℓ 0 m`
via the simultaneous let-substitution `letSubst : Subst ζ ℓ n m` (`lab/ideas/kernel-soundness/calculus-boundary.md:108`). -/
inductive LocalTele (ζ : Sigs) (ℓ : Nat) : (n m : Nat) → Type where
  | nil     : LocalTele ζ ℓ 0 0
  | snocVar {n m} (Ξ : LocalTele ζ ℓ n m) (A : Expr ζ ℓ n) : LocalTele ζ ℓ (n + 1) (m + 1)
  | snocLet {n m} (Ξ : LocalTele ζ ℓ n m) (A v : Expr ζ ℓ n) : LocalTele ζ ℓ (n + 1) m

def LocalTele.letSubst : LocalTele ζ ℓ n m → Subst ζ ℓ n m
  | .nil           => Fin.elim0
  | .snocVar Ξ _   => Subst.lift Ξ.letSubst
  | .snocLet Ξ _ v => Subst.extend Ξ.letSubst (v.subst Ξ.letSubst)

def LocalTele.toCtx : (Ξ : LocalTele ζ ℓ n m) → Ctx ζ ℓ 0 m
  | .nil           => .nil
  | .snocVar Ξ A   => Ξ.toCtx.snoc (A.subst Ξ.letSubst)
  | .snocLet Ξ _ _ => Ξ.toCtx
```

`denoteCoord E B rc us` has exactly the following clauses. A missing decoration or incorrect level arity gives `none`; in-range vectors use their entries in order. `HeadSpec.term` closes the saturated body by λ over its telescope. `M/Checker/Value/PartialHead.lean:149-161`

- An ordinary constant reads as `.const η ls`. A former reads as `(indHeadSpec E η s ls).term`. A constructor reads as `(ctorHeadSpec E η s c ls (d.ctorPerm (.inl s) c) (d.srcFields (.inl s) c){ls}).term`. `M/Checker/Value/PartialHead.lean:707-715,773-790`
- A recursor takes the block levels, prefixed by the motive level unless `onlyProp`, in which case the motive level is zero. `recrHeadSpecWithPerm` denotes the **specified syntax**: λ over the public telescope of §3.2, then the saturated `.recr η s ls l` at its parameters, motives, adapted minors, indices and major. Each core minor adapter is λ over positional fields and IHs followed by the public minor applied to those variables in public field and IH order, including each auxiliary specialization. `recrHeadSpec` itself uses canonical order. `M/Checker/Value/PartialHead.lean:918-937`, `M/Syntax/Inductive/Recursor.lean:709-725`, `lab/ideas/kernel-soundness/inductive-admission.md:242-252`
- For each quotient coordinate map `HeadSpec.term` over `quotHeadSpec E η kind us`, with arities 1/1/2/1 for type/mk/lift/ind. `M/Checker/Value/PartialHead.lean:967-1013`

Write `C(k,us)` for the partial composition `B.support k >>= B.coord >>= (fun rc => denoteCoord E B rc us)` at this world. Interpret the following as syntax equations in `Option`, propagating a missing head only when used. `N(0)=C(Nat.zero,[])`, `N(k+1)=C(Nat.succ,[]) (N(k))`; the Nat roles in a certified Nat package are its actual family and constructors 0/1. `L([])=C(List.nil,[0]) C(Char,[])`; `L(c::cs)=C(List.cons,[0]) C(Char,[]) (C(Char.ofNat,[]) (N(c.toNat))) (L(cs))`; `S(text)=C(String.ofList,[]) (L(text.toList))`. Juxtaposition builds `.app`; characters are Unicode scalars in order. For each admitted literal prove its expansion has the type at the actual `Nat` or `String` coordinate, respectively. There is **no kind restriction** on the String/List/Char support coordinates in these syntax equations. Axiom-backed `List`, `List.nil`, `List.cons`, `Char` and `Char.ofNat` read by `.const`; a constructor-headed `String.ofList` can use them. Rust’s admission gate tests safe signatures and the `ofList` body shape. Its evaluator can separately check a literal’s own expansion. `Expr.strLit` is a derived specialization only under its stronger head witnesses and typed β-equations. `term.rs:67-83`, `builtins.rs:164-184`, `parse.rs:2489-2512`, `nbe/string_schema.rs:13-63,108-208`, `nbe.rs:3882-3913,3942-3948`, `M/Checker/Acceleration/Literal.lean:119-134,148-164`

```lean
def liftFree (φ : U32 → Option (Var n)) := fun f => (φ f).map Fin.castSucc
/-- Declarative structural reading of a Rust `Expr` handle `e` under duplicate-free universe
parameters `ps`, let-bearing local telescope `Ξ : LocalTele ζ ps.length n m`, and optional
query free-variable map `φ : U32 → Option (Var n)` (empty for all declarations). -/
inductive ExprDenotes {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {pre : punitEnv.as ⟶ E.as}
    (B : BindingTable E pre)
    (nodes : Nat → Option Kernel.expr_ast.Node)
    (levels : Nat → Option Kernel.level_ast.Univ)
    (ps : List U32) (hnodup : ps.Nodup) :
    {n m : Nat} → LocalTele ζ ps.length n m → (U32 → Option (Var n)) →
    U32 → Expr ζ ps.length n → Prop where
  | bound {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ e} {idx : U32} (hlt : idx.val < n) :
      nodes e.val = some (.Bound idx) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.var ⟨n - 1 - idx.val, by omega⟩)
  | free {Ξ φ e fv v} :
      nodes e.val = some (.Free fv) → φ fv = some v →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.var v)
  | sort {Ξ φ e l u} :
      nodes e.val = some (.Sort l) → UnivDenotes levels ps hnodup l u →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.sort u)
  | const {Ξ φ e cname us ls occ rc t} :
      nodes e.val = some (.Const cname us) →
      B.resolve cname = some occ → B.coord occ = some rc →
      List.Forall₂ (UnivDenotes levels ps hnodup) us.toList ls →
      denoteCoord E B rc ls = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | app {Ξ φ e f a f' a'} :
      nodes e.val = some (.App f a) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ f f' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ a a' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.app f' a')
  | lam {Ξ φ e t b t' b'} :
      nodes e.val = some (.Lam t b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.lam t' b')
  | pi {Ξ φ e t b t' b'} :
      nodes e.val = some (.Pi t b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocVar t') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.forallE t' b')
  | letE {Ξ φ e t v b t' v' b'} :
      nodes e.val = some (.Let t v b) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ t t' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ v v' →
      ExprDenotes E K B nodes levels ps hnodup (Ξ.snocLet t' v') (liftFree φ) b b' →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e (.letE t' v' b')
  | natLit : nodes e.val = some (.Nat k) → N E B k.toNat = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | strLit : nodes e.val = some (.Str s) → S E B (stringContents s) = some t →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t.wkClosed
  | proj {ι : IndSig} {η : Head ζ (.inductive ι)} {Ξ φ e owner idx s s' occ sSort c hi ls v ps_raw fieldIdx d} :
      nodes e.val = some (.Proj owner idx s) →
      B.resolve owner = some occ → B.coord occ = some (.ind η sSort) →
      B.indDecor η = some d → (∀ c' : Fin (ι.nctors sSort), c' = c) →
      (hlt : idx.val < ι.allCtorArity (.inl sSort) c) →
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx.val,hlt⟩) →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ s s' →
      -- Side typing evaluated in `Ξ.toCtx` under `Ξ.letSubst` (`lab/ideas/kernel-soundness/calculus-boundary.md:59,108`):
      E[Ξ.toCtx] ⊢[K] s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim →
      StageOwnerOK K η →
      TelescopeProjOK E η (Head.here.map pre.sigs) sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx.val, hlt⟩ →
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e
        (canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v ps_raw fieldIdx s')
```

Use `K = .all` on completed worlds and the §3.2 rule set during formation. `StageOwnerOK K η` means all head rules are permitted at `η` (automatic in a completed world; excludes the new head in F/C/R₀). Obtain the private-stage generic certificate for an older owner by transport from the predecessor, with receiver typing under `K`. `splitFields` splits the positional `Fin (ordinary + recursive)` at the ordinary count. `hi : IsEmpty (Fin (ι.nindices sSort))`. `TelescopeProjOK` is a receiver-independent, level-substitution-stable calculus `Prop` defined over `GenericProjOK`: it requires `GenericProjOK E η (Head.here.map pre.sigs) sSort c hi ls v fieldIdx` for the selected field (unique constructor, legal elimination, typed canonical motive, its case equality, and `GenericProjOK` for earlier fields used in its own type) **and** requires `GenericProjOK` at the corresponding positional field index for every earlier public field `f < idx.val` whose binder syntactically occurs anywhere in the remaining public constructor telescope `(f + 1 .. arity)` of `d.srcFields (.inl sSort) c`—matching `projection_type(..., check = true)` (`nbe.rs:5246-5288`, where `pi_uses_binder` tests exact syntactic occurrence in the remaining telescope and enforces `is_prop_type` when `prop = true`, while `u_f ≤ I.level` certifies all fields when `prop = false`) and stock Lean 4's kernel with zero Rust or Metalean change. It contains no Rust-inferred type, cache bit or computed checker result. `canonicalProjTerm` is explicit recursor syntax. `M/Checker/Value/Projection.lean:1485-1503,1733-1769`, `nbe.rs:5246-5288`

For fixed `E,K,B,nodes,levels,ps,hnodup,Ξ,φ` abbreviate the final two arguments of `ExprDenotes` by `R`, and write `σ := Ξ.letSubst`. Define `TypedRead R h r T := R h r ∧ (E[Ξ.toCtx] ⊢[K] r.subst σ : T) ∧ ∀ r′, R h r′ → (E[Ξ.toCtx] ⊢[K] r.subst σ ≡ r′.subst σ : T)`. Require this universal clause for each typed reading certified below, including signatures, bodies and successful query results. Untyped `App (Sort 0) (Sort 0)` has a structural reading and need not have a typed reflexivity proof. Projection-free readings in a fixed scope are syntactically functional. Selector congruence and level uniqueness do not follow for these readings from the cited lemmas, which require well-formedness and typed premises: a proof lifts them through these constructors, local definitions and transport. `M/Metatheory/Unique.lean:151-156`, `M/Metatheory/Injectivity.lean:34-46`, `M/Checker/Value/Projection.lean:1896-1909,2357-2369`

## 3. Declarations, inductive blocks, and `Realizes`

### 3.1 Ordinary declarations, quotients, flagged rows, and duplicates

`SafeDecl(d) := ¬d.unsafe_ ∧ ¬d.partial` for installed rows (`env.rs:85-93`). Define `StepDecl captured rows W₀ W₁` by cases on the **submitted** variant/flags. Require fresh expected member keys, actual physical name/level/flag/kind and ordered membership equality, preserved old bindings under the prefix embedding and exactly the new bindings stated here. Assign a reserved role only to a row at its prescribed exact key with the required shape and signature. Read independently named prerequisites through §2.1 `support` in their predecessor or formation stage. Compare terms in the captured and installed arenas as decoded structural trees, preserving raw universe order. A displayed existential typing includes `TypedRead` at the same type. All captured universe vectors use the caller’s actual ordered structural names. `declaration.rs:61-134,166-189,223-307`

- **`Declaration::Axiom { signature, unsafe_: false }`:** `signature.params.Nodup`, stored `d.ty` equals submitted `signature.ty`, `ExprDenotes E₀ .all B₀ … d.ty A`, `∃ u, E₀[.nil] ⊢ A : .sort u`; extends `E₀` by `Entry.axiom A` (`M/Typing/Env/Defs.lean:22-24`) and binds the new occurrence to `.const .axiom ps.length Head.here`.
- **`Declaration::Definition { signature, value, hints, safety: Safe }`:** `signature.params.Nodup`, stored `d.ty` and `d.kind.value` equal submitted `signature.ty` and `value` (preserving `hints` as metadata), `ExprDenotes E₀ .all B₀ … d.ty A`, `ExprDenotes E₀ .all B₀ … value v`, `∃ u, E₀[.nil] ⊢ A : .sort u`, `E₀[.nil] ⊢ v : A`; extends `E₀` by `Entry.def A v` (`M/Typing/Env/Defs.lean:31-34`) and binds the new occurrence to `.const .def ps.length Head.here`.
- **`Declaration::Theorem { signature, value }` and `Declaration::Opaque { signature, value, unsafe_: false }`:** `signature.params.Nodup`, stored `d.ty` equals submitted `signature.ty`, `d.kind = Kind::Opaque`, `ExprDenotes E₀ .all B₀ … d.ty A`, and **using the submitted `value` captured at submission before erasure** (`declaration.rs:279-292`), `ExprDenotes E₀ .all B₀ … value v`, `∃ u, E₀[.nil] ⊢ A : .sort u` (with `u = .zero` for `Theorem`), `E₀[.nil] ⊢ v : A`; extends `E₀` by `Entry.opaque A` (`M/Typing/Env/Defs.lean:26-29`, justified by witness `v`) and binds the new occurrence to `.const .opaque ps.length Head.here`.
- **`Declaration::Quotient { signature, kind }` (`quotient.rs:17-125`, root handling at `:44-70`):** binds the submitted primitive at its own step: type before ctor, ctor before either eliminator. On a non-root input the submitted key is the exact key of the primitive's name, and the prerequisites `Eq`, `Quot` and `Quot.mk` are read through §2.1 `support`. On a root input the submitted key is one whose display name is the primitive's name, and each prerequisite is the row the root's captured view routes that spelling to, a copy where the view has one (the root's own, when it declared the name) and the exact key otherwise; `B.support` is defined as on every input and never returns a copy. On either input the `Quot` so read (needed by every kind but `"type"`) and the `Quot.mk` so read (needed by the eliminators) are installed, visible, safe primitives of those kinds, and the `Eq` so read is an installed, visible, safe predecessor inductive, alone in its block and not nested, with one universe parameter, two parameters, one index and one safe constructor of no fields, and with the canonical former and constructor types. This anchors `ηEq : Head ζ₀ (.inductive Eq.sig)` with `(E₀.get ηEq).block = Eq.block`. For `"type"` (`Quot`), extends `E₀` by `Entry.quot ηEq` (`M/Typing/Env/Defs.lean:36-38`), binds the new occurrence to `.quotTy Head.here` and checks the canonical `Quot` type formula; for `"ctor"`, `"lift"`, `"ind"`, extends `B` at the `ηQuot` head of the `Quot` occurrence so read, whose `(E₀.get ηQuot).eqHead` is that same `ηEq`, with `.quotMk`/`.quotLift`/`.quotInd`, matching the four canonical signature formulas of `lab/ideas/kernel-soundness/inductive-admission.md:279-298` at the keys so read, and their core quotient computation rules, each between components of one `ηQuot` head. The calculus's rule names nothing: `EntryWF.quot` asks only for the block equation at the given head, and an environment may hold several quotient entries, so a quotient over a root's own `Eq` is an instance of it (`M/Syntax/Env.lean:24`, `M/Typing/Defs.lean:289-337`).
- **Flagged rows.** Match the fresh flagged source and installed mixed rows structurally, retaining original kinds and flags under any partial mask. Add no logical head/rule; fresh `MutualDefinitions` with `Safety::Safe` is refused. An all-present group follows the duplicate branch. `parse.rs:1775-1791,1813-1817`, `declaration.rs:310-338`, `parse/views.rs:642-678`
- **Duplicates.** A successful duplicate acknowledges the existing members with their pre-call status under the following equations.

Let `P` be the pre-call effective physical map, indexed by the submitted structural keys, with the old occurrences, statuses and retained identity records. All signature, value and level comparisons below are equality of raw ordered trees in the live arenas (same constructor, leaf data, name slots and ordered children; no level normalization or conversion). For a single row use these equations:

```lean
sigEq s r := s.name = r.name ∧ s.params = r.params ∧ tree(s.ty) = tree(r.ty)
formerEq(P,b,i) := let r := P[i.signature.name]; sigEq i.signature r ∧ ¬r.partial ∧
  ∃ nested recursive reflexive, r.identity = some (Inductive b.params i.indices (names i.constructors)
                                         (names b.types) nested recursive reflexive i.unsafe)
ctorEq(P,b,i,c) := let r := P[c.signature.name]; sigEq c.signature r ∧ ¬r.partial ∧
  constructorFields(r) = some (i.signature.name,b.params,c.fields,c.unsafe)
single d r := sigEq d.signature r ∧ match d with
  | axiom _ u       => r.kind = Axiom ∧ r.identity = none ∧ (r.unsafe,r.partial) = (u,false)
  | definition _ v h s => ∃ w, r.kind = Definition w h ∧ tree(v) = tree(w) ∧ flags(r) = flags(s)
  | theorem _ v     => r.kind = Opaque ∧ flags(r) = (false,false) ∧
      ((∃ w, r.identity = Body w true ∧ tree(v) = tree(w)) ∨
       (∃ f, r.identity = Theorem f ∧ fingerprint(P,v) = some f))
  | opaque _ v u    => r.kind = Opaque ∧ flags(r) = (u,false) ∧
      ∃ w, r.identity = Body w false ∧ tree(v) = tree(w)
  | quotient _ k    => r.kind = Quot k ∧ flags(r) = (false,false)
duplicate(P,d,os) := let ks := submittedMemberKeys(d)
  ks ≠ [] ∧ ks.Nodup ∧ ks.mapM (visibleExistingOccurrenceAndStatus P) = some os ∧
  match d with
  | mutual defs s => ∀ a ∈ defs, single (definition a.signature a.value a.hints s) (P[a.signature.name])
  | inductive b   => ∀ i ∈ b.types, formerEq(P,b,i) ∧ ∀ c ∈ i.constructors, ctorEq(P,b,i,c)
  | one           => single one (P[one.signature.name])
```

`flags(s)` is the unsafe/partial pair for the submitted safety; hints match by variant and regular height. `fingerprint` is the specified partial 128-bit structural fold on the submitted value using that input’s module/row identities for constants and projection owners, exactly as in `declaration/identical.rs:120–160,216–230,288–355`. Equality of bits certifies only the acknowledgement. `submittedMemberKeys` lists an ordinary singleton, mutual definition names in submitted order, or each former followed by its submitted constructors in order; generated rows are outside this duplicate comparison. The existing occurrences can come from different prior submissions for a mutual definition duplicate. The former comparison ignores the retained computed nested count and recursion flags. Extract `constructorFields` from a constructor identity when it has that variant, otherwise from the effective constructor kind and its unsafe flag. Identity variant patterns above denote present identities. Each `r` is the actual pre-row at that signature’s key. The receipt requires this comparison, the exact ordered old occurrences with their pre-call pending/settled status, unchanged history and queue and empty added/replaced/removed delta. `declaration.rs:136-163,223-259`, `declaration/identical.rs:18-118,358-464,469-610`

### 3.2 Inductive blocks: full goal vs named weaker positional theorem

For a fresh safe `Declaration::Inductive(block)` the successor is exactly `⟨_, E₁⟩ := ⟨_, E₀.snoc (.inductive I)⟩` for one `I` with `InductiveBlockWF E₀ I`, head `η = Head.here` and both conjunction members below. `declaration.rs:64-86,293-296`, `inductive.rs:721-818`, `M/Typing/Env/Defs.lean:40-42`

1. **Submitted block correspondence (`SubmittedIndCorresp E₀ I decor block`):**
   - `ι.nsorts = block.types.length`, `ι.nparams = block.params`, `ι.nlevels = ps.length` (`ps.Nodup`), and `ι.nctors s = block.types[s].constructors.length`, `ι.nindices s = block.types[s].indices`, `ι.allCtorArity (.inl s) c = block.types[s].constructors[c].fields`, preserving family order, constructor order, index counts, and field counts.
   - Each submitted family signature `T_s.ty` reads in predecessor `E₀` to a type `TypeEq`-equal in `E₀` to the telescope of `I`'s sort `s` in `E₀` (whose weakening into `E₁` matches `(indHeadSpec E₁ η s Level.param).type`).
   - Read every **whole** constructor type in the family-only scope, including common parameters, owner and return indices. Require its typed equality to the public constructor telescope ending at that indexed family. `TypedFieldExchange` requires the public and positional field contexts, with common parameters fixed, and the specific two variable substitutions induced by `ctorPerm` and its inverse: each is well typed into the opposite telescope, the composites fix each variable, and they carry domains, result indices and each recursive field/IH at its actual specialization. The exchange need only be typed; convertible written domains need not coincide syntactically. Use the `F`, `C`, `R₀` stage equations of `lab/ideas/kernel-soundness/inductive-admission.md:30-38` (earlier rules unrestricted; new head `.indDF`, then add `.ctorDF`, then `.recrDF`). Disallow projections of the current block in these stages. Type the applied oriented RHS at the symbolic redex type in `R₀`; prove the computation equation only in the completed world. No new projection/ι shortcut or assumed `EnvWF E₁` justifies formation of `I`. `lab/ideas/kernel-soundness/inductive-admission.md:26-38,131-175`, `M/Typing/Defs.lean:685-690,696-715`
   - For nested blocks, `I`'s auxiliary sorts match the exact finite closure of public specializations specified by `lab/ideas/kernel-soundness/inductive-admission.md:145-175,203-211`: structural keys `(predecessor_block, member, raw_level_trees, abstracted_param_trees)` excluding trailing indices, sibling registration in family order, FIFO discovery order, capture-avoiding restoration, and exact selected IH slots. Write `discover(b)` for the ordered raw occurrence traversal and work-list transition of `lab/ideas/kernel-soundness/inductive-admission.md:177-207`: seed the queue by scanning the primary constructors in order, register all sibling keys together on first encounter, scan each dequeued member’s specialized constructors in order and stop precisely at an empty queue. Require a finite terminating transition sequence from the empty auxiliary registry and `[(auxHead a, member a, rawLevels a, abstractedParams a) | a ← 0…N−1] = discover(b).registeredKeys`, with positional indices translated through the predecessor catalogue. The list on the right is determined by the submitted syntax and predecessor container packages; its coverage cannot be tested by iterating only the auxiliary sorts offered by `I`.
2. **Generated package correspondence (`GeneratedRecCorresp E₁ η decor installed`):**
   - The expected ordered public roles are the submitted families, their constructors, each `T_s.rec` and each `T₀.rec_(a+1)` for the numbered closure. Compare **exactly** these keys/kinds/arities and physical metadata with the actual delta; require the canonical exposed types of the same block under the typed exchanges. For each recursor `idx`, require its signature read to be `TypeEq`-equal to the adapted public wrapper type at its actual level convention. `env.rs:27-53`, `lab/ideas/kernel-soundness/inductive-admission.md:203-211,228-249`
   - Compare its ordered rule vector positionwise to the vector indexed by **all** `Fin (ι.allNctors idx)`, with equal lengths. For each expected constructor compare the actual label, field count and **oriented submitted-format syntax** of the stored RHS to the capture-avoiding public schema of `lab/ideas/kernel-soundness/inductive-admission.md` §10 (generation at line 249, restoration at line 250): λ over parameters/motives/minors/fields, then *that constructor’s* minor applied to its ordered fields and the prescribed IHs, each calling its designated target at its own binders, indices and payload. Compare trees with the specified `eqProj` erasures and structural levels, before conversion or use of the new ι rule. Separately require the actual RHS’s reading and typed equality with the saturated redex under every well-typed instantiation. `lab/ideas/kernel-soundness/inductive-admission.md:28-32,242-254`, `M/Typing/Defs.lean:233-271`

For a typed block with `m` formers, `c_s` constructors of former `s`, `C = Σ_s c_s` and `N` auxiliary *members*, fix the following public row ordinals independently of map enumeration. For receipt accounting use the common nested count in the retained former metadata, and require its agreement with the source FIFO closure at promotion for a fresh safe block. `η` is the single new inductive entry head.

```text
s                         ↦ (T_s,             .ind  η s)
m + Σ_{j<s} c_j + c       ↦ (T_s.ctors[c],    .ctor η s c)
m + C + s                 ↦ (T_s.rec,         .recr η (.inl s))
m + C + m + a             ↦ (T₀.rec_(a+1),    .recr η (.inr a))
```

Indices satisfy `s < m`, `c < c_s`, `a < N`. Key, kind, owner, ordinal and metadata must all agree at an occupied role. The journal uses `(epoch,event,ordinal)` for that placement, and the typed safe block’s `coord` gives the listed role. A flagged block keeps the physical ordinal and has no safe coordinate. Temporary auxiliary formers and constructors are private. The physical typed ordering is a specification ordinal, distinct from the order of primary keys returned by `Declaration::names` for duplicate checks. `inductive.rs:721-760,3810-3843`, `declaration.rs:136-163`. An external format permitting omitted recursors keeps the original slot numbers of present roles; no occurrence is allocated for an omission. Raw block/address order and §1.3’s sorted unmatched keys identify actual records including debris; retain a separate address-to-role map, leave holes for missing expected members and assign unmatched changed keys diagnostic indices after the entire role vector in structural-key order. Such an index grants no public role. In a successful fresh typed receipt every required public slot is occupied once and there is no extra changed key.

`PositionalInductiveOnlySound A` is the same boundary proposition with the local inductive clause replaced, for every fresh safe inductive, by existence of a positional `I` with `InductiveBlockWF E₀ I`, successor `⟨_, E₀.snoc (.inductive I)⟩`, and `KInductive.Denotes (E₀.snoc (.inductive I)) .here kI ((E₀.snoc (.inductive I)).get .here).block` for the positional fields of this actual package (same arities, telescopes, indices, targets and auxiliary witnesses), and type formation of each installed recursor signature and typing of each actual rule at its symbolic redex type. It gives no source-field or oriented-generator correspondence for that block. `checkGeneralInductive_sound` supplies the positional extension only for a matching successfully checked `kI` over a valid denoting predecessor with valid acceleration. `M/Checker/Value/CheckSound.lean:3576–3587`, `M/Checker/Value/Syntax.lean:1029-1075,1093-1137`

### 3.3 `Realizes` and the bidirectional axiom ledger

For fixed structural plans and root assignments let `D` assign a `World` to each required history cut and its stages. `Diagram p J plans roots` denotes the restriction of the §4.1 family to its required cuts; use `D[h,hh]` with `hh : D.inDom h`, carrying the corresponding predecessor membership proof `D.closed _ hh` in each recursive case. The selected plan occurrences and root assignment index the diagram; base and replay obligations quantify over the actual evidence nodes for that acquisition in the family rather than existential relations. The completed-history constructors are fresh seed, loaded seed, addition of a submitted block, and replay on a prior history; `h.snoc ev` retains the submission even if its physical delta is empty. Write `D[h,hh]` for the world at cut `h`, including its epoch. Define the following predicates by structural recursion (bracket notation denotes the indicated data equations):

```lean
def Realizes {p J plans roots} (D : Diagram p J plans roots) : (h : HistoryCut) → D.inDom h → Prop
  | .fresh i, hh => FreshSeedEq D[.fresh i,hh]                   -- punitEnv, empty public maps
  | .loaded b, hh => BaseEq D b hh                               -- exact selected root or producer
  | .snoc h ev, hh => Realizes D h (D.closed _ hh) ∧ StepDecl ev.epoch ev.captured ev.rows D[h,D.closed _ hh] D[.snoc h ev,hh]
  | .imported h acq, hh => Realizes D h (D.closed _ hh) ∧ ReplayEq D h acq hh

def CutOK {p J plans roots} (D : Diagram p J plans roots) (h : HistoryCut) (hh : D.inDom h) : Prop :=
  Realizes D h hh ∧ EnvWF D[h,hh].E ∧ CatalogueEq D h hh ∧ AxiomLedger h D[h,hh]
```

`FreshSeedEq` fixes `seedEnv = E = punitEnv`, both arrows reflexive, and empty public maps. For a file base, `BaseEq` identifies the loaded seed and its public catalogue with the interpretation of the acquired bytes, with `seedEnv = E` and `aboveSeed = refl`. For a thaw it preserves the producing world’s seed, history above the seed, bindings and ledger under identity placement (§4.1). Compare a byte product under its encoding projection and a frozen product under its producer’s in-memory projection. `ReplayEq` requires the receiver to extend its preceding world by precisely the section delta, in block order, under an injective map of the actual row/dependency addresses, preserving declared types, transparent bodies, opaque status, rules and flags; every identified source dependency must map to its matching existing receiver coordinate. File acquisition and section replay require decoding and installation equality for the prior writer’s certified bytes or the outside leaf’s assigned interpretation. A thaw draws its evidence from the live frozen producer. Every local/replay step retains the same epoch seed and composes `aboveSeed` with exactly its zero, one or ordered multiple logical snoc steps; it cannot reset the seed after an axiom. Saved cuts and duplicates reuse their original cut. For a section-only cut use its source dependency history as below; its embeddings into a larger writer or receiver need not be prefix arrows. A flagged block is the zero-logical-entry case of `StepDecl`. `artifact/decls.rs:690-747`, `snapshot/decode.rs:42-48,134-144,174-269`

`CatalogueEq` means `dom(B.coord) = safeOccurrences(h)`, each coordinate equals its introducing role under the prefix/relocation map, the image comprises exactly the public roles introduced so far, all captured scopes of that completed cut share `B.coord` and `B.indDecor`, and each scope’s `B.resolve` and `B.support` satisfy the §2.1 physical-placement and exact-key-or-absence equations. Every logical entry arises from a seed, import or specified introduction; uninstalled Quot wrappers, internal auxiliaries and externally omitted recursors are not separate public rows. No root or local step may supply an extra logical entry. For a source base with omitted recursors enumerate actual rows and their fixed role ordinals from the source package. Apply coverage also inside loaded bases. `AxiomLedger h W` is the restriction to axioms: `[(o, position, levelBinders, typeAtIntroduction)]` computed from retained local, loaded and replayed safe axiom occurrences is the graph of a bijection onto *all* `Entry.axiom` positions in `W.E`, with precisely those arities and types under the declared embeddings (each type read in its introducing scope and transported along the declared embedding, not re-read in an arbitrary later scope). An imported or recovery axiom counts. `M/Typing/Env/Defs.lean:20-53`, `M/Syntax/Env.lean:129-139`

`KEnv.Denotes` (`M/Checker/Value/Syntax.lean:1295-1298`) and `checkDecl_sound` (`M/Checker/Value/CheckSound.lean:4184–4242`) are proof devices and do **not** appear anywhere in `Realizes` or the end signature.

## 4. The theorem

### 4.1 Interfaces for provenance, roots, queries, and coherent worlds

For `boundary(e)` with no semantic cut the plan is empty. `EvidencePlan p o` has a node for each actual acquisition supporting `o`’s full retained history, or the producing delta and its dependencies for a section. At each byte acquisition node choose a matching **earlier** observed writer with identical bytes, compatible pinned format/checking identity and matching source dependency addresses (structural tests) if one exists, otherwise a leaf identified by that outside acquisition. At each in-memory `thaw`/`thaw_root` acquisition of an `Arc<Frozen>` handle (which has no byte encoding), match by the live allocation incarnation (the creating freeze event; clones preserve it and address reuse after final drop creates a distinct incarnation) directly to the earlier `freeze` writer event in the prefix (always a writer node, never an external byte leaf, with identity placement `φ = id`). Recurse at the selected writer’s cut. No node for a fresh local submission; a trusted export read by `create` (at `f7b82d7bdb`; removed before `fd7185ea7f`) is an acquisition. Define `defaultPlan` by the least matching earlier event index, else the actual external coordinate. A producing cut may acquire outside bytes at the writer’s event (as `create` did at `f7b82d7bdb`). Every choice of an earlier writer strictly decreases its event index relative to the acquisition it supports. Use this decrease to return a valid default `EvidencePlan` for each emitted observation, without a typing test. `unionLeaves` is the finite union of selected leaf coordinates. A root-free singleton always admits the empty assignment. Across processes, a writer theorem supplies the reader’s outside-leaf evidence for the exact immutable bytes published at the selected writer cut. Derive the decoded projection, transported row roles, dependency bindings and axiom ledger there. Combine evidence for other leaves only on agreement at every shared dependency, and iterate this construction along a finite acyclic production history. In-memory thaws use the freeze producer’s allocation identity throughout.

`RootAssignment L := (b : {k // k ∈ L}) → SourceWorld b.val`. `RootPremises L a := (∀ b, ExternalBytesEq b (a b) ∧ EnvWF (a b).E ∧ CatalogueAndLedgerAtRoot b (a b)) ∧ SharedDependenciesAgree a`. The empty function and empty conjunction discharge this at `L = ∅`. `ExternalBytesEq` fixes independent **source-side** format equations for actual record tags, lengths, pools, structural names, terms, ordered block/row membership and dependency references, and matches public types, transparent bodies, rules and flags by §§2–3. An external erased opaque needs a valid binding; its original submitted proof is not recovered. The root ledger is enumerated from the source records and their safe flags; it matches every root axiom in both directions. Root coverage includes everything above the private seed. For a trusted export require each structural dependency of a usable type, body, metadata field or rule to denote its bound occurrence at the row’s source predecessor or permitted package stage; trusted ordinary insertion runs `trusted_dependencies` (`f7b82d7bdb:kernel/src/parse/trusted.rs:59-111`, removed before `fd7185ea7f`), walking safe declarations with `check_dependencies` and uninterpreted declarations with `check_uninterpreted_expr` (permitting self and later members of the same block on uninterpreted definitions). On shared dependency coordinates require equal bindings and operations under the stated embeddings. The source evidence for a section covers its declared dependency closure and its ordered delta. Establish the binding-preserving embedding into the receiver as a conclusion. Neither loader correctness nor a local typing verdict is a field. Require digest-to-byte binding only for dependencies identified by digest alone. `flat.rs:175-253,291-309`, `snapshot/decode.rs:42-48,134-144,174-269`, `f7b82d7bdb:kernel/src/parse/trusted.rs:59-111`, `artifact/arena.rs:407-444,522-578`, `artifact/manifest.rs:58-122`

For M4 write `decode(f,bytes)` for the partial structural format equations on the exact acquired bytes under their pinned format/ABI, and `encRows(f,S)` for the format projection of a source world. These include the header, syntax/name/level pools, ordered blocks with actual source addresses, flags, kinds, encoded identities, bodies/rules as present, and direct and transitive dependency references with their scopes. An erased opaque exposes only its valid binding; no erased source proof is reconstructed. The projection forgets only fields absent from that format. Write `nodeSource(D,n)` for the assigned source world at the actual leaf of `n`, or the encoding projection of the selected earlier writer’s world at its producing cut, recursively bound to the very child nodes of `n`. Use a section’s dependency-closed source slice and an entire snapshot’s catalogue. These equations constrain every selected use of the same acquisition:

```text
nodeSource(D,leaf b) := roots[b]
nodeSource(D,byteWriter w children) := writerProjection(D,w,children)
nodeSource(D,frozenWriter a w children) := D.worldAtFreeze(w,a,children)
ExternalBytesEq b S := ∃ r, decode(b.format,b.bytes) = some r ∧ encRows(b.format,S) = r
  ∧ dom(S.localRows) = localAddresses(r) ∧ (∀ a ∈ localAddresses(r), project_f(S.localRows[a]) = r[a])
  ∧ (directReferences(S),sparseReferences(S)) = dependencyFields(r) ∧ dom(S.dependencyRows) = declaredClosureAddresses(r)
  ∧ (∀ a ∈ localAddresses(r), if safe(r[a]) then sourceRole(S,a) realizes the encoded fields of r[a]
       at its source predecessor by §§2–3 else S.coord(a) = none)
exactPlacement(b,S,W,mode) := let φ := receiverPlacementMap(b,mode)
  dom(φ) = sourcePlacementAddresses(S) ∧ Injective φ ∧ image(φ,S.localAddresses) = newPlacements(b) ∧
  (∀ a ∈ S.dependencyAddresses, φ(a) = actualInstalledDependency(b,a)) ∧
  (∀ a ∈ dom(φ), actualReceiverRow(b,mode,φ(a)) = effectiveReceiverForm(mode,relocate(φ,sourceRow(S,a))) ∧
     receiverRole(W,φ(a)) = transportRole(φ,sourceRole(S,a))) ∧
  logicalHistory(W) = placeOrderedSteps(mode,S,φ)
BaseEq D b hh := let W := D[loaded b,hh]; let U := selectedNodes(D,b)
  U.Nonempty ∧ ∀ n ∈ U, nodeMatchesAcquisition(n,b) ∧ match b with
    | fileBase .. => (W.ζseed,W.seedEnv) = (W.ζ,W.E) ∧ W.aboveSeed = refl ∧ exactPlacement(b,nodeSource(D,n),W,base)
    | thawBase a => let V := nodeSource(D,n)
                    W.seed = V.seed ∧ W.E = V.E ∧ W.aboveSeed = V.aboveSeed ∧
                    frozenBindingsAtIdentity(b,a,V,W) ∧ W.axiomLedger = V.axiomLedger
ReplayEq D h b hh := let V := D[h,D.closed _ hh]; let W := D[imported h b,hh]; let U := selectedNodes(D,b)
  U.Nonempty ∧ W.seed = V.seed ∧ ∀ n ∈ U, nodeMatchesAcquisition(n,b) ∧
    exactPlacement(b,nodeSource(D,n),W,replay V) ∧ W.aboveSeed = V.aboveSeed ≫ actualDeltaExtension(b,V,W)
```

For the trusted export format `decode` is the grammar of `kernel/verification/refinement/src/LeapRefinement/Export/Json.lean` and `Export/Format.lean`, written against the lean4export format document for version 3.1.0 (`format_ndjson.md` and `Export.lean` at `leanprover/lean4export@5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe`). Its authority is that document, not the kernel's reader; the kernel's reader is compared with it as a proof obligation. Where the grammar accepts more than the producer writes (any RFC 8259 whitespace and member order, a missing final line feed, sparse index numbering, any `3.1.<digits>` version), the proof shows the reader reads it the same way. Where it accepts less than the reader, those files are outside the premise by choice: every member the document lists must be present and of its documented type, whether or not it is kept; no record has members beyond those listed; the header object has `meta` as its only member; every index a record mentions is defined on an earlier line, kept or not; the file has a header line; and an inductive group's rows agree on `isUnsafe` and it has at least one type. The limits of the reading target (nesting depth, line length, 32-bit counts) and repeated universe parameters are left to the reader.

`decode` returns the declarations in file order as trees, with exactly what the trusted reader installs: a declaration's name, universe parameters and type; the value of definitions, theorems and opaques; a definition's hints and safety; `isUnsafe` of axioms and opaques; a quotient's kind; for a safe inductive group its types with their parameter counts and constructor lists, its constructors in that order, and the names and universe parameters of the recursors present; for an unsafe group every member the reader installs (types with parameter, index and nested counts, constructor and `all` lists and recursion flags; constructors with their inductive and parameter and field counts; recursors' signatures). Everything a safe group's validator recomputes and compares stays out. Because types and values are trees, the catalogue this premise pins is the rows up to the handles the reader chooses, unlike the flat premise, which pins the handle arrays themselves.

A safe inductive group may omit recursors; the kernel then removes the generated ones, so the catalogue holds the inductive type without them. This is a property of the format.

The trusted reader runs only from `snapshot::create`, on a fresh `Input::new` with no module view (`snapshot.rs:84`, at kernel pin `f7b82d7bdb`; `snapshot::create` and `parse/trusted.rs` were removed before `fd7185ea7f`, leaving bootstrap snapshots only); its in-module branches (`trusted_inductive_record`, the quotient registration, `trusted_mutual_member`, the clique) are not covered by the premise. That `views.current = none` at that call, from `Input::new`, is a lemma of the image refinement.

The trust assumption is the installed rows of axioms, definitions, theorems, opaques and unsafe inductive groups, and which recursors a safe group keeps with their names and universe parameters; safe inductive groups and quotients are checked in trusted mode too.

Trust table, at kernel pin `f7b82d7bdb` (I: installed as given, in `r`; C: compared, with what; –: not stored):

| Record | Field | Disposition | Compared against / site |
| --- | --- | --- | --- |
| axiom, def, thm, opaque | name, levelParams, type, value | I | `base_decl` `parse.rs:517`, `trusted.rs:127-197` |
| def | hints, safety | I | `trusted.rs:154`, `:190` |
| axiom, opaque | isUnsafe | I | `parse.rs:522` |
| def, thm, opaque | all | – (scan scope of an unsafe or partial def only) | `trusted.rs:181` |
| quot | name, levelParams, kind | I | `quotient.rs:44-70` |
| quot | type | C | the type `check_quotient_type` builds from kind, levelParams and the earlier rows `Quot`, `Quot.mk`, `Eq`, `quotient.rs:287-340` |
| safe group type | name, levelParams, type, order, ctors list, numParams | I | `inductive.rs:634-641`, `:659` |
| safe group type | all | C | the types' names, `:915` |
| safe group type | numIndices | C | Π-arity of the type minus numParams, `:1337` |
| safe group type | levelParams of later types, isUnsafe | C | the first type's, `:912-915` |
| safe group type | numNested, isRec, isReflexive | C | computed by the validator, `:3082`, `:750` |
| safe group ctor | name, levelParams, type | I | `:634-641` |
| safe group ctor | induct, cidx, numFields | C | the type its result applies, its position in that type's list, Π-arity minus numParams, `:1541-1544` |
| safe group ctor | numParams, isUnsafe | C | numParams, the group's safety, `:933-936` |
| safe group rec | presence, name, levelParams | I | `verify_recs` `:2051-2070`, `declare_supplied` |
| safe group rec | type, rules rhs | C | the generated ones under the parameter renaming, `same_term`, `:2178-2190` |
| safe group rec | all, counts, k, rule ctor and nfields, isUnsafe | C | the generated recursor's, `:2108-2162` |
| unsafe group | every member except cidx and the recursors' all, counts, k and rules | I | `trusted.rs:228-262` |
| expressions | binder and let names, binderInfo, nondep, mdata | – | `parse.rs:893-920` |

For a byte acquisition `f = b.format`, and `W.seed` abbreviates the dependent tuple of seed signature, environment and arrow from the private seed. The leaf index in `roots[b]` carries its membership proof from the selected plan. For sections `declaredClosureAddresses` is obtained recursively through the pinned direct dependency identities and their checked source records; record address spaces are qualified by their owning product. A self-contained base has no outside section dependency unless its format names one. `selectedNodes(D,b)` is the list of nodes for this physical acquisition in the *given* plans defining the cut. `nodeMatchesAcquisition` checks the acquiring call and fresh epoch in both cases. At a file node it matches address, format, bytes, checking identity and dependency references to the selected writer or outside acquisition. At a thaw node it requires the borrowed live frozen handle and its exact producing freeze event and allocation incarnation. `frozenBindingsAtIdentity` compares the entire frozen base’s handle-indexed arenas, unowned and module-owned rows, roles and all named module identities at the producer cut, using the same handles in the new epoch and an empty independent mutable suffix. The producer’s own selected leaves and model obligations follow its history through this edge. `receiverPlacementMap` is determined by the actual load/replay directory and the installed dependency registry; coalesce repeated references to the same qualified source address before testing injectivity. The effective receiver form applies exactly the recorded partial-axiom mask; compare the underlying definition and retained identity at its unmasked origin. Logical roles are optional on flagged rows. `placeOrderedSteps` starts from the base’s private seed or the replay predecessor, and transports the actual source steps and all their public bindings and rules in order; where writer and receiver install independent dependencies in different orders, use the signature-preserving head renaming (`HeadRen` with `Env.get` lookup naturality, `RecAllowed`, constructor/recursor/nested-auxiliary, and rule-permission preservation — not required to be order-preserving on the dependency slice) induced by `φ` on the selected dependency slice, while keeping order-preserving thinning (`SigsEmb`) for extracting the writer's slice from the writer's full history. At every address the transported decoded row and permitted logical roles/operations equal the actual receiver row and roles, under §2 structural reading and §3 typing. Require the transported source axiom ledger as well. For a base, these rows account for the entire public receiver catalogue and the source environment up to its representation-preserving reindexing; for replay, preserve the predecessor and append exactly the source delta’s logical steps in source block order. The mapped `aboveSeed` arrows and comparison of dependent types use the same embedding. The per-format byte grammars, source projection and address maps for flat, bootstrap, sparse section and trusted-export input, their exact domains, and the induced typed embedding on heads, roles, dependencies and private seed are all fixed by format and actual addresses, independent of any prover-chosen interpretation.

For a section product select its declared dependency closure and ordered module blocks, with the actual source row addresses, in their producing order. A predecessor in this restricted history is the earlier subsequence of that history. Require every explicit and implicit binding and certified operation used by the delta to be preserved there. Relate it to any selected full writer history by the induced order-preserving head embedding; this restriction and its typing are conclusions, not tests choosing the plan. A full snapshot uses its entire encoded catalogue. To restrict a full-predecessor judgment further to an M4 view’s safe visible rows alone, require the ownership in force at that cut, whether the caller gave it through `base_owner` or a load restored it from a bootstrap image's section registry, to preserve all bound dependencies of retained occurrences and all public roles of every retained package entry, including after owner reassignment. Prove preservation for kernel-installed rows and replay under that premise; the section writer still owes preservation for its actual declared slice. `requiredCompletedCuts J plans` is the predecessor closure of the selected observations’ settled cuts, replay-support cuts and recursively selected writers’ cuts. For a pending receipt include its settled base, not its provisional predecessors; the latter become completed cuts at promotion. `WorldFamily p J plans roots` assigns worlds on the union of the selected cuts, **all their predecessors and package stages**, and all cited prior writer cuts (restricted cuts for section products). `Coherent D` requires its root restrictions equal the given assignments and its maps agree on shared cuts, original occurrence coordinates, actual restored frames, dependency embeddings and writer publications. On overlap terms agree after the specified transport, up to typed equality for implicit readings. Equal logical cuts may carry distinct captured lookup scopes. Different placements have distinct occurrence IDs, even when linked by an import embedding.

Equivalently, require `Coherent D := (∀ leaf, D.rootRestriction leaf = roots leaf) ∧ (∀ h, all uses of h share D[h] and its role/decoration map) ∧ (∀ restored, world(restored) = world(savedCut(restored))) ∧ (∀ pair of overlapping selected origins, transport₁(sourceRole) = transport₂(sourceRole) in the common placement, with typed equality of the transported implicit operations) ∧ (∀ selected writer node n, source(n) = writerProjection(D,writerCut(n)) and its dependency squares commute)`. On overlap compare at the specified origin/placement embeddings; distinct receiver occurrences linked to one writer need not be equal. For M1–M3 the source/leaf clauses have empty domains.

For `QueryPost D o`, peel the first `n` written λ/let binders of the captured input, in order. Work directly with the remaining raw tree under these de Bruijn binders (`φ` empty for source syntax); this specifies opening independently of worker temporaries. For a semantic query require safe scoped syntax: every bound index lies below its binder depth, no raw free IDs escape, level parameters occur in the ordered duplicate-free vector, and explicit and needed implicit references have safe bindings in the query’s physical scope. These tests do not ask for a reading or typing of the inferred body. For every represented first-operand telescope `Ξ`, require the following when it is well formed: at each prefix `A[σ]` is a type, and a let has `v[σ] : A[σ]`, with `σ = Ξ.letSubst` at that prefix. The empty telescope has its unique representation. For conversion peel both operands and interpret both bodies under the first operand’s locals; comparing independently closed terms with different written telescopes does not follow. No query guard restricts declaration acceptance. `parse/query.rs:28-144`, `check.rs:281-317`

- `inferUnder = Ok res`: require `res` to have `n` written Πs, one per source λ or let, with each returned domain read and compared in the corresponding preceding source telescope after its let substitution, a reading `T` of their body, and a reading `e` of the input body with `E[Ξ.toCtx] ⊢ e[σ] : T[σ]`. Require typed coherence of both readings, including type formation for `T[σ]`. Input body reading/typing is a conclusion.
- `whnfUnder = Ok res`: for every read, typed body `e[σ] : T`, require `n` reclosed λs with the corresponding domains and a reading `w` of their body such that `E[Ξ.toCtx] ⊢ e[σ] ≡ w[σ] : T`. Read and compare every reclosed domain in its preceding source telescope after prior let substitutions, including domains of locals introduced by let. Require `TypedRead` for the returned body at the common type. For `n=0` use the returned term itself.
- `defEqUnder = Ok true`: for read operands typed at a common `T` under the shared opening, require their typed equality there. `Ok false` and refusals carry state framing only. A failed query can still settle declarations (§1.2).

Use the following event-indexed structural equations. Write `e = p[k]`, `j = journal(p.take k)` after the caller’s recorded drops and `j′ = journal(p.take (k+1))`. A missing event, input, mark or required field makes its clause false. For an input, `map(e.post)` is its full installed catalogue including flagged rows, using the active mask. Row equality compares the decoded key, full variant, levels, terms, flags, metadata and retained identity; occurrence labels on physical rows come from the creating pre/post deltas or the actual acquisition addresses. Define `M ≐ L := (∀ key, lookup M key = lookup L key) ∧ keys(L).Nodup` and `L ⊑ M := keys(L).Nodup ∧ ∀ (key,row) ∈ L, lookup M key = some row`. Use the same effective mask on both sides. The following patterns omit repeated input and event indices.

```lean
PhysicalAt p o := let k := o.eventIdx; ∃ e, p[k]? = some e ∧ match o with
  | discrepancy ..      => False
  | boundary k ev       => ev = e ∧ boundaryEffects(j,e,j′)
  | currentState i H Q failed view arenas keys =>
      (H,Q) = (j′[i].H,j′[i].Q) ∧ stateFields(e.post,i) = (failed,view,arenas) ∧ framesMatch(p,k,i,j′) ∧
      (if failed then rows(H) ⊑ map(e.post,i)
       else map(e.post,i) ≐ rows(H ++ Q) ∧ graph(keys) = graph(placedKeys(H ++ Q)) ∧ keys.NodupKeys)
  | savedFrame i f      => ∃ mark, activeMarkAt(p,k,i,f.depth) = some mark ∧ mark.owner = f.owner ∧
      savedMap(mark) ≐ rows(f.H) ∧ savedJournalFields(mark) = f.savedFields
  | settledState i H v a => settledAt(j,e,j′,i,H) ∧ mapAtRetainedBarrier(e,i,H) ≐ rows(H) ∧
      (v,a) = capturedViewAndArenas(e,i,o)
  | retainedPrefix i H v a => H = retainedCut(j,e,i) ∧ rows(H) ⊑ map(e.post,i) ∧
      (v,a) = capturedViewAndArenas(e,i,o)
  | freshReceipt i H pred sub => e.call = declare i sub.decl ∧ e.ret = Ok () ∧
      H = j[i].H ∧ pred = H ++ j[i].Q ∧ allSubmittedKeysAbsent(e.pre,i,sub.decl) ∧
      sub.capture = capture(e.pre,i,sub.decl) ∧ sub.delta = physicalDelta(e,i) ∧
      exactFreshRows(sub.decl,sub.delta) ∧ j′[i].Q = j[i].Q ++ [sub]
  | duplicateReceipt i H d os Δ => e.call = declare i d ∧ e.ret = Ok () ∧ H = j[i].H ∧
      duplicate(preMap(e,i),d,os) ∧ Δ = physicalDelta(e,i) ∧ Δ.empty ∧
      (j′[i].H,j′[i].Q) = (j[i].H,j[i].Q)
  | queryObs i H args result operands output => (e.call,e.ret) = (query i args,Ok result) ∧
      H = j[i].H ++ j[i].Q ∧ map(e.post,i) ≐ rows(H) ∧
      operands = captureArgs(e.pre,i,args) ∧ oldCellsPreserved(e,i) ∧ output = captureReturn(e.post,i,result)
  | productObs (.bytes prod) => byteProductAt(e,j) = some prod ∧ published(e.post,prod) ∧ prod.producingCut = writerCut(e,j)
  | productObs (.frozen a h) => freezeReturned(e,a) ∧ h = writerCut(e,j) ∧ movedInputConsumed(e) ∧
      frozenProjection(e.post,a) = immutableProjection(e.pre,e.input,h)
```

`boundaryEffects` is the fieldwise comparison of the recorded return, post-state and external effects against the §1.3 transition from the physical pre-state. It includes the §1.2 barrier, frame push/pop/ownership, query or builder payload, and any mandatory rename, section registry entry or acquisition delta. `framesMatch` compares every surviving mark in stack order, including its owner, parent and saved journalled fields. `activeMarkAt` follows the actual successful opens/closes through this event and identifies the checkpoint returned when that depth was opened, even if the caller later dropped its handle. `savedMap` takes the corresponding physical catalogue at the successful open, with the saved mask and extents; compare any live mark and its undo information to that same capture. `settledAt`, `retainedCut` and `writerCut` select exactly the cuts produced by the §1.3 equations; at an embedded retained barrier subtract only the independently recorded later effects of that same call (for example its import delta) from the post-map and undo its later mask change. `capturedViewAndArenas` selects the recorded boundary slices for that observation. `exactFreshRows` compares the submitted keys, original variant/flags, ordered levels, ordinary type/value or erased-body identity and block membership against the corresponding physical row fields. It requires nonempty distinct submitted member keys, one fresh row per expected public role (§3.2), and empty replacement/deletion sets. For inductives compare retained source data and restored/generated fields according to their distinct §3.2 roles; their semantic correspondence is owed at promotion. `byteProductAt` reads the returned section with its exact bytes, hash and registry placement, or the successful destination rename and bytes. A successful freeze instead publishes the returned live allocation incarnation at the producing cut. On refusal `boundaryEffects` checks the returned input, its rewind floor and journal, and absence of a publication. On thaw it checks the actual borrowed handle, its survival, fresh input epoch, identity placement of frozen cells, root flag for the called variant and empty mutable suffix. It frames the base and sibling inputs. These comparisons use the emitting event even when a later rollback, replacement or input drop changes what is live.

Define `ExactAt D o` by cases with `CutOK D.diagram h hh` (carrying the membership proof `hh : D.diagram.inDom h`) for each settled semantic cut of the case. The boundary itself owes its structural effect; it may have no semantic cut. Current/saved cuts owe agreement there; fresh receipt, its settled base `H` and the actual submission/delta in `Q` with its structural predecessor (typing due on promotion); duplicate, exact old occurrences/status with zero delta; successful query, `QueryPost D o`; byte product, the writer’s expected catalogue projection/delta encodes precisely the published bytes, with the given interface, dependency addresses and occurrence bindings. For a frozen product the writer’s completed cut realizes every frozen row, role and original binding under identity placement, including the complete axiom ledger. Each selected thaw uses the frozen branch of `BaseEq` at that producer cut. `CutOK` is also required along each selected producing history. At a snapshot product the cut is the ordered writer `H ++ Q`. A published product retains its producing cut after caller rollback.

### 4.2 The end theorem signature

```lean
abbrev Selection (p : RustPrefix) := List (Fin (observations p).length)
abbrev Plans (p : RustPrefix) (J : Selection p) :=
  (j : Fin (observations p).length) → j ∈ J → EvidencePlan p (observations p)[j]

def FamilyOK {p : RustPrefix} {J : Selection p} {plans : Plans p J}
    {roots : RootAssignment (unionLeaves J plans)} (D : WorldFamily p J plans roots) : Prop :=
  Coherent D ∧ (∀ h (hh : requiredCompletedCuts J plans h), CutOK D.diagram h (D.coversReq h hh)) ∧
  ∀ j (hj : j ∈ J), ExactAt D (observations p)[j]

def KernelSound (b : BuildIdentity) (A : Call → Prop) : Prop :=
  M1Witnesses b ∧ ∀ p : RustPrefix, (∀ ev ∈ p, A ev.call) → ExecPinned b p → Live p →
    (∀ o ∈ observations p, PhysicalAt p o) ∧
    ∀ (J : Selection p) (plans : Plans p J) (roots : RootAssignment (unionLeaves J plans)),
      RootPremises (unionLeaves J plans) roots →
      ∃ D : WorldFamily p J plans roots, FamilyOK D

theorem kernel_entry_points_sound (b : BuildIdentity) (host : ExtractionAndHostPremises b) :
    KernelSound b (LeapAlphabet b)
```

In Lean the statement type is `KernelEntryPointsSoundStmt b`, whose conclusion is `InventoryModeled b ∧ KernelSound b (LeapAlphabet b)`: every entry the two consumer inventories name is modeled by a call (`EndStatement/Statement.lean`). Elsewhere on this page the build index is implicit. Each concrete instance fixes the deployed build, the extraction and the interpretation of host observations together. The two returning witnesses use the same graph as the universal claim.

### 4.3 Clause-by-clause prose reading

For every live returned prefix, structural accounting is unconditional. Select any finite family of compulsory observations, including a singleton. Private formation stages have the restricted obligations of §3.2. Under compatible evidence for exactly their outside roots, one coherent diagram realizes all those histories and returns. A rolled-back bad import cannot defeat a root-free singleton. A successful enqueue owes a receipt immediately and a declaration judgment at settlement.

## 5. Premises by kind

1. **Run selection.** The finite call alphabet, fixed `ExecPinned` equations, documented handle lifetimes and Rust borrow discipline select actual executions. The scope/telescope and typed-input conditions in §4.1 qualify only the semantic result of the corresponding query. On the pinned production abort build a Rust panic terminates the worker process, so no later call can use that process’s input. For an unwind-enabled identity the caller premise excludes reuse of an input after an unwind escapes its public call. In leap’s production build the kernel worker owns the `Input` in a `ManuallyDrop<Kernel>` and serves elaborator requests across a process boundary without catching an unwind. If the client-side `Worker` is dropped while its thread is panicking, it skips normal shutdown and, if it holds a `Child` handle, attempts to kill the child and waits for it (`leap/src/kernel/worker.rs:314–438,1108–1112,1627–1671,1679–1725`). `Input` has no destructor of its own. The handles of a dispatched batch are locals of the flush that dispatched it, and `settle_batch` or `join_abandoned` waits on each handle and retires its lease before that flush returns (`parse.rs:2547-2556, 2888-2891` at `fd7185ea7f`); an unwind out of the flush drops them unjoined, and such a run is outside the modeled prefix and certifies nothing.
2. **Extraction and host.** `ExtractionAndHostPremises` concerns the fixed translation and reviewed foreign primitives. Link definitions for pure library operations, including collection/key equality and BigUint/UTF-8, and prove their equations for the target layout and borrow semantics. Each remaining host law instantiates a kernel-independent primitive specification that holds in the joint reference interpretation. Higher-order and container schemas are parametric in transported payloads and may use only the operations their interface provides. Audit non-pruning separately against the pinned library and host: each nondeterministic or fallible primitive must admit every real return from a reachable state and every unwind the caller can catch, with the actual effects and continuation. A host law cannot remove a reachable branch to prove it unreachable. Allocation/Arc identity, threads, atomic accesses, mutexes, cancellation and file mappings/I/O use that interpretation at the actual invocation. Identity, mutation and scheduling choices that vary between invocations must reach the fixed function through its operational semantics, or the implementation must prove an observationally equivalent representation. For each of the re-executed elaborator/worker binary and the deployed `leap` CLI binary, pin its executable identity, build command, owning manifest, profile and overrides, target triple, CPU and layout, features, effective overflow/debug/panic settings, LTO, codegen units, PGO input and toolchains. The shipped `measure` recipe inherits `panic = "abort"`; the certified 64-bit little-endian instance uses the kernel crate’s release arithmetic with ordinary overflow checks and debug assertions disabled. One theorem schema can cover an unwind-enabled instance with its own build stamp, real-return correspondence and feasible witnesses. `leap/src/kernel/worker.rs:468–481`, `leap/Cargo.toml:42–54`, `kernel/Cargo.toml:27–36`. Rust/MIR translation and the proof checker are metatheoretic trust boundaries. At the native reference cache, justify the slot-indexed initializer and its return/failure effects despite the generated sharing of `OnceLock` values, or represent the real cells. Bind checking-cache hits to the exact map versions and prove lookup agreement. Prove that the per-allocation worker lease can outlive physical sharing, that capture disposal precedes lease retirement on success or disconnect, and that zero permits exclusive base access. Derive lookup, handle, replay and byte correspondence for the deterministic held branch. The whole-map COW and packed-page trim abstractions require caller proofs for surviving aliases, values and observable resource effects. Lawful sorting at the relevant use sites also requires proof. `size_of` affects cache budgeting and accounting. The whole-crate image cited below exposes `submit`/`finish`, `check_declaration`/`check_typed`, `Budget::beat`, the worker/settlement loop and value-compared `u64` checkpoint ownership transparently alongside linked `KernelModel` definitions, leaving `parse::checkers`, `claim_range`, `catch_worker` and `next_checkpoint` in the reviewed external interface. The theorem requires a direct validator call under a resource guard, an extractable worker loop with returned completions folded after joins (never an opaque validator-wrapper premise and never an opaque range-claim premise), and—from M2—process-wide checkpoint IDs compared by value (never erased pointer identity). Publish the deployed per-milestone, per-use closure from the call graph, observers and actual callbacks, including M4 when defined. Supply the linked body and proof, interpreted foreign law or checked site-exclusion theorem for every reachable use. Derive roots from the elaborated milestone statement and interfaces before proof, then audit the proved constant’s transitive dependencies and axioms. Exhibit a joint interpretation, establish coverage of real returns and construct all required returning witnesses on that graph. All checker outcomes in those runs come from the executed bodies. Include concrete in-house bodies or independently proved operational refinements. Rows/page decoding and writer/reader fidelity remain implementation obligations. `native.rs:27-50,134-147`, `inductive.rs:712-719,758-760`, `268b4287e5:kernel/verification/aeneas/translate.sh:51-76,131-145`, `268b4287e5:kernel/verification/refinement/generated/Kernel/Funs.lean:13809,22558-22562,61262-61425,64002-64061,95547-95562`, `268b4287e5:kernel/verification/refinement/inventory/m1-closure.stamp:14-36`.

The in-house pool and checking strategy are not taken as a contract, and `ExtractionAndHostPremises b` mentions no `EnvWF`, typed batch or accepted prefix. The external-source premises of item 3 are separate: `RootPremises` requires `EnvWF` of each root's source world. The extracted implementation must derive dispatch, original-index attribution and settlement from actual callback inputs, results and joins, including the states left by partial submit, replay and errors. Derive transaction ownership checks, flush and journal/restore/move equations for milestones that include transactions. Prove the correlation of completion records with checks in-house, including the earlier successful jobs consulted on a failed batch’s cold replay. The in-house worker loop computes its range progress and returned coverage; primitive catch and delivery transport the actual invocation and its effects. Prefix-valid checking with a fresh-store reference semantics, safe cache transport, stage isolation and source typing must be derived. `parse.rs:2715-2817,2889-2900,3500-3605`, `parse/transaction.rs:535-613`, `X/lean/Kernel/Shell.lean:317-322,426-434,817-821`

For a call alphabet `A` the statement has the same single premise (`EndStatement/Statement.lean`):

```lean
def KernelEntryPointsSoundInterimStmt (b : BuildIdentity) (A : Call → Prop) : Prop :=
  (host : ExtractionAndHostPremises b) → KernelSound b A
```

For stateful calls, record each invocation’s ordered effects at its Rust program point. For example, checkpoint identity allocation occurs once after a successful opening flush and before freezing terms or beginning the environment transaction. A flush failure performs no allocation. Exhaustion returns an error, and a later refusal retains the effect of an allocation that already happened. A checkpoint core taking a recorded result must implement those same paths. Apply the same test to a callback with multiple effects. Link the pure `Result::map_err` branch selection and separately prove the state change of its in-house diagnostic-import closure.

3. **World.** Only actual outside bytes in the selected evidence plans require source semantic premises (§4.1). Writer and reader fidelity, correct installation in the receiver and preservation of the axiom ledger are conclusions. A digest, toolchain match or `Source` provenance tag alone gives no typing judgment.

## 6. Proof milestones (`M1`–`M4`)

Set `tier(call)` to 1 for `newInput`, builders, declare and flush, 2 for transaction calls, 3 for queries and 4 for the remaining §1 operations. `Allowed m c := tier c ≤ m`, `FullAlphabet := Allowed 4`. Each milestone is `KernelSound (Allowed m)` with the same operational graph, reading, local-postcondition and world quantifiers; restriction follows by implication of alphabets. All four allow concrete per-call resource scopes. For `m ≤ 3`, no call in `Allowed m` creates an acquisition, published product, external file effect, module view, or non-empty evidence plan: `HistoryCut` uses only `.fresh` and `.snoc`, `unionLeaves J plans` is empty, `RootPremises` holds vacuously, and the M4-only definitions (`ViewCallOp`, `ArtifactCallOp`, `SnapshotCallOp`, `InspectOp`, `opens`, file/mapping/publication host fields, `AcquisitionRecord`, `PublishedProduct`, `.loaded`/`.imported`, `BaseEq`, `ReplayEq`, `SourceWorld`, `ExternalBytesEq`, `CatalogueAndLedgerAtRoot`, `SharedDependenciesAgree`, and `productObs` clauses) are unreachable. Accordingly, for `m ≤ 3` the proposition `KernelSound (Allowed m)` is well defined and unchanged when specialized to the M1–M3 constructors with the unique empty plans and roots, and the M4 constructors and their equations depend jointly on the specified M4 graphs and codecs. Exact host inspections added at M4 can be erased when applying an earlier milestone to the corresponding projected session only after proving their framing.

| Milestone | Call alphabet `A` | External world premises (`RootPremises`) | Significance |
| --- | --- | --- | --- |
| **M1** | `newInput`, `strName`, `numName`, `level`, `node`, `declare`, `flush` | Empty | All declaration variants, real batches, flagged rows, duplicates and errors. |
| **M2** | M1 plus checkpoint, commit and rollback | Empty | Transactional declaration checks, conditional on the covered initial state and call projection. `leap/src/kernel.rs:380-403,1016-1038` |
| **M3** | M2 plus whnf, infer and conversion | Empty | Local query and rollback over a covered input. `leap/src/kernel.rs:1050-1088` |
| **M4** | M3 plus remaining calls of §1 | Actual outside acquisitions only | Module views, I/O, product transfer and startup bases. |

Two concrete M1 witnesses use separate `new(1)` inputs, normal allocation/scheduling and sufficient resources. Call `str_name(0,"D")`, `level(Succ(0)) = one`, `node(Sort(0)) = p`, `node(Sort(one)) = t`. With empty level binders and `hints = Abbrev`, `safety = Safe` submit `D : t := p`: `declare = Ok`, `flush = Ok`, one fresh safe definition and an empty root plan. With the same builders submit `D : p := p`: `declare = Ok`, `flush = Err`, retained seed and rejected working row. The required failure is an ordinarily returned inner `Err (.Invalid diag)` with `diag.exception = .DeclTypeMismatch rejected given`. In the returned input’s arenas, `rejected` decodes to the exact submitted safe definition D (empty level binders, signature type `Sort 0`, body `Sort 0`, hint `Abbrev`), and `given` decodes to `Sort 1`. Compare syntax after worker error import; resource, cancellation, spawn, unrelated invalid diagnostics and outer monadic failures cannot witness this transcript. `check.rs:83-145`, `error.rs:63-73,337-345,363-377`, `268b4287e5:kernel/verification/refinement/generated/Kernel/Types.lean:701-706,785-795,809-815,867-878`. Rust enqueues before testing the value; `Sort 0` has type `Sort 1`. `M1Witnesses := (∃ p, ExecPinned p ∧ Live p ∧ GoodTranscript p) ∧ (∃ p, ExecPinned p ∧ Live p ∧ BadTranscript p)`. The transcripts fix these ordered calls, their arguments at the returned handles, their verdicts, and normal uncancelled host choices with sufficient resources. Require the positive transcript’s fresh receipt and one-step settlement, and the negative transcript’s retained seed and unpromoted working row. This closed conjunct of every milestone rules out an always-refusing graph. Both prefixes run through the real builders, duplicate comparator, scoped validator and settlement. The shared import checks entry names only. The Rust test source contains the paired cases and a failed checkpoint after successful settlement. `parse.rs:1818-1823,2715-2722`, `check.rs:82-113`, `parse/transaction.rs:61-74,140-171,175-203`

### M1 unfolded

Apply `KernelSound (Allowed 1)` to all observations of the prefix together. With only `new`, builders, `declare` and `flush`, every evidence plan is empty and the empty assignment satisfies `RootPremises`. The witness gives one chain of worlds from `punitEnv` per input, shared across its returned calls.

```text
∀ p, (∀ ev ∈ p, Allowed 1 ev.call) → ExecPinned p → Live p →
  (∀ o ∈ observations p, PhysicalAt p o) ∧
  ∃ D, at every returned call and each settled cut h (with hh : D.diagram.inDom h) of its input:
    D.diagram[h,hh].seedEnv = punitEnv, D.diagram[h,hh].aboveSeed : Env.Prefix punitEnv D.diagram[h,hh].E, and EnvWF D.diagram[h,hh].E;
    AxiomLedger h D.diagram[h,hh]: each settled safe axiom corresponds to exactly one logical axiom, and conversely.
  On fresh declare Ok record the submitted block and installed delta in Q; flush Ok settles Q in order.
  At each promoted ordinary safe declaration, let E₀ be its declaring predecessor and R its captured reading:
    ∃ A u, TypedRead R signature.ty A (.sort u); with a supplied body, ∃ v, TypedRead R value v A.
    Thus E₀[.nil] ⊢ A : .sort u and E₀[.nil] ⊢ v : A for that body, with u = 0 for a theorem.
  A safe quotient binds its submitted primitive as in §3.1. For a fresh safe inductive require InductiveBlockWF E₀ I,
    SubmittedIndCorresp E₀ I decor block and GeneratedRecCorresp E₁ η decor installed at the same extension.
  A duplicate identifies the old occurrences and status, with zero delta; a flagged row adds no logical entry.
  A returned Err retains the settled chain and accounts for its physical post-state; its working suffix earns no judgment.
```

`PositionalInductiveOnlySound (Allowed 1)` substitutes the installed positional judgment of §3.2 for the two inductive correspondences.

M2 adds saved frames and restores the saved cut on rollback. M3 gives a successful query its judgment, under §4.1’s operand conditions, in its own return world. M4 adds module views, external roots and the correspondence between published products and their producing cuts.

## 7. Consistency corollary

For the family witness `D` of §4.2, select one completed cut `h`. Its world carries its actual seed, endpoint and logical prefix between them, including imported entries above the seed. Index the model fold by both that prefix and its endpoint model; at an axiom the membership witness is in the model produced at its immediate predecessor.

```lean
abbrev Support := ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop
abbrev Extend (S : Support) :=
  ∀ {ζ sig} {E : Env ζ} {e : Entry ζ sig}, EnvWF E → EntryWF E e →
    ¬ IsAxiom e → S E e → (m : Env.Model.{0} E) →
    {m' : Env.Model.{0} (E.snoc e) //
      AtomsMap ((Env.Prefix.step Env.Prefix.refl : Env.Prefix E (E.snoc e)).sigs) m.atoms m'.atoms}

inductive ModeledPrefix (S : Support) (ext : Extend S)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} (m₀ : Env.Model.{0} E₀) :
    {ζ : Sigs} → {E : Env ζ} → Env.Prefix E₀ E → Env.Model.{0} E → Type 1 where
  | refl : ModeledPrefix (@S) (@ext) m₀ .refl m₀
  | nonAx {ζ sig} {E : Env ζ} {e : Entry ζ sig} {pre : Env.Prefix E₀ E} {m}
      (prev : ModeledPrefix (@S) (@ext) m₀ pre m) (hw : EnvWF E) (he : EntryWF E e)
      (hn : ¬ IsAxiom e) (hs : S E e) :
      ModeledPrefix (@S) (@ext) m₀ pre.step (ext hw he hn hs m).1
  | ax {ζ ℓ} {E : Env ζ} {ty : Expr ζ ℓ 0} {pre : Env.Prefix E₀ E} {m}
      (prev : ModeledPrefix (@S) (@ext) m₀ pre m)
      (hv : ∀ ls : Fin ℓ → Level 0, ∃ v, v ∈ m.atoms[![]]⟦ty{ls}⟧) :
      ModeledPrefix (@S) (@ext) m₀ pre.step (m.addAxiom hv)

theorem kernel_consistent {p : RustPrefix} {J : Selection p} {plans : Plans p J}
    {roots : RootAssignment (unionLeaves J plans)} {D : WorldFamily p J plans roots} (hD : FamilyOK D)
    (h : HistoryCut) (hh : requiredCompletedCuts J plans h)
    (S : Support) (ext : Extend S) (m₀ : Env.Model.{0} D.diagram[h,D.coversReq h hh].seedEnv)
    (hm : Nonempty (Σ m, ModeledPrefix (@S) (@ext) m₀ D.diagram[h,D.coversReq h hh].aboveSeed m)) :
    D.diagram[h,D.coversReq h hh].E.Con ∧ ¬ ∃ e : Expr D.diagram[h,D.coversReq h hh].ζ 0 0, D.diagram[h,D.coversReq h hh].E[.nil] ⊢ e : Expr.falseTy
```

Apply this to the diagram obtained by eliminating the existential in §4.2. `FamilyOK` gives `EnvWF` at that cut; the endpoint model gives `Env.Con` and, separately by soundness and the empty interpretation of `Expr.falseTy`, the displayed exclusion. A ground specialization of any certified closed inhabitant at a convertible type yields the forbidden judgment by conversion. For public `False`, identify its actual empty Prop family (one former, no parameters, indices, constructors or auxiliaries); eliminate its inhabitant with the constant motive into `Expr.falseTy`, at elimination level zero, with no minors. Use the declaring cut or weaken to the selected descendant. A name spelled `False` alone gives neither identification. `M/Typing/Env/Defs.lean:44-53,101-102`, `M/Syntax/Expr.lean:132`, `M/Typing/Defs.lean:152-165`, `M/SetSemantics/Soundness.lean:251-264`

The fresh seed has the PUnit model. A loaded seed requires a model of precisely that seed. For each non-axiom above it, instantiate `Support` with `Entry.SetSupported` at its genuine predecessor: an ordinary inductive supplies `SetSmall`, and a genuinely nested one supplies nonzero view count and `NestedSupported`, including positive primary level at every valuation. Package the one-step extension with its preservation of old atoms. For positional streams `checkDecls_consistent` starts from empty and `checkDecls_classical_consistent` assumes an array denoting the fixed seven-entry `ClassicalEnv.E`; each covers an axiom-free suffix. The three modeled axioms in that base do not identify any real library prefix. `M/Checker/Value/RawSound.lean:63–69,110–116`, `M/SetSemantics/Consistency/Environment.lean:155–180`, `M/SetSemantics/Consistency/Extension.lean:62–104`, `M/SetSemantics/Consistency/NestedModel.lean:2999–3016`, `M/Builtin/Env.lean:304–336`, `M/Checker/Value/CheckSound.lean:4386–4432` at `9f5a5d8b4d`.

**Realised prelude.** Construct `ModeledPrefix` along the selected world's prefix in its actual order, transporting the public coordinates, types and level instances at each introduction. The four public roles `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` read as the canonical quotient operations of §3.1 at the actual Eq head: the carrier of equivalence classes, class map, compatible lift and proof-valued induction with the appropriate Prop erasures. Use `nonAx` for the logical quotient entry. Use `ax` for the separate `Quot.sound` (related representatives have equal classes), `propext` (modeled Iff identifies the truth sets at the actual Eq) and `Classical.choice` (choose a member whose existence follows from modeled Nonempty). For each, prove the ledger occurrence's actual formula agrees with the corresponding validity lemma at every ground level in the model of its immediate predecessor. The ambient inaccessible-cardinal assumption is separate. `M/SetSemantics/Consistency/Extension.lean:22–48`, `M/SetSemantics/Consistency/Axioms.lean:34–58,66–98,106–125`, `M/SetTheory/Cardinal/Inaccessible.lean:40–51` at `9f5a5d8b4d`.

Stock `Init.Prelude` declares `Quot.sound`, `Classical.choice` and also the safe `sorryAx`; `Init.Core` declares `propext`. In the Lean 4.34.1 Prelude export (`kernel/pgo/init-prelude.ndjson.gz` at `c33e7e4075`) the Bool block with its nullary constructors occurs at line 1067, the quotient component rows at 21668–21710 and the axiom rows at 34854, 42897 and 53464. Every additional safe axiom at a selected cut needs its own witness. At any realised cut E containing the stated `sorryAx : (α : Sort u) → Bool → α` and `Bool.false : Bool`, each closed `t : Sort l` with no level parameters has the closed inhabitant `sorryAx.{l} t Bool.false`. Taking `l = 0` and `t = Expr.falseTy` refutes the second conclusion of §7 as well. Thus both conclusions are false at that cut and its model premise is uninhabited. Absence of uses of an axiom does not remove its entry from §3.3's ledger. `kernel/pgo/init-prelude.ndjson.gz` at `c33e7e4075` (Lean 4.34.1, decompressed line numbers), stock `src/Init/Prelude.lean:107–111,543,794,865`, `src/Init/Core.lean:1612` at `eb6cafb7290e`, `M/Typing/Env/Defs.lean:44–45,101–102`, `M/Typing/Defs.lean:112–116,167–173` at `9f5a5d8b4d`.

**Consistency of a dependency-closed library fragment.** The target is both §7 conclusions for a smaller E′, with an order-preserving embedding of its retained occurrences and operations into the realised E. For a §4.1 section product, prove its declared closure preserves the original submitted types and bodies and their derivations, including implicit bindings and rules. A theorem or opaque declaration proved using `sorryAx` installs only `Entry.opaque A`; dependencies read from that entry omit the proof. An external opaque whose body was erased needs independent evidence for its binding in the smaller modelled seed or history (§4.1). Apply `kernel_consistent` when E′ is a required completed cut with its own `FamilyOK` diagram, seed model and `ModeledPrefix`. For arbitrary selections from a full catalogue, define dependency-closed restriction before erasure and prove that replay realises it and preserves the embedding, or prove strengthening of the retained `DefeqR` and `EntryWF` derivations along that embedding and construct the model of E′ directly. `Env.Prefix` removes only a trailing suffix when read backwards, and `DefeqR.map` transports derivations forward. `M/Typing/Env/Defs.lean:26–29,55–62`, `M/Syntax/Env.lean:79–84`, `M/Typing/Map.lean:23–25` at `9f5a5d8b4d`.

For the production corollary, compute the closure of the selected target occurrences **before erasure**. Traverse original types and proofs, instance arguments, native and literal rules and generated rules, retaining their occurrence identities at the declaring predecessors. Prove closure and typed inclusion, and apply relative model soundness to this restriction with its own seed model. Classify each retained axiom by its actual formula or supply its ground membership witness there. Establish set support for each retained non-axiom, including the applicable nested case: each installed positional nested block needs positive nested support and its source correspondence, and a nested block whose universe some valuation sends to zero needs a separate model ([nested-inductive-consistency.md](nested-inductive-consistency.md), zero valuation; `M/SetSemantics/Consistency/Main.lean:23–63` and `M/Checker/Value/CheckSound.lean:4386–4432` at `9f5a5d8b4d`). An unsupported axiom in the closure prevents this conclusion even if a writer erased the proof that used it. Transport that dependency from its writer or require evidence for genuinely external bytes. The inaccessible-cardinal assumption enters the model construction.

## 8. What a hostile reader would try

| Hostile attempt | Concrete instance | Why the statement defeats it |
| --- | --- | --- |
| **Wrong world for a query after rollback** | `new; checkpoint cp; declare (axiom U : Type); declare (def D : Type := Prop); flush; whnf_under([], D, 0) → Ok Prop; rollback cp; declare (axiom U : Type); declare (def D : Type := U); flush`. | `observations p` emits a query observation anchored at its **own** post-flush world `W_q` (before `rollback`), keyed by `Occurrence = (epoch, eventIdx, rowInBlock)`. `W_q` never identifies the rolled-back `D` with the post-rollback `D` even if a raw `U32` handle is reused. |
| **Dropped or altered fresh row** | A buggy kernel returns `Ok ()` for fresh `declare (def D : Type := Prop)` and `flush`, but silently drops `D` from `env.decls` or installs `D : Type := Nat` instead. | The receipt comes from the argument; `PhysicalAt` requires its physical delta and `StepDecl` its exact submitted signature, body and resulting logical entry. An empty post-state difference cannot erase the receipt. |
| Noncanonical literal heads | The alias fixture has `Char := Nat` and `String := Nat`. A separate case uses canonical Nat, safe axioms for Char, Char.ofNat, List, List.nil and List.cons with the required signatures, a one-constructor String and `ofList := fun d => String.mk d`. | The §2.3 scalar-list equations read the actual named applications in both; an axiom head reads by its own coordinate. The latter package meets the read signature and constructor-body tests without inductive Char/List or transparent Char.ofNat. `kernel/verification/counterexamples/string-ordinary.ndjson:117-146`, `builtins.rs:164-184`, `nbe/string_schema.rs:38-63,108-208` |
| Empty or incompatible evidence | Import an externally unsupported section under a checkpoint, roll it back, then settle a clean declaration. | The total default plan exists. Select the later singleton: its retained fresh history has no outside leaf. Agreement is necessary only for roots within the selected family; an incompatible family yields no joint semantic claim. |
| Hidden or imported axiom; wrong consistency world | Omit a replayed `cheat : False` in the ledger, or model a sibling branch. | The two-way ledger at the realized cut fails for an omitted axiom. An accounted axiom above the seed needs its predecessor-model witness; one inside a loaded seed needs a model of that seed. §7 indexes the fold by this diagram’s exact prefix. |
| Missing member or self-redex rule | Drop a recursor, omit its only rule, or replace its RHS by its own saturated redex. | §3.2 fixes the complete expected keys, rule lengths and oriented generator trees independently of the new computation rule. Typed reflexivity alone cannot certify a rule. |
| Shell assumes successful typing | State `∀ j ∈ jobs, WellTyped j` as a concurrency premise. | The fixed call graph and operational contracts in §5 have no typing premise. |

## 9. What is not covered

- **Unsafe and partial declarations.** The physical catalogue records flagged members; safe derivations must survive their erasure, including native and cached reductions. Their own bodies receive no typing guarantee. `declaration.rs:37-41,99-134,310-338`
- **Diagnostics.** Error returns carry the specified state and publication obligations; the choice and presentation of diagnostics do not certify a declaration. `error.rs`, `diagnostic.rs`
- **Termination, completeness and reuse after an unwind.** A panic or divergence can prevent a verdict, and a false rejection can deny acceptance to a derivable declaration. The theorem certifies normally returned boundaries and supplies no liveness bound. Calls on an `Input` after a caught unwind from an earlier call on it are outside the modeled executions.
- **The elaborator.** The input is the actual typed declaration passed to the API; a recovery axiom is recorded in the ledger, while source elaboration and module provenance require their own correspondence. `leap/src/kernel.rs:1005-1148`, `leap/src/kernel/worker.rs:2322-2387`
- **Export readers.** The first production alphabet covers the elaborator and the `leap` CLI. The next consumer adds the Lean Kernel Arena-style NDJSON reader. Metalean’s separate export reader is outside that claim. A stock export used by snapshot creation supplies an external-root premise unless evidence for the exact bytes comes from a certified writer. `kernel/verification/README.md:13-16`, `snapshot.rs:102-145` (bootstrap snapshots; `snapshot::create` removed before `fd7185ea7f`)
