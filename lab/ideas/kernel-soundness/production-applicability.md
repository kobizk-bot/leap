# What Leap’s kernel guarantee covers

Leap translates source text into declarations, such as definitions and theorems, and sends them to a separate process, the **kernel worker**, to check. On a successful module commit, the worker returns a sequence of bytes called the **kernel section**. Leap stores this section alongside other data in a compiled module file (a `.leap` artifact).

**The guarantee covers only the declarations the kernel accepted.** Lean code can catch the exception raised by a refusal and keep a separately checked replacement, such as an axiom in place of a failed proof.

A zero exit status alone does not establish that every original proof passed or that a theorem uses no axioms. Suppressing a diagnostic about a failed proof is different from catching the exception. A source build can fail even when the module’s message log shows no error.

Two formal theorems cover different scopes. The single-session theorem (`Leap.Statement.kernel_sound`) applies to calls within one checking session. The multi-process build theorem (`Leap.Statement.MultiProcess.kernel_sound`) tracks declarations across separate sessions, module imports, and saved copies of kernel state.

Each imported section or loaded state points back to the operation that produced it, forming a directed acyclic graph (DAG). Both theorems include the same two examples, one in which the kernel accepts a definition and one in which it refuses a definition. Each example uses a single session. The build theorem itself includes no example of one process importing a module from another.

## When the guarantee applies

The source checks below support [four uses of the kernel](#6-what-each-result-means), provided four conditions hold.

1. **Verify zero admitted proof steps.** Both theorems are proved on Lean 4.36.0 with no admitted steps (`sorryAx`). Verify this on the revision under review by running `lake env lean -DmaxHeartbeats=20000 scripts/end_walk.lean` from `kernel/verification/refinement/`. If a change introduces an admitted step, the guarantee becomes conditional until that step is closed.
2. **Accept the trusted base and hash assumption.** You must trust the Rust compiler and the [assumptions about the computer and operating system](stateful-layer-premises.md). The theorem also allows an explicit alternative outcome, `MultiProcess.HasBlake3Collision`, in which two different kernel sections committed in the runs under consideration have the same BLAKE3 hash. Concluding soundness requires ruling out that outcome.
3. **Assume no external tampering.** Outside actors must leave Leap’s files and processes on the machine alone. Leap’s own code must still preserve the bytes it writes and reads.
4. **Trace every import and saved state to a compatible producer (§4).** Every imported kernel section and every load of saved kernel state must match the exact bytes produced by an earlier operation in the same run or another run at the same kernel revision. This includes local files, the libraries shipped with Leap, and downloaded archives reused in later builds. For distributed files, you must trust both their production and their delivery, even on a machine that builds offline.

## 1. Which sources and calls the check covers

Application source paths below are relative to `leap/src/` unless noted otherwise. File and line references point to the revision recorded in the `Production-source` trailer of the commit that logged the source check (revisions before the crate rename keep those files under `elab/src/`). From the repository root, print that revision with

```sh
git log -1 --no-merges --grep='^Production-source: ' --format='%(trailers:key=Production-source,valueonly)' -- lab/ideas/kernel-soundness/production-applicability.md ideas/kernel-soundness/production-applicability.md
```

For a release, compare that revision against the release sources under `kernel/`, `leap/`, and `release/build.sh`. Inspect every change that affects the evidence below and renew the four verdicts for that release, following the call alphabet and release checklist below.

Each entry below lists **Question** followed by **Source check**:

### Is this the kernel represented in the proof?

`kernel/verification/audit/check-image.py` compares the kernel's Rust sources, package description, locked dependencies, and build script against `Generated.stamp`, the record of the translation into Lean.

All 20 packages in `kernel/Cargo.lock` match `leap/Cargo.lock` by version, source, and checksum. Building the full application enables additional dependencies for `cc` (`jobserver` and `libc`), `bytemuck` (`bytemuck_derive`), and `num-bigint` (`serde`). The system-interface library `leap-sys` also uses `rustix` 1.1.6.

### Do the build settings agree?

`release/build.sh:50–56` selects the 64-bit x86 build and the `measure` settings, which inherit termination on panic from `release`. The kernel’s `diagnostic` feature is off (`leap/Cargo.toml:31,42–54`). Debug assertions and overflow checks are off, matching `kernel/verification/aeneas/translate.sh`.

### Which code calls the kernel?

Only five files under `leap/src/` call into the kernel, namely `build/checkpoint.rs`, `build/driver.rs`, `kernel.rs`, `kernel/report.rs`, and `kernel/worker.rs`. The first two use only the helper that computes a file path. Direct local checking is test-only (`kernel/worker.rs:436–440`). The kernel worker runs all production checks.

### Are the calls modeled?

Of the 41 operations used, 26 are in `Call` (the proof’s list of session operations) and 15 in `MultiProcess.Call` (its list of module operations). `name_text` is unused, while `term_counts` and the unmodeled `Input::count` are test-only.

Seven helpers handle paths (`snapshot::path`), spelling (`is_special_name`), universe arguments (`universe_args`, `UniverseArgs::as_slice`), diagnostics (`Error::exception`, `Error::provisional_constants`), and checking limits (`with_limits`).

### Call alphabet and release checklist

`MultiProcess.Call` and `MultiProcess.CallReturn` in `kernel/verification/refinement/src/LeapRefinement/Statement/MultiProcessAPI.lean` extend the session alphabet `Call` in `src/LeapRefinement/Statement/KernelAPI.lean`. A successful `writeBootstrap` event records the bytes published by the rename even though the Rust function returns unit.

| Category | Rust entry point | Return or handle | Consumer under `leap/src/` |
|---|---|---|---|
| **Session operations (`Call`)** | `Input::new`, builders, `declare`, `flush`, `checkpoint`, `commit_checkpoint`, `rollback`, queries, inspections, memory calls | `CallReturn` | `kernel.rs`, `kernel/report.rs`, `kernel/worker.rs` |
| **Root creation** | `Input::new_root(threads)` (`parse.rs`) | `InputId` (`root = true`) | `kernel/worker.rs` |
| **Module identity and root view** | `Input::name_native_module(index, name)`, `Input::enter_root_view(index, name, imports, partial_axioms)` (`parse/views.rs`) | `Result<()>` | `kernel/worker.rs` |
| **View naming and inspection** | `visible_constant`, `declaration_name`, `declared`, `display_name`, `repeated`, `view_generation` (`parse/views.rs`) | `Name` / `bool` / `u64` | `kernel.rs` |
| **Module artifacts** | `begin_module_artifact`, `commit_module_artifact`, `rollback_module_artifact`, `import_module_artifact` (`artifact/{mod,io}.rs`) | `ModuleCheckpoint` / `Section` / `()` / `Provenance` | `kernel/worker.rs` |
| **Bootstrap snapshots** | `snapshot::write_bootstrap`, `snapshot::load_bootstrap_mapped`, `snapshot::load_bootstrap_mapped_root` (`snapshot.rs`) | `io::Result<()>` / `io::Result<InputId>` | `kernel/worker.rs` |
| **In-process freeze/thaw** | `snapshot::freeze`, `snapshot::thaw` (`snapshot/thaw.rs`) | `Result<Arc<Frozen>, (io::Error, Input)>` / `InputId` | `kernel/worker.rs` |
| **Checking pools** | `checker_pool`, `Checkers::clone`, `Input::bind_checkers` | `PoolId` / `()` | `kernel/worker.rs` |

Applying `Leap.Statement.kernel_sound` or `Leap.Statement.MultiProcess.kernel_sound` to a release requires checking five items:

- **Source and build match.** Run `python3 -I kernel/verification/audit/check-image.py HEAD` against the release revision to verify kernel sources, `Cargo.toml`, `Cargo.lock`, build script, extraction inputs, and generated Lean image against `Generated.stamp`. Verify that the release builds that kernel with matching target pointer width (`Usize`), feature flags, conditional compilation, overflow and debug-assertion settings, and `panic = "abort"`.
#### Call inventory

Audit every public kernel call in each configured mode (`leap/src/build/{checkpoint,driver}.rs`, `kernel.rs`, `kernel/{report,worker}.rs`), including wrappers, imports, and callbacks. `ConsumerCallsCovered` (`ReleaseAudit.Coverage`) checks supplied entry lists against `Call`, and `MultiProcess.ConsumerCallsCovered` (`ReleaseAudit.DagCoverage`) checks supplied entry lists against `MultiProcess.Call` plus the exempt `snapshot::path` helper.

Neither establishes list completeness. `Input::count` and the standalone NDJSON reader `read_and_check` are outside both modeled alphabets. Account for `with_limits` scopes and cancellation polls, `is_special_name`, `universe_args` / `UniverseArgs::as_slice`, and `Error::exception` / `Error::provisional_constants`.
#### Safe-caller and execution rules

Safe Rust enforces the borrow, exclusive-access, and move rules (`CallerBorrowing`, `MultiProcess.CallerBorrowing`), synchronous calls pair returns with invocations (`CallReturnPairing`, `MultiProcess.CallReturnPairing`), and `panic = "abort"` ends the process on panic so no input is reused after an unwind (`NoReuseAfterUnwind`, `MultiProcess.NoReuseAfterUnwind`).

Verify that unsafe code, foreign calls, native callbacks, and forked workers preserve live resources, avoid overlapping calls on a single lane, and leave inherited kernel handles untouched.
- **Host effects and pool handles.** Verify that checking-pool clones, binds, thread entry, and drops match the host rules (`src/LeapRefinement/Host/WellBehaved.lean` and `src/LeapRefinement/Statement/MultiProcessHost.lean`), and that mapped backing files stay byte-stable through the last read by every user.
#### Producer linkage (multi-process theorem)

Establish `ArtifactProvenance`: every successful import matches an earlier successful module commit with the exact same bytes and BLAKE3 hash (`importMatch`), every successful bootstrap load matches an earlier successful bootstrap write of the exact same bytes (`snapshotMatch`), and event order plus producer edges admit a strict ranking.

Verify `MultiProcess.ExternalStagingUnmodified` for writes relied on by loads (no other writer modifies a staged file before rename), trace pre-existing local, cached, and downloaded files to their producers, and retain the theorem’s `MultiProcess.HasBlake3Collision` alternative.

## 2. Code outside Rust’s automatic memory checks

Both the kernel and the application forbid `unsafe` Rust (`kernel/Cargo.toml:13`, `leap/Cargo.toml:38`). The worker uses `mimalloc` for memory allocation. Leap’s own code that bypasses Rust’s memory-safety checks on this path lives in `leap-sys`, the library that calls operating-system and runtime functions. Below, `worker.rs` means `leap/src/kernel/worker.rs` unless noted otherwise.

Each entry below lists **Operation** followed by **Why it preserves the kernel’s data**:

### Lean runtime

Although the binary links Lean’s runtime, the worker enters at `leap/src/main.rs:64` and decodes requests into an empty store. It never opens the application’s memory-mapped modules, calls native Lean code, or runs Lean callbacks. The shared storage functions in `env.rs:663–723` are used only by the process building multiple modules.

### Memory allocation and process control

The worker configures allocator options, releases memory, and writes profiling data before exiting. It sets process restrictions and asks Linux to terminate it if a specified parent exits. None of these calls receives a reference to kernel data (`main.rs:58`, `worker.rs:4513–4547`, `leap/leap-sys/src/{allocator,process}.rs`, `leap/leap-sys/src/{allocator,profile}.c`).

### Reading large files

Memory mapping lets the worker read a **saved image** (a file holding the kernel state after checking several modules) straight from disk. `map_immutable` opens a read-only mapping (`artifact.rs:354`, `worker.rs:4469`), and `release_mmap_pages` lets the operating system discard clean pages and read them back later.

The backing file must retain the same bytes through the last read by every user, including users of a shared mapping (§4). Recovery truncates only status and trace logs (`build/recovery.rs:234–256`).

### Measurement and scheduling

`leap/leap-sys/src/perf.rs` reads performance counters into local variables, and `yield_to_zygote` lowers the session thread’s scheduling priority (`build/recovery.rs:522`, `worker.rs:3486`, `leap/leap-sys/src/uv.rs`). Neither accesses kernel data.

## 3. Who owns each checking session

The formal proof specifies permitted executions as `Runs` (for one session) and `MultiProcess.Runs` (for multi-module builds). The properties below connect those specifications to the kernel worker.

**Calls and replies.** The main connection and each additional session run on their own threads. Each thread owns its kernel state and processes requests in sequence, so every call returns to the thread that made it. Rust enforces exclusive access during changes, and any panic stops the process. The listener threads that accept new sessions and cancellation signals never touch a session’s kernel state (`worker.rs:2575,3187,3280,3535–3554`).

**Background checks.** Each connection has a pool of checking threads. The worker keeps a handle to that pool for the lifetime of the process and copies the handle into each kernel input before use (`worker.rs:2670,3158–3174,3482,3675,4372`). An idle checking thread may retain its own handle even after an input is discarded. Each thread runs one task at a time and sends the result back on that task’s reply channel (`kernel/src/parse/checkers.rs:25–50,116–159`).

**Cancellation.** Each connection’s request thread stores its connection in thread-local storage so `with_limits` reads the right cancellation flag for each batch. The worker clears the flag before reuse, and the cancellation listener sets it for the targeted connection. The kernel notices cancellation when it checks that flag (`worker.rs:3179,3209,3260,3680,3995,4034,4217`, `kernel/src/limits.rs:129–131`).

**Creating and ending sessions.** When a build forks a lane or the editor forks a worker from its template, the child leaves the inherited worker connection alone and opens its own (`build/driver.rs:899`, `build/checkpoint.rs:1152`, `lsp/template.rs:155–163`, `build/lsp_env.rs:811–831`).

On retirement, the main worker drops its kernel before waiting for active sessions to finish. No session can retire the main worker. On a quit request or a closed connection, the main worker exits without running the kernel’s destructor (`worker.rs:2703–2724,3557`).

**Sharing state.** The worker can freeze a checked kernel state so multiple sessions can start from it, each receiving its own working input. The sharing test counts references to the cache of decoded pages independently of the underlying file (`kernel/src/storage/page_cache.rs:72–88`).

A background image writer receives its own input from the frozen state and counts as active until it finishes. Its helper thread only releases clean pages and exits before the writer finishes (`worker.rs:3223–3245,3397–3470`).

**Numeral size limit.** The process reads `LEAN_NAT_MAX_SIZE` once into a process-wide `OnceLock` via `limits::configure` (called explicitly by the host or on first initialization of the `DECLARING` thread-local limits while `Rules` is empty), and `kernel-worker` inherits the variable from its parent process environment (`kernel/src/limits.rs:11–95`). Parsing follows stock Lean 4.36's base-10 `strtoull` end-check rules: an unset or malformed value gives 128 MiB, `0` sets a zero-byte ceiling, a representable negative value wraps modulo `2^64`, and overflow saturates to `u64::MAX`. Each checking entry reads `Limits::declaring()` once and threads its `Config`, `with_limits` preserves the config (`kernel/src/limits.rs:103–116`), and the two isolated checks (`builtins::validate`, `kernel/src/builtins.rs:127–135`, and native schema verification in `Engine::without_native`, `kernel/src/nbe.rs:1939–1951`) stay fixed at `Config::DEFAULT` (128 MiB). The proof allows an arbitrary `Config` at each read of the limits, including reads by different jobs and processes. Like Lake, Leap leaves `LEAN_NAT_MAX_SIZE` out of its build cache keys. Raising the ceiling can let the kernel or worker run out of memory.

## 4. Where the bytes came from

Leap can import a module’s kernel section or load a saved **image** of checked modules. In the proof, `ArtifactProvenance` records the links back to contributing operations. Every successful import requires an earlier successful commit, in the same run or another run, with the exact same bytes and hash (`importMatch`).

Every successful image load requires an earlier successful image write, in the same run or another run, with the exact same bytes (`snapshotMatch`). Follow these links through the contributing operations in the same run or in earlier runs at the same kernel revision, including the modules used to build each image. The hash-collision alternative applies only once these links are established.

Each entry below lists **Source** followed by **How to identify the producer**:

### A module built from source

`build/driver.rs:3962–3969,4022–4044` writes the kernel section returned by `commit_module`. If a file already exists under its content hash, the bytes actually read from that file still need a matching producer (`artifact.rs:282`).

### A module converted from Lean’s own compiled file (`.olean`)

Leap can use a converted `.olean` file in place of a local build, calling it a **stand-in**. It opens a module, strictly checks every new declaration without replacements, and commits the module (`build/driver.rs:3592–3646`, `worker.rs:707–768,3888–3894`). Any declaration already available from an import can be reused under the adoption rules below.

### A cached module packaged for a different set of imports

Leap checks the new declarations and commits a fresh kernel section. Both the sequential and parallel paths store the returned bytes. The parallel path skips the check request when all declarations are already available or the list is empty (`build/checkpoint.rs:495–536,1983–2006,2084–2104,3822–3904`, `worker.rs:657–690,1839–1855`). Pre-existing files require the same producer check as source builds.

### Images saved during a build

Trace every module used to build the image, including any prefix loaded from a prior image. The worker calls `write_bootstrap` for both intermediate and final images (`build/driver.rs:2036,2083`, `worker.rs:3437–3439,3953,4306–4334`). Every later copy must preserve those bytes.

### Local files and reused mappings

Account for the user cache, workspace files, imports from before a build starts, and any store the worker has permission to read. For a root image reused from `ROOT_IMAGE_CACHE`, trace the file already mapped in memory (`worker.rs:4447–4452`). Paths, build identifiers, permission records, and matching hashes alone cannot establish producer history. Unused files need no producer.

### Shipped libraries and downloads

`release/build.sh:60` copies the toolchain’s prebuilt libraries into the release, and `release/build.sh:94` (`bundle-programs`) pre-builds and bundles toolchain startup snapshots (`kernel.image` under `programs/snapshots/`, built by the release’s `leap-elab` over `root/toolchain` via `bundle_toolchain_startup_snapshots` in `cli.rs`).

`build/dependency_cache.rs:17–24,84–95` downloads libraries from the configured server (`LEAP_CACHE_URL`) and checks each archive against a SHA-256 digest from that same server. Because Leap can import these sections and load these bundled startup snapshots without re-checking their declarations, the release builder or server must supply the output of compatible kernel runs, unchanged in transit. This applies equally to later builds that reuse an earlier download.

**Reusing a declaration.** For a stand-in, `check_stand_in_adoption` compares an incoming declaration with an existing copy already installed from an import. It checks the signature, declaration kind, and permitted visibility, and compares bodies where required, including theorem proofs on replay.

An imported theorem can also supply a requested axiom without exposing its proof. Because Leap stores the already-installed declaration, the earlier check of that declaration carries the guarantee (`meta/visible.rs:335–440`, `build/driver.rs:3552–3563,3633`, `build/checkpoint.rs:438–451,5925`).

**Reusing a cached section.** After a private edit, Leap can select an earlier artifact as the basis for restoring kernel state. It checks the public, meta, and kernel interface digests, the direct imports and their flags, and the dependency hashes in the manifest.

These checks let downstream modules keep using the earlier artifact. Trace the bytes of the section Leap actually selects to their producer, even when both versions expose the same interface (`build/checkpoint.rs:336–347,2298–2310,4748–4755,4858–4881`, `build/interface.rs:1051,1095`).

**Completing an import.** For a synchronous import, the client waits for a successful worker reply before recording the section as installed. If a replacement worker is taking over, the original worker forwards the module index and hash of a successful user-cache import to it before replying (`worker.rs:1123–1132,1167–1176,3760–3787`).

When a packed image is used, `KernelSources::image_module` and `KernelSources::image_index` remap indices for the corresponding `ImportSection` and `EnterRoot` requests (`worker.rs:151–163,1432,1496–1506`). Before sending, `import_section_async` and `import_cached_section_async` drain one reply if the shared pending count is at least 256 (`MAX_IN_FLIGHT_IMPORTS`, `worker.rs:1143–1155`) and 16 (`worker.rs:1185–1196`) respectively.

The client saves the first `import_failure` and drains pending replies through `drain_ready` and `drain_imports` before barriers, can start loading a bootstrap image asynchronously via `load_bootstrap_image_async` (where `await_bootstrap_image` or `Worker::finish` consumes the bootstrap reply via `finish_bootstrap`, `worker.rs:1298–1326,2196–2206`, `build/driver.rs:2109–2110`, `build/checkpoint.rs:1258–1259,1324–1326`), and can pipeline `import_section_async` and `begin_module_async` behind in-flight imports because those async requests do not call `finish` unless `pending`, `deferred_failure`, or `import_failure` is set (`worker.rs:1142–1158,1534–1560,2156–2207`, `build/driver.rs:907–916`, `build/checkpoint.rs:2671`).

If a live worker refuses a synchronous import from the user cache, the build can roll back and rebuild from source (`build/checkpoint.rs:587–614`).

**Publishing an image.** The proof requires that no other writer modify a staged file before it is published (`MultiProcess.ExternalStagingUnmodified`). The kernel serializes writes within a process, creates a fresh temporary file, and renames it into place (`kernel/src/snapshot.rs:49–90,119–140`).

Background writers use distinct numbered destinations (`build/checkpoint.rs:2913,3182,3319`). A cache writer holds exclusive access while publishing a directory and can write an image directly, link an existing file, or copy its bytes into that directory (`build/cache.rs:203–219`, `build/checkpoint.rs:3441–3455,4504–4513,5098–5110`). Replacing a directory entry leaves an already-mapped file intact.

## 5. Local process isolation

The worker verifies that clients connecting to its session sockets or sending cancellation messages have the same operating-system user ID. It keeps the file recording module-reuse permissions in a private directory and refuses to follow symbolic links when opening it (`worker.rs:2834–2864,3192–3196,3288,3539`). These checks are separate from the theorem. The assumption against outside interference still applies.

## 6. What each result means

All four verdicts below depend on the conditions above, including the producer history of every dependency used in the run.

| Use | Result covered by the theorem under those conditions |
|---|---|
| Kernel worker | A checking reply covers the declarations the kernel actually accepted. A successful module commit returns the hash and bytes of that module’s kernel section. |
| Build (`leap build` or `lake build`) | Each published module contains the committed kernel section. A failed source build publishes no artifact from that attempt. Suppressing a refusal diagnostic with `suppressElabErrors` still fails the source build. On success, check which declarations the module retained. Lean code can catch an exception or capture a diagnostic. The kernel checks any replacement separately. |
| Command line (`leap`, `leap exe`, `--run-main`) | Checking and building carry the same guarantee as a build. Running a checked program gives no guarantee about its runtime behavior. The standalone `leap-kernel` reader for line-delimited JSON (`read_and_check` in `kernel/src/main.rs`) is outside the claim. |
| Language server | For a completed document version, the editor receives the checking diagnostics for the submitted declarations, and an error-free result covers that version’s retained declarations. The server publishes no compiled module. |

**Worker replies.** The worker tries each permitted replacement in a separate check and keeps it only on success. Each refusal records either the accepted replacement or its absence. Strict checking allows no substitutions, and a rejected commit rolls back the module (`worker.rs:3882–3894,4135–4154,4200–4216,4270–4282`).

**Submitting a build.** Leap queues new declarations for checking (`meta/visible.rs:278`). It can forget an unsubmitted declaration, but forgetting one already declared in the kernel raises an error (`core.rs:1085–1089`). Each command submits the queued names still in the environment.

At the end of a module, Leap submits the module’s own constants (filtering out adopted imported realizations via `is_own_const`), waits for the worker, and processes any outstanding refusals before writing the module. The worker skips entries it has already confirmed or refused (`build/driver.rs:2601–2619,2634–2636,2658–2716,2782–2794`, `worker.rs:2394–2400`).

**Batch checks.** The reporter adds every refusal it receives to the build’s error list before deciding whether to display a diagnostic. For each affected entry in the module’s constants, `refusal_fallback` installs the checked replacement or removes the entry (`elab/log.rs:513–544,596–610`).

Either a reporting error or a nonempty refusal list fails the source build, even if Lean suppresses the diagnostic because it mentions a placeholder proof inserted during error recovery (a synthetic `sorry`). The driver returns the failure before publishing the module (`build/driver.rs:2615–2619,2634–2636,2700–2706,2726–2729`).

**Forwarded commands.** When Lean code runs another command, Leap can take the refusals for that command’s declarations out of the queue early. The batch reporter never sees those refusals (`elab/lean_meta/boundary.rs:2977`, `core.rs:908–913`, `worker.rs:1012–1016,4061–4064`).

The command reporter applies the same replacement rule. For an unsuppressed declaration, it emits a plain kernel error if structured reporting fails or if the command’s own log had no error and still has none. Errors inherited from earlier commands do not count. A surrounding command such as `#guard_msgs` can capture the messages (`elab/log.rs:190,550–594`).

**Suppression by the caller.** A forwarded command inherits `suppressElabErrors` from its Lean caller. Leap marks declarations added under that flag and applies the replacement rule without logging a diagnostic for those names (`elab/lean_meta/boundary.rs:2843,2860,2881`, `elab/log.rs:618–624`).

Whenever reporting a refusal adds no error to the command’s own log, Leap saves the reason separately. It passes those reasons back to the enclosing command when it restores the caller’s log (`elab/log.rs:568–594`, `elab/lean_meta/messages.rs:484–490`).

**Synchronous checks.** With `Elab.async false`, a refused `addDecl` throws an exception. Leap remembers the reason and the exception’s `MessageData` object for the current command (`elab/lean_meta/kernel_exception.rs:352–391`, `elab/initialize.rs:215`, `elab/lean_meta.rs:6056–6061`).

It recognizes that object directly or through wrappers up to depth 16 in `Lean.Elab.logException` and in calls to `Lean.logAt` at error severity. During those calls it records the reason when `hasSyntheticSorry` returns true or the outermost `MessageData.hasTag` test returns false. The latter test lets Lean discard a message under `suppressElabErrors` (`elab/lean_meta/boundary.rs:4418–4423`, `elab/lean_meta/messages.rs:960–1057`).

A forwarded command can return a synchronous refusal as an exception or send it directly to the caller’s logger. In the latter case Leap records the reason before calling the logger if the caller set `suppressElabErrors` (`elab/lean_meta/boundary.rs:2904–2914,2968–2977`, `elab/lean_meta/kernel_exception.rs:257–278`).

**At the end of the command.** If the command has no other errors, Leap adds the separately recorded reasons to the build errors. The driver also fails the build if an uncaught error exception reaches it without a logged error (`elab/log.rs:486–506`, `build/driver.rs:2534–2544,2556–2569`).

**Suppression and recovery.** The [build tests](../../../leap/tests/checkpoints/runtime.rs) cover both a [synthetic `sorry`](../../../leap/tests/fixtures/suppressed_kernel_refusal_fails_build.lean) and a caller that sets `suppressElabErrors`. With asynchronous and synchronous checking, the module’s messages show no error, yet the build fails and leaves neither an output artifact nor a user-cache entry. In the `suppressElabErrors` example, stock Lean writes a module containing the replacement axiom. Leap blocks the importer, an intentional difference from stock Lean.

**Capturing a logged error.** If the command reporter logs the error, it records no separate reason for that refusal. Restoring the log removes the later entries and updates the error count (`elab/lean_meta/messages.rs:1061–1082`, `elab/log.rs:208–214`). In the [capture test](../../../leap/tests/checkpoints/runtime.rs#L556), `#drop_bad` restores the saved log directly and `#guard_msgs` captures the expected error.

The test runs each case with synchronous and asynchronous checking. All four builds succeed and publish both modules. The declaring module reports no errors. In the importing module, `#print axioms suppressedRefusal` lists `suppressedRefusal` itself. The kernel accepted the replacement axiom.

In the [caught exception test](../../../leap/tests/checkpoints/environment.rs), [Lean code](../../../leap/tests/fixtures/caught_kernel_refusal.lean) handles the exception and the module builds. The [importer](../../../leap/tests/fixtures/caught_kernel_refusal_use.lean) uses `#print axioms` to distinguish the results. The replacement for `kernelProbeBad` names itself as an axiom. The proof accepted on retry for `flippedRetried` uses no axioms.

**A failed source build.** Only a successful source build records its output in the source cache. Without a reference build, Leap discards a failed module and blocks its importers. With a reference build, when the driver permits substitution, it rolls back the transaction and tries to install a stand-in.

If that succeeds, the stand-in becomes available to importers, while the original failure stays in the build report and causes a nonzero exit (`build/driver.rs:1246–1309,1338`, `cli.rs:3737–3742,3802,5724–5753,5773–5775,5801,5826–5831,5993–6016`).

**Running a target.** The command line runs the same checks. `--run-main` can execute a target that passed checking even when it differs from the reference build. It runs before any stand-in replaces that target and skips failed targets (`build/driver.rs:1267–1271,3931–3935,4153`, `cli.rs:7622–7641,7719`).

**Editor diagnostics.** The language server marks each command as in progress and pipelines asynchronous kernel checking with at most one pending batch behind elaboration (`pending_kernel`, letting commands with no queued declarations pass without draining at `build/lsp_env.rs:1848–1854`).

Before submitting the next command’s declarations, before serving an interactive request, and at end-of-input, it drains any in-flight batch through `drain_pending_kernel!` and attaches its refusal diagnostics to that command’s snapshot (`build/lsp_env.rs:1523–1589,1658–1687,1831–1973`).

The three branches that return `Cancelled` take `pending_kernel` and attempt rollback without invoking `drain_pending_kernel!` (`build/lsp_env.rs:1594–1601,1649–1656,1814–1823`). When imports from `begin_module_async` or `import_section_async` are pending, the end-of-input branch calls `flush_imports` (`build/lsp_env.rs:1639,1658–1662`) and submits and drains any remaining declarations before completing the version.

The server reports separately recorded refusals as plain errors if the command has no other unreported error, and handles uncaught command errors that logging missed (`elab/log.rs:408–417`, `build/lsp_env.rs:1760–1780`). Each unsuppressed refusal remaining in the queue produces an error diagnostic, with plain text if formatting fails.

Forwarded commands can take named refusals early as above. The caller can request suppression, and the server applies the same replacement or removal rule (`build/lsp_env.rs:1604–1703,1826–1973`, `elab/log.rs:449–482,550–594,618–624`). Wait for the file’s progress indicator to clear, or for `textDocument/waitForDiagnostics` to finish for the requested version (`lsp/worker.rs:814–819,942–948`).

**Edits and cancellation.** After an edit, the server restores the saved state of the unchanged prefix, including which messages were suppressed.

It first tries to retract the open module’s tentative kernel layers after a saved checkpoint via `rollback_to_command` (`Request::Retract`), keeping the already-checked prefix layers in the worker when the prefix hash matches, and falls back to `rollback_module`, `begin_module`, and resubmitting the prefix (discarding the new refusal list) if there is no checkpoint or rollback returns `false`, while `Err` propagates (`build/lsp_env.rs:1386–1407`, `worker.rs:1638–1706`).

The verdict for that prefix rests on the original checks and the diagnostics saved with each command, which the editor receives again. Cancellation rolls back to the last completed, non-pending command (`snap_idx.saturating_sub(1)` when `pending_kernel` is active) and leaves the interrupted version unfinished (`elab/app.rs:499,539`, `build/lsp_env.rs:1368–1408,1491–1512,1649–1657,1814–1823`). Libraries the editor loads from the build directory still require the earlier runs in §4 (`build/lsp_env.rs:526–544`).
