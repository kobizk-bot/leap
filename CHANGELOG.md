# Changelog

## Unreleased

- Releases are published as GitHub Releases of zksecurity/leap, and the installer and `leap update`/`leap toolchain` find them there. An installation older than this release looks for updates on the old release server: run the installer once (`curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh`) to move it over.
- Incremental `leap build` and `leap lean` cache workspace prefix dependency sets and `mmap`ped snapshots (`ws-sets`/`ws-snapshots`) with async kernel image loading, lazy `mmap`ped IR function rows, compact `lean-rt` function metadata, lazy native binding, one-shot initializer bytecode execution, single-module parser scratch release, and binary plan caching, cutting warm edit latency and peak anonymous memory well below `main` (and below stock Lean on `DagSim` and no-op builds) with zero idle resident memory.
- Concurrent `leap build` invocations sharing `~/.cache/leap` coordinate source-elaborating lanes through a memory-adaptive `flock`-backed machine lane pool (`lane-slots/`), scaling concurrent lanes by available RAM and enforcing cgroup/host headroom and a 14 GiB combined used-RAM ceiling during heavy waves so two concurrent worktree builds stay below stock's peak anonymous memory with zero OOM kills and no solo regression.
- A program that walks every declaration of a project built from source by Leap finds the same declarations as with stock Lean, except one: the walk of one large verification project counts one `NonVacuous` declaration fewer.
- Removing or reinstalling a Leap release no longer breaks a build that is running on it: active releases stay intact until their builds end.
- Commands no longer count more heartbeats than stock Lean (none of the measured commands exceeds stock's count).
- Large kernel-verification modules elaborate faster: term instantiation and abstraction use constant-time lookups and native fast paths, info trees are frozen once per command instead of repeatedly, and command scopes, open declarations and section variables are cached across frames.
- Cache path-dependence classification fails closed on any unverified `getFileName` observation (including derived non-path values such as `utf8ByteSize`, parity branches, and cross-command `IO.Ref` memoization leaks); commands, attributes, and linters that observe `Core.Context.fileName` stay portable across checkouts (with package-relative file reads tracked for edit invalidation) only when an isolated perturbed-prefix replay proves their environment updates, messages, global `ST.Ref` writes, and package-relative IO are independent of the checkout prefix, alongside static relative `include_str` expressions.
- Tactic subgoal tag suffixes (`split` `isTrue`/`isFalse`, `refine`/`calc`/`change`/`show` numbered tags, `match` `match_i`, `calc.step`, and `conv` `congr` tags) append before hygienic macro scopes matching Lean's `Name.append`/`appendTag`, fixing `Case tag not found` errors after hygienic tactics such as `by_cases`.
- Module finalization and LSP rollback submit only constants owned by the current module to the kernel worker, reusing adopted realizations already merged in the module's kernel imports instead of re-submitting them as conflicting duplicate declarations.
- `subst_core` and `intro_subst_eq` enforce `Eq.ndrec`/`Eq.rec`'s 1-/2-binder motive arity (matching Lean's `mkEqNDRec`/`mkEqRec`), rejecting `let`-bound motives so `unifyEq?` and `nomatch` fall back cleanly on equalities over `let`-declarations.

## 4.36-0.8

- Switching to a sibling target in the same workspace reuses the cached kernel state of shared modules instead of replaying every upstream module from scratch.
- First-use builds over existing stock `.olean` files batch small modules per lane, compile precompiled dependency modules in parallel, skip redundant initializer and elaboration-view setup when not needed, and check stock `.olean` freshness inside the initial workspace resolver pass.
- Incremental interface-cache repacking resets the kernel worker's name memo across forked sessions so repacked modules resolve constant names cleanly, and withdrawing a stale checkpoint no longer resurrects from queued directory events or loops re-publishing the same cached entry.
- Sibling target switches and single-file edits reuse the workspace dependency set's shared region pack, startup prefetch list, and kernel-equivalent baseline workspace kernel images across private `module` edits without repacking unchanged intermediate modules, preserve header-only tracking for scanned sibling `.lean` files, deduplicate read-only Git queries within a command, canonicalize dependency-set memos, defer full dependency parser compilation for single-module rebuilds, and update `.lake/leap/set` without re-reading unchanged artifacts.
- Incremental interface-cache repacking decodes candidate artifacts and runs kernel checks concurrently across parallel kernel-worker sessions instead of serially on the zygote, while installing repacked modules lazily into the build environment.
- Parallel builds synchronize cached kernel imports inside lanes (forwarding commits across kernel restages and falling back cleanly if a module was already begun), drain replayed lane imports before checking, and propagate pipelined zygote import errors instead of dropping them, fixing concurrent-worktree `kernel artifact import is not installed` and `is entered already` errors.
- Fresh worktrees reuse cached dependency sets (including modules that inspect `getFileName` for package-relative files or local suffixes without embedding their checkout path, multi-segment `include_str` expressions, and `IO.FS.createTempFile` / external toolchain binary reads such as `bv_decide` + `cadical`), and any build lane that terminates records its concrete cause (kernel session error, signal, panic, OOM, or timeout) directly in build output and logs.
- `lake env lean`, `leap env lean`, and the `lean` shim write stock-compatible `lean` diagnostics to stdout with empty stderr on normal runs, omitting Lake progress banners and failure summaries, preserving exact CLI file paths, and matching stock header-error messages.
- Metavariable-context synchronization ignores shadowed delayed assignments on metavariables that also have a direct `eAssignment` (matching Lean 4's `MVarId.assign`), and the task scheduler tracks whether a promise resolver itself was shared across threads and whether another runtime or handoff lives in the same process, fixing async linter hangs when a task awaits a promise whose read-only task handle was stored in a shared `IO.Ref`.
- Public and kernel interface digests hash constants structurally (ignoring store interning IDs, hash-consing sharing, and hygienic macro-scope counters), canonicalize unordered records and exported extension entries, and omit stock's `privateConstKindsExt` in favor of hashing original axiom kinds directly, so the first private edit to a module after converting stock `.olean` files hits the incremental interface cache without cascading downstream rebuilds.
- Parallel builds wake the zygote installer whenever `publish_cached` marks a ready module uncached, a stale checkpoint is withdrawn, or a deferred import settles synchronously, preventing `no lane running and no module ready while some are unpublished` panics on partial-cache worktree builds.
- Auxiliary declaration naming matches stock Lean 4.36's `auxDeclNGen` semantics across `where finally`, `realizeConst` and memoized cross-branch realization replays, `autoParam`, `unsafe` elaboration, `fun_induction`/`fun_cases`, structure/elaborator command-level forks, and MData-preserving `auxLemmasExt` caching, eliminating stock `.olean` conversion mismatches such as `ByteArray.utf8DecodeChar?.assemble₁._proof_3`.
- A program that walks every declaration of a project built from source by Leap can find a few more declarations than with stock Lean: 87 more of about 182,600 on one large verification project. Commands still exit normally; only the declaration count differs.
- Removing an installed release while a build that uses it is running makes that build stop with a panic naming a missing `.oleap` file under the removed release's directory. Run the build again: it resolves the installed release afresh.

## 4.36-0.7

- `leap lean` accepts `-Dname=value` and `-D name=value` for the requested file. Changing these flags keeps the project's default build cache separate.
- Kernel checks retain each declaration's heartbeat and recursion limits through deferred checks and replay. Kernel queries use the checked declarations from the requested environment.
- Workspace builds and the editor track changes to native libraries, symlinked sources and files read during elaboration. Cached stock modules are tied to the workspace and the artifacts used to build them.
- `lean --run` distinguishes scripts by module name and Leap build, including when two scripts have identical contents.
- A kernel query about a staged auxiliary declaration respects its local limits before publication. If the check exhausts its budget, the auxiliary declaration stays out of the checked kernel environment.
- `leap build` honors `-D` options in Lake’s `weakLeanArgs` and `moreLeanArgs`. Like `lake lean`, `leap lean` skips `weakLeanArgs` for the requested file and applies the root package’s settings to scratch files outside declared libraries.
- The editor honors Lake’s `moreServerOptions` and `-D` flags in `moreGlobalServerArgs`. Build-only flags stay out of the editor’s settings.
- `leap env lean`, `lake env lean` and the `lean` command supplied by Leap use Lean’s defaults plus explicit flags for the requested file. They keep these results separate from builds that apply the lakefile’s settings.
- Before publication, each release must compile and load a precompiled Lean module from a cold cache using the LLVM tools in the downloaded archive. The test also checks the result of running the module’s code.
- Leap stores compiled Lake configuration files in `.lake/leap/config`. Switching between Leap and stock Lake in the same workspace leaves stock Lake’s `.lake/config` intact. If an earlier Leap build already caused an incompatible header error in that directory, move `.lake/config` aside and rerun `lake build` to regenerate it.
- When you switch build targets, Leap reuses native libraries compiled for shared imports if the module artifacts and the way they call other functions are unchanged.
- `leap build` and `leap lean` replay cached warnings from dependencies imported by the requested targets. These warnings count toward `--wfail`. The `lean` command and `leap env lean` skip cached dependency warnings.
- Builds invalidate cached modules when files probed via `System.FilePath.pathExists` or `IO.FS.metadata` are created, deleted, or restored, and avoid serving stale hits after directory or `readDir` changes.
- `leap build` supports Lake `:facet` target specifiers (`:olean`, `:leanArts`, `:exe`, `:default`, trailing `:`) alongside paths containing colons, and rejects unknown or unsupported facets with clear diagnostics.
- `guard_hyp` resolves hypotheses with leading implicit or instance binders without prematurely inserting implicit arguments.
- Metavariable instantiation uses Lean 4.36’s two-pass delayed-assignment handling, and `revert`, `assert`, `subst`, and `rw ... at` preserve raw goal metavariables and free-variable aliases across proof segments and `linter.unusedVariables`.
- Non-`module` (legacy) files inherit parser extensions from transitive non-public `meta import` chains behind `module` imports, while `module` files continue to require `public` or `import all`.
- Incremental builds can restore the kernel state of unchanged workspace modules. If a cached module is stale, Leap discards that snapshot and rebuilds the affected state.
- If the kernel process fails to open a session during a parallel build, Leap stops with an error and reports any out-of-memory kills observed during the build.
- A metaprogram that catches a declaration type mismatch can still encounter a difference from stock Lean. If the check used part of its heartbeat budget, Leap can give recovery a fresh budget and introduce a named axiom where stock Lean leaves the name unavailable. The rejected proof is discarded. Use `#print axioms` on a downstream theorem to see whether it depends on that axiom.
- Leap’s kernel can time out on proofs that stock Lean accepts at the same heartbeat limit. When comparing two applications of the same function, Leap can unfold the function body and repeat work for every copy of an argument. This affects some generated proofs. If you hit this timeout, check the unchanged proof with stock Lean.
- Reusing a stock `.olean` checks its declarations under the module’s effective `maxHeartbeats` and `maxRecDepth` settings (keeping explicit `0` unlimited). If the kernel refuses a stock `.olean`, Leap discards it cleanly and builds the module from source instead of accepting partial results or leaking options into later modules.
- When a `module` file declares a constant with a different definition than a same-named constant imported only privately through an intermediate module, Leap rejects the conflicting definition rather than allowing two distinct definitions of the same name in one import closure. When reusing stock `.olean` files, a conflicting non-`Prop` axiom declines reuse and rebuilds from source.
- When you switch between sibling files or build targets, Leap reuses the workspace catalog and checks each native library for changes. Workspaces with more than eight native libraries can reuse those checks across builds.
- Falling back from a stale workspace kernel snapshot clears stale client-side module registrations so subsequent kernel restaging and worker retirement succeed with complete checking.
- Dedicated kernel reconstruction records the active module before starting, and repeated kernel losses without an active module stop after a bounded number of retries with an error instead of replaying indefinitely.
- Leap follows Lean 4.36 when closing auxiliary theorems over local variables. It skips redundant checks when the context has no dependent let bindings, reducing heartbeat use in generated proofs.
- Parallel builds account for cgroup memory limits. When a worker is killed during concurrent builds and the system records an out-of-memory kill, Leap retries the affected module up to twice with fewer workers.
- Simp theorem preprocessing leaves inferred proposition types uninstantiated before matching negation shapes, matching Lean's `preprocessProof` so `by_contra` hypotheses on boolean equalities rewrite via `eq_false` and allow `↓reduceIte` to fire.
- Auxiliary declarations and compilation queue entries created during a Lean command are restored across speculative environment rollbacks and tactic-state replays even when a nested Lean callback commits them inside a rolled-back branch. User command elaborators also run under the module-scoped `_private.<Module>.0` auxiliary name generator, matching Lean's `Command.mkState` and preventing cross-module collisions on `_proof_*` / `match_*` names.
- Tactics that backtrack, including `repeat`, `repeat'`, `try`, `first` and `any_goals`, stop on interrupts and on heartbeat or recursion limits. Leap preserves the diagnostics from the interrupted attempt.
- `leap lean` reuses valid cached workspace plans across targets for owned source files without invoking Lake, stripping unrelated custom targets, executables, and native libraries while keeping default `.lake/leap/` state and dependency memos isolated from `-D` overrides; repeat edits validate unchanged cached inputs via compact per-workspace file stamps.
- Stock `.olean` conversion preserves well-founded and structural recursion metadata so downstream source builds can realize `.induct` and `.mutual_induct` principles, and adopts already-public realized theorems behind private imports cleanly.
- Leap can use more memory than stock Lean. In one large project, a full rebuild peaked at 16 GB where stock Lean peaked at 8 GB, and rebuilding modules that traverse every declaration in a large import closure peaked at 3.9–5.2 GB where stock Lean peaked at 1.5 GB.
- Leap elaborates the proofs within a module one at a time. On modules with many independent proofs, the wait after an edit can be up to twice as long as with stock Lean, which elaborates them in parallel.
- In the editor, opening a file in a large project can take several times longer than with stock Lean: in one project, 50 s instead of 6 s. In files with more than about a thousand lines, the wait after an edit can be two to four times longer than with stock Lean, and after saving an edit, switching to a file that imports it can take four times longer.

## 4.36-0.6

- Lean 4.36.0 toolchain support alongside Lean 4.35.0: `leap` picks each project's toolchain from `lean-toolchain` and installs it on first use.
- Prebuilt dependency cache for Mathlib `v4.36.0` (`fc4f59e577`) and its dependencies; stock `.olean` reuse converts Lean 4.36.0 builds.
- Full Lean 4.36.0 runtime and C ABI support, including in-process CaDiCaL for `bv_decide`, `Float`/`Float32` min/max, `ByteArray` comparison, and updated `Std.Internal.UV` primitives.
- Cross-declaration type-class instance cache persistence matching Lean 4.36.0.

## 4.35-0.6

- Releases are numbered `<Lean version>-0.<n>` (e.g. `4.35-0.6`), with a version-free `leap` front and `leap toolchain` subcommands that select and install each project's Lean version under `~/.leap/toolchains/VERSION`. Users upgrading from `v0.1.5` should re-run `install.sh` once for the new tag scheme.

- Language server: a file opened by an editor that sends no `dependencyBuildMode` builds its imports first, as stock's server does, instead of leaving them unbuilt. The first open resolves the file's own imports before the rest of the workspace, and the server returns the memory its workspace plan took.
- Stock `.olean` reuse over a Mathlib cache converts the ProofWidgets and ImportGraph widget modules and the modules over them, which v0.1.5 built from source: leap now names the declarations that macros, `deriving` clauses and syntax commands generate as stock Lean does.
- Reaching `maxRecDepth` or `maxHeartbeats` inside a tactic that catches it (`first`, `simp`'s loop check, `decide`) recovers as in Lean.
- `leap build`'s launcher holds 31–40 MiB while the build runs, where it grew to 173–211 MiB in a fresh Mathlib project.
- Pruning the snapshot cache no longer fails when another leap process exits meanwhile.

## v0.1.5

- Stock `.olean` files are reused over imports leap built itself, wherever the compiled interfaces match: many more modules convert in projects that mix the two. Switching a stock-built Clean (over a leap-built Mathlib) to `leap build` takes 204 s, down from 427 s.
- The edit loop on a stock-built project no longer stalls: rebuilding after a one-comment edit of a Clean gadget takes 2.7 s warm, where v0.1.4 took 95 s.
- Calls of Mathlib functions' reduced-arity forms are accepted when stock's and leap's builds agree on them.

## v0.1.4

- `leap build` reuses stock Lean 4.35.0's builds: each `.olean` file Lake takes as up to date (built by stock Lean or fetched by `lake exe cache get`) is converted once, checked by leap's kernel and kept in `~/.cache/leap`, instead of building its module. A file leap cannot verify is skipped with the reason printed, and its module is built from source. All of Mathlib converts.
- `leap build --no-olean` takes no stock `.olean` file: leap builds every module itself.
- Module artifacts are `.oleap` files, loaded lazily: a small `import Mathlib` project starts cold in seconds instead of minutes, and the dependency data on disk is much smaller.
- Lower build memory.
- A module's initializers take effect only in the modules that import it.
- Binary cache hits across checkouts of the same project, with download progress and one cached/built summary line.
- A no-op build after a build takes the cached plan; `leap cache status` counts each file once.
- `leap build` builds the default executables, and `leap exe` is faster.
- Builds of all of Mathlib no longer hang, and a build that runs leap again inside it (a package's build programs) no longer crashes.
- Language server: the first open of a file takes about 2 s, and completion is faster.
- The toolchain shims answer `lean --help`, `lean FILE` and `lake env`.
- Releases install into a versioned layout, and the binary cache is read from the release server's directory of the binary's Lean version (`/cache/4.35.0`).

## v0.1.3

Tagged but not released: its changes reach users in v0.1.4.

## v0.1.2

- Quiet Lake-style progress, Lake-compatible flags and log levels, and the `lean-toolchain` check.
- `leap update` (alias `leap self-update`), with update hints.
- File paths and custom Lake targets as build targets, `--targets-file`, and `leap cache status` / `leap cache clean`.
- The installer replaces an earlier install's elan link; language-server restart fixes.

## v0.1.1

- Mathlib's dependencies download from the release server's binary cache instead of building from source.
- Editor support: a language server for VS Code and other LSP clients, with `lean` and `lake` entry points and the elan toolchain link.
- Live build progress, `leap --version` and `--help`; executables written to Lake's `.lake/build/bin`.

## v0.1.0

- First release: `leap build`, `leap exe` and `leap lean` build Lean 4.35 projects (all of Mathlib, CompPoly, CompStark, the Aeneas library, Clean and veil) from source, with nothing from stock Lean, checked by leap's own kernel.
