# Changelog

## Unreleased

## 4.37-0.14

- Support for Lean 4.37.0: elaborator, meta layer, runtime, verified kernel (including Lean 4.37 partial-application structure eta), Mathlib, and binary caches.
- All caching, incremental-build, and compatibility improvements from 4.36-0.14 and the Lean 4.37 port:
  - A first build from `leap cache get` is faster for Mathlib (removing 4.36-0.13's first-build slowdown): the dependency snapshot ships with both its module visibility cache and its parser import plan, rebuilt automatically if incomplete.
  - `leap cache get` downloads 89 MB less for Mathlib: a dependency set's kernel image travels without the parts it shares with the release's own toolchain image, its fixed-width tables byte-transposed, and is rebuilt and checked on arrival.
  - Source builds scale up to sixteen module lanes when memory headroom allows (#419), with lower kernel-worker memory (#241) and faster elaboration, type inference, warm edits, and incremental builds (#327, #341, #357, #363, #371, #375, #380, #391, #396, #400, #431).
  - Out-of-bounds `Array.set!`, `Array.get!Internal`, and `Array.get!InternalBorrowed` in interpreted code (such as `#eval`) report `Error: index out of bounds` to stderr like stock Lean instead of returning silently, while `Array.setIfInBounds` stays silent.
  - Compatibility fixes matching stock Lean 4.37: `AlphaShareCommon` `LetE.type_` hashing/matching (#434), `instantiateMVars` compression write-back, pass-1 delayed-assignment handling, non-external subterm pointer identity, and cross-scope sharing (#388, #411), native simproc `MData` handling and `Lean.Internal.coeM` `resultIsOutParamSupport` gating (#385), `extraModUses` ordering (#383), realized-constant async kernel-check marker propagation (#399), command recovery (#417), shadowed-declaration restoration between stock `.olean` conversions (#331), and stdio flushing on fast worker exit (#329).

## 4.36-0.14

- A first build from `leap cache get` is faster for Mathlib (about 0.55 s faster, removing 4.36-0.13's known first-build slowdown): the dependency snapshot now ships with both its module visibility cache and its parser import plan, rebuilt automatically if incomplete, over a rebuilt Lean 4.36 core.
- `leap cache get` downloads 89 MB less for Mathlib: a dependency set's kernel image travels without the parts it shares with the release's own toolchain image, its fixed-width tables byte-transposed, and is rebuilt and checked on arrival.
- Warm single-file edits and targeted incremental `leap build` runs in large workspaces finish faster and use less memory by compiling imported `Lean.ParserDescr` entries lazily on first use, certifying initial scoped-import states, and deferring unopened scoped parser tables (#391), sharing imported reducibility indices across cached module views (#396), and trimming startup, cache-prefix, dependency-snapshot, and elaboration overhead (#327, #341, #357, #363).
- Out-of-bounds `Array.set!`, `Array.get!Internal`, and `Array.get!InternalBorrowed` in interpreted code (such as `#eval`) now report `Error: index out of bounds` to stderr like stock Lean instead of returning silently, while `Array.setIfInBounds` stays silent.
- Compatibility fixes matching stock Lean: `instantiateMVars` compression write-back, pass-1 delayed-assignment handling, and non-external subterm pointer identity (#370, #378, #387); native simproc `MData` handling and `Lean.Internal.coeM` `resultIsOutParamSupport` gating (#384); `extraModUses` ordering (#376); shadowed-declaration restoration between stock `.olean` conversions (#331); and stdio flushing on fast worker exit (#329).

## 4.36-0.13

- `leap cache get --baseline=ID` takes a workspace's dependencies as the published producer ID (the nightly build of main) built them, of the same Lean core and artifact format, as the workspace's dependency set, which builds then use as it is: for comparing binaries over the same dependencies. `leap cache build-baseline` and `leap cache pack-baseline DIR` make a baseline of a workspace.
- What a top package's build derived from its dependency set travels as a pack of the kernel image and one of the snapshot, without the startup caches, and enters a user's cache only for the dependency set the user's own workspace makes of the package's modules, from their sources and the artifacts it took under its own keys, and only when it loads over that set: a kernel image made over it serves a workspace of part of the set only when that workspace imports one of the package's modules.
- On a full disk, `bundle-programs` and dependency-set writes report the failed path and clean up incomplete copies and temporary sets (#232).
- A warm incremental build no longer aborts with `refusing to import uncommitted kernel section` when the kernel process is restarted after elaboration has begun (#242).
- Large incremental builds restore cached modules faster (eliminating repeated `.oleap` verification, redundant kernel freezes, and quadratic visibility/instance scans) and report throttled progress during long restore and dependency-kernel replay phases (#229).
- Incremental builds after a leaf edit in a large workspace start and finish faster (#265).
- Single-file and targeted incremental builds start faster with less fixed overhead across CLI planning, startup prefetch, and module setup (#275).
- Incremental builds cut CLI planning, cache-prefix lookup, and workspace dependency-set update overhead on large workspaces (#285).
- Builds and the language server load dependency snapshots faster using flat binary visibility and module-data caches and lighter single-target view setup (#291).
- Incremental builds cut startup CPU overhead across dependency-set index loading, import image construction, and one-shot module initializers (#299).
- Warm incremental builds skip redundant background startup prefetch reads when files are already resident in the page cache and reduce elaboration overlay and immutability-walk overhead (#305).
- Incremental builds speed up CLI cache lookups with a flat binary file-stamp cache, settled source-digest caching, and typed index reads (#312).
- Incremental builds cut CLI manifest hashing/hex-decoding overhead and startup image-entry, prepared-cache, and native-range lookup overhead (#322).
- Known issue: a first Mathlib build after `leap cache get` takes about 0.6 s longer than with 4.36-0.12: the Mathlib cache no longer carries the module visibility data, which the build then computes. A fix follows in a later release.

## 4.36-0.12

- The leap cache holds a package's build by a binary as a manifest of its index entries, which names the packs of its artifacts and of what its build derived from the dependency set; packs are named by their content, so that a release whose build makes the same artifacts as an earlier one's publishes no packs of them again. A get takes the derived pack of the workspace's top package apart, also after a get for another workspace took the package.
- Incremental builds reusing a cached workspace kernel image no longer abort with `module … is entered already` when the target set changes and a selected module already in the image falls outside the initial workspace prefix.
- Fully cached and partial cached builds preserve `olean` and transitive `onStandIns` provenance in `status.jsonl` consistently with fresh builds, so a fully cached mixed build also reports the count of modules from stock `.olean` files.
- A build reclaims the kernel staging files and build directories an interrupted build left under `~/.cache/leap/ws-kernels` and `.lake/leap`, leaving running builds' files alone.
- When the disk fills during a build, Leap warns once and skips further optional cache writes. A required write failure stops the build and names the affected path (#197).
- The CLI and language server clean up temporary directories when a dependency snapshot fails to load or save. `leap cache get` reports snapshot installation failures without panicking.
- The language server reports startup failures to the editor when a kernel worker dies, a cached module is incomplete, or the server cannot save its dependency set.
- A kernel image of dependencies is taken only as its own binary made it and only over the dependency set it replays, its modules' artifacts as well as their kernel sections: one of another binary, or of a set whose modules' data or import flags differ, is made again rather than reused, also by the language server.
- `inst.op_spec` theorems and `reduceBEq`/`reduceOrd` work for `deriving BEq`/`Ord` instances of imported modules.

## 4.36-0.11

- Builds no longer elaborate a second time the commands that read the file name, such as Mathlib's header linter: a module whose elaboration reads its path is reused in another checkout once its commands up to the last that read it give the same result there, and its cache entry serves every checkout once two checkouts of path lengths of opposite parity agree.
- Builds work where `~/.cache/leap` is read-only, as in a verifier's sandbox: a command that opens a workspace removes its `.lake/leap` first and caches in `.lake/leap/run-cache`, and takes cached modules, snapshots and precompiled module libraries from `~/.cache/leap` alone. `lake env` sets `LEAN_SYSROOT`, and an artifact another user owns is copied where the system refuses a hard link to it.
- `leap cache get` downloads about half as much for Mathlib, and a first build from it is faster: artifacts arrive without their theorem proofs, kernel declarations and cold entries, which a build fetches by range from the release server when it needs them. `leap cache get --full` downloads every artifact whole.
- `leap cache get` downloads an archive per dependency package, the small ones at once and then the largest, which every workspace on that package's revision shares; the modules of a package's archive enter the cache only under the keys the workspace computes for that package's own modules.
- A build that needs a part of a downloaded artifact it cannot fetch (offline, under `--offline` or `--no-cache`, or with the release server down) builds that dependency module from source instead of failing, and so does the language server.
- After a build that succeeds, `leap cache complete` downloads the rest of the artifacts `leap cache get` brought, in the background and at the lowest priority, so that a later build needs no server.
- `leap cache get`, and a build that fetches the deferred parts of artifacts, hold about 120 MB less memory: the leap cache's archives and deferred packs are compressed in a zstd window of 8 MiB, at 2.8% more size for Mathlib's.
- A first build over dependencies whose cache has no kernel image (`leap cache get` brought none) downloads the deferred parts it needs together, each deferred frame once, rather than one artifact at a time; `leap cache get --full` and `leap cache complete` download only the frames their artifacts need.
- A mixed workspace that converted modules from stock `.olean` files (its own or dependencies) keeps using those still-valid conversions even after Leap-built versions enter `~/.cache/leap` from another workspace or `leap cache get`, avoiding mass downstream rebuilds until `--no-olean` is passed or the stock `.olean` changes.
- Builds are faster: a build starts with fewer kernel images loaded, plan-cache and dependency-set checks are quicker, cached module checkpoints publish in parallel, and `grind` runs its E-matching assignment, its builtin simprocs and `Sym.unfoldReducible` natively.
- Compatibility fixes, each matching stock Lean's behaviour:
  - A file's header parse errors are reported as stock Lean's header parser reports them.
  - Completion entries of a frozen info tree keep their expected types as elaborated.
  - The kernel's queries reduce stuck applications and compare terms as stock Lean's kernel does.
  - Linters and diagnostics run apart from the elaboration they report on, so a deferred linter gives the same result wherever the module is built.

## 4.35-0.11

- The changes of 4.36-0.11 for Lean 4.35.0.

## 4.36-0.10

- The installer and `leap update` take the newest release of the Lean version leap's main line builds as the latest release; releases for other Lean versions install by their tag.
- Builds are faster and leaner: source builds keep a smaller resident working set, fewer modules load for a build, the first build of a project with a partial dependency set starts sooner, the LCNF passes run faster, and rebuilding after an edit is quicker.
- The binary cache covers modules whose notation commands have docstrings that read the file name: they are no longer marked as depending on their path.
- Compatibility fixes, each matching stock Lean's behaviour:
  - Private auxiliary declarations (such as `match_N`) of a file built at its canonical path are named as in stock Lean.
  - A command's own output (such as `dbg_trace`) is reported before the messages of the tasks it started, such as an asynchronous declaration's `declaration uses sorry`.
  - `instantiateMVars` keeps Lean's objects once Lean code assigned their values.
  - An inductive declaration's terms are checked first, as stock's `add_inductive` does, whatever its parameter count.
  - A module's exported entries for realizations and the extra module uses of proof branches match stock's.
  - A speculative branch that rolls back a command's auxiliary declarations also takes back their registrations.

## 4.35-0.10

- The changes of 4.36-0.10 for Lean 4.35.0.

## 4.35-0.9

- The changes of 4.36-0.9 for Lean 4.35.0, and private auxiliary declarations (such as `match_N`) of a file built at its canonical path are named as in stock Lean.

## 4.36-0.9

- Releases are published as GitHub Releases of zksecurity/leap, and the installer and `leap update`/`leap toolchain` find them there. An installation older than this release looks for updates on the old release server: run the installer once (`curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh`) to move it over.
- leap's source is public at github.com/zksecurity/leap under the Apache-2.0 license. [bench/projects/README.md](bench/projects/README.md) lists the open-source Lean projects leap is known to build, with compatibility, timings and memory against stock Lean.
- Builds are faster: compiled native code is smaller and quicker to produce, startup loads prebuilt snapshots shipped with the release, `lakefile.toml` workspaces resolve without starting Lake, and `lakefile.lean` configurations are cached by content.
- Small projects build faster: leap reads its own toolchain files ahead in parallel at startup, so short builds such as Plausible, Qq and ProofWidgets now run 1.1–1.5× faster than with stock Lean.
- Edits rebuild faster and with less memory: incremental `leap build` and `leap lean` reuse cached dependency sets and memory-mapped snapshots of the workspace's dependencies, and hold no memory between builds.
- Concurrent `leap build` invocations that share `~/.cache/leap` share one pool of build lanes sized by the machine's available memory, so two builds in different worktrees stay below stock Lean's peak memory.
- A build reuses a cached module from another worktree only when the module's result doesn't depend on its file's path. A module that reads its file name in a way that can reach its output is rebuilt.
- Removing or reinstalling a Leap release no longer breaks a build that is running on it: active releases stay intact until their builds end.
- Commands no longer count more heartbeats than stock Lean.
- Large kernel-verification modules elaborate faster.
- Compatibility fixes, each matching stock Lean's behaviour:
  - Tactic subgoal tags (`split`, `refine`, `calc`, `match`, `conv` and others) are appended before hygienic macro scopes, fixing `Case tag not found` errors after hygienic tactics such as `by_cases`.
  - Lean simprocs that simp calls back into, such as Mathlib's `field`, see simp's let-variable unfolding settings; `push_cast` uses the supplied discharger for side conditions; Lean callbacks honor scoped eliminators and contextual lemmas.
  - Equalities over `let`-declarations fall back cleanly in `subst`, `unifyEq?` and `nomatch`.
  - Imported auxiliary declarations, equation lemmas and other realizations are no longer resubmitted to the kernel as conflicting duplicates, and realizations made while reading a module are visible where Lean makes them.
  - `exact?` searches only the modules the build imports.
  - Messages from simp discharge attempts, Lake workspace and configuration diagnostics, and info-tree contents match stock Lean.
- A program that walks every declaration of a project built from source by Leap finds the same declarations as with stock Lean, except one: the walk of one large verification project counts one `NonVacuous` declaration fewer.
- `lake exe cache get` (and `leap exe cache get`) in a project that depends on Mathlib runs Mathlib's own `cache` executable: leap no longer intercepts it. It downloads Mathlib's stock `.olean` files from cache.mathlib.org into `.lake/packages/mathlib/.lake/build`, which `leap build` converts and kernel-checks on its first build (unless `--no-olean` is passed). `leap cache get` downloads leap's own prebuilt dependency cache; `leap build` also tries it before converting `.olean` files or building from source.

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
