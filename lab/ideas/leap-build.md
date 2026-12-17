# `leap build`: building Lake projects on the stack

## Goals

1 (fast building and checking), 4 (developer tooling: "Bun, but for Lean").

## Sketch

`leap build [TARGET...]` replaces `lake build` for any Lake project: in the project's directory it builds the targets (the root package's default targets when none is named) and every package they depend on from source on our stack, with no stock contribution: no stock binary runs and no stock artifact is read. The milestone is `leap build` of all of Mathlib and of CompPoly, CompStark and the Aeneas library so. `leap exe NAME [ARG...]` builds an executable and runs it, and `leap env lean FILE` elaborates one file against the workspace's builds, as `lake exe` and `lake env lean` do.

### Workspace: Lake's own code

Configuration is Lake's: the lakefile (`lakefile.lean` or `.toml`), the manifest, `require`s, package overrides and each library's and module's options. `leap-lake-options` (elab/lean-meta/LakeOptions.lean) is the seed. It is a program compiled from Lake's Lean code, which loads the workspace with Lake's `loadWorkspace` and Lake's DSL elaborators, and already resolves target names as Lake's command line does (`targets`) and each module's options (`options`). `loadWorkspace` also materializes the manifest's dependencies, so fetching and resolving (git clones into `.lake/packages`, `lake update` semantics) are Lake's, unchanged. The workspace query is one JSON plan (`plan`): each target's modules and executables' roots and files, and every workspace module the targets take, in import order, with its file, package, header as Lake's build reads it (`Lean.parseImports'`: the `module` flag and the imports) and effective options. The build reads only the plan, not Lake's types (`leap-elab build --plan PLAN DEPS OUT`, elab/src/build/plan.rs). The query runs Lake from our own build: `LakeOptions` is a module of leap's, built by leap over the base set, which holds leap's build of Lake, and run as a program on leap's runtime (`--run-main`), never a stock-compiled binary. The meta layer runs Lean code from our own builds' IR in the same way.

### Building without stock inputs

Today's `leap-elab build` takes stock's export, metadata and parser export of the project's modules. They give the module layout (names and imports), the `module` flag, the reference each module is compared with, and the stand-in that replaces a module of ours that differs or fails. `leap build` has none of these:

- **Layout** comes from the plan: the base set's modules, then the plan's in its order, each with its header's imports and `module` flag.
- **Builtin parser state** (the parser initializers of Lean's own initialization, and the tokens, kinds and categories they register) is the base set's `builtin-parser.jsonl`, beside its `head.jsonl` (the builtin elaboration entries), both made with the set's first part and seeded from the toolchain once, as Stage0 is.
- **No comparison and no stand-ins.** A module that fails fails the build and blocks its importers, as with Lake. An error fails its module; warnings are reported.
- **Lean core** (Init, Std, Lean, Lake) is built by leap from the toolchain's own sources (`$TOOLCHAIN/src/lean`), once per toolchain, into the base dependency set, as the board's `core` and `lean` parts build it (the published set `ours`, compatible with stock end to end and gated in validation's selfhost part). Nothing is stood in.

The file build's equivalence machinery stays the board's and the lanes': `leap build` is the same driver with its stock-dependent stages off.

### Caching by content

- **Module artifacts.** An artifact's hash is its identity: it covers the header, the section directory and, through the manifest, every import's artifact. A module's cache key is BLAKE3 over the build identity of the binary that elaborates it (`LEAP_BUILD_ID`, which covers the toolchain identity), the module's name, its source bytes, all its effective options and its direct imports' artifact hashes in header order. A module whose elaboration reads files (`include_str` and the like) records each file's path and hash in its artifact, and a lookup validates them: a key over the source alone is unsound there. The user store is `$XDG_CACHE_HOME/leap/artifacts/`, laid out as a build's store is (files named by hash, written once by rename), and the index `$XDG_CACHE_HOME/leap/index/` holds one file per key with its artifact hash, also written by rename, so concurrent builds need no lock. A project's `.lake/leap/` holds its build table, module to artifact hash. An unchanged module, in any package and any project, is not rebuilt: its key finds its artifact.
- **Pruning.** Mark and sweep from roots: each build table and each set registers itself under `$XDG_CACHE_HOME/leap/roots/`, and `leap cache gc` keeps what a live root names together with its manifests' closures and removes the rest, with the index entries naming it. A root whose project is gone is dead.
- **Dependency sets.** A project builds over the set of its dependencies' closure (build/deps.rs: artifacts plus `modules.txt` in canonical order and the format line), and builds its own modules into the store. When a closure is complete in the store, `leap build` writes its set from the build table, each artifact checked against its hash as anything entering a store is: all of origin `Built` and of one toolchain identity. A set is keyed by `DependencySet::key` over its closure, so sets stay closed: CompPoly, CompStark and Aeneas have different closures and get different sets, which name Mathlib's artifacts once in the store. The workspace's own modules build over the set of its other packages from the first build on: while the user's cache lacks one of those modules, `leap build` builds them first, then the workspace's modules over their set, so that the next build's keys are the first's.
- **Layered images.** What Mathlib's size makes expensive is each set's snapshot and kernel image, derived from its artifacts and kept under build/cache.rs's retention and leases. They layer: when a closure's build order puts each contained closure first (package closure first, canonical within), Mathlib's kernel image, and an appending snapshot, is a prefix that a set extending it replays only its leaves onto.
- **Format.** The set format and its keys are the artifacts worker's, co-designed in the linked thread.
- **Plans.** The resolver's plan is cached in `.lake/leap/plans/KEY` (build/plan_cache.rs), KEY over the resolver's build, the binary that runs it (`LEAP_BUILD_ID` and its path), the workspace's directory, the toolchain's installation and the targets. The runtime records what the resolver observes outside its process (`lean_rt::prims::io::Observed`): the files it reads, the directories it lists, the paths whose metadata it reads or resolves, the environment variables it reads and the processes it starts. An entry serves a later run while each observation gives what it gave right after the run that made it: a file's bytes, or for a workspace module's source its header (`parseImports'`), which is all the resolver reads it for, so that editing a module below its header keeps the plan; a listing's names, a path's kind, a variable's value, and the exit status and output of Git's repository queries (`rev-parse`, `remote get-url`, `diff --exit-code`), which a lookup runs again. A run that starts any other process is not cached. `bench/leap-build/plan-cache.sh` changes each of these, a Git dependency's working tree among them, and checks for a miss.

### Progress and errors

The way Lake reports them: `✔ [n/m] Built Module (time)`, `⚠` with the module's warnings, `✖ [n/m] Building Module` with its errors as `error: ./FILE:LINE:COL: message`, a final `Build completed successfully` or `error: build failed`, and exit status 1 on failure. The pkg tests' `check_out_contains` and users' scripts rely on this text.

### Executables

`leap build EXE` builds the executable's root and writes `.lake/build/bin/NAME`, a launcher that runs the root's program on leap's runtime and native tier with the arguments it gets: the module's initializers, then `main` (`--run-main`, as the Lean-test lane runs programs). `leap exe NAME` builds and runs it. A standalone native binary, the native tier's code for the closure linked with the runtime, is the LLVM worker's next step and replaces the launcher, unchanged for callers.

### For a leap language server

The editor side reads our artifacts, not `.olean` files. Per-module artifacts are memory-mapped and content-addressed, and the build table maps each module to its artifact. A server loads a file's imports incrementally: their artifacts and, for a dependency closure, the set's snapshot image. It rebuilds only the edited module and its importers, each keyed as above.

### Acceptance

`leap build` on fresh checkouts of CompPoly, CompStark and the Aeneas library from a cold cache, and Lean's pkg tests that run executables (`lake exe`, `.lake/build/bin`), with `leap` as `lake`; then all of Mathlib, with no stock binary run and no stock artifact read.

## Builds on

[Native module artifacts](module-artifacts.md), [Content-addressed declaration store](content-addressed-store.md), the file build ([bench/file-build.md](../../bench/file-build.md)), and the Lean-test lane's pkg pile ([bench/lean-tests/README.md](../../bench/lean-tests/README.md)).

## Open questions

- **Image layering.** Does extending Mathlib's kernel image and snapshot by one package's modules cost what replaying those modules costs? Experiment: extend both for Mathlib plus one package, against building both from scratch. It needs build orders that put contained closures first (`artifact::canonical_order` orders by name today). Layering, so that one Mathlib set serves every leaf, is the default if the extension is cheap.
- **Key inputs.** All effective options enter the key; the subset the elaborator reads is a later optimization.
- **Lake features beyond modules.** `extern_lib` and `moreLinkArgs` (C code, compiled with a C compiler), `precompileModules`, custom `target`s and `script`s: `leap build` supports exactly those its targets (all of Mathlib, the three projects, Lean's pkg tests) use, listed when the first build runs.
- **Prebuilt base sets** per toolchain, as `lake exe cache get` provides Mathlib's, come after cold-cache builds work.
- **Heartbeat parity.** Leap's heartbeat count tracks Lean's to within 2x but not exactly, so a search near its budget can end on different sides of it. Each still reports the same timeout text. An example from grh-compact: `(0 : 𝒪[LocField w]) = 0` times out at both `0`s in stock. In leap the second `0`'s instance search, given the nested `AddCommGroup` answers its first attempt cached, finishes under `synthInstance.maxHeartbeats`. Stock's does not, so leap reports one error where stock reports two.

Discussion: [discussion/leap-build.md](../discussion/leap-build.md).
