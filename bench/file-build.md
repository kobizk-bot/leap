# File builds

The end-to-end milestone of leap's [stack in Rust](../lab/ideas/rust-stack.md): our stack builds whole files of real software-verification projects from their source text, each module from our own outputs of its imports, including dependency packages. Lean core is built from source too, as the first dependency part. The projects and their stock exports are in [verif-elab.md](verif-elab.md) and [term-elab.md](term-elab.md).

## The projects

CompPoly (`fd569e6`), [CompStark](https://github.com/zksecurity/CompStark) (`f8c85cc0`) and the [Aeneas](https://github.com/zksecurity/aeneas-pp) Lean library (`dbe2d8bd`), all on Lean 4.35: every module of each project, in import order. A further project, chosen and kept out of the development loop by the orchestrating session, checks that the result generalizes. Every script reads the projects from pinned copies built at these commits (`~/code/leap-scratch/projects/CompPoly` and `CompStark`, `~/code/leap-scratch/aeneas-lib` for Aeneas), never from a working checkout that may move.

## The build

A build graph includes the selected modules and their package imports. A build takes its dependencies as a dependency set ([module artifacts](../lab/ideas/module-artifacts.md)): our own artifacts of every module below the project's but Lean core's, which the dependency lane builds from source part by part, each over the set of the parts before it, over stock's Lean core (the toolchain, stood in, as Lake builds projects over the toolchain's prebuilt modules), and publishes per project as the shared data's `deps/P` (`deps/lean` is the toolchain's set, `deps/core` our own Init and Std, over which our Lean and Lake build). `leap-elab build PROJECT DEPS EXPORT META PARSE OUT [--toolchain] [MODULE...]` builds the modules of the stock export EXPORT whose source is in PROJECT and that DEPS lacks (with `--toolchain`, stands each in, stock's); EXPORT, META and PARSE are read for those modules alone, to compare them with stock's and to stand them in. Batteries, Qq, Aesop, Plausible, ImportGraph, LeanSearchClient, Cli, ProofWidgets' Lean libraries and Mathlib use the pinned sources under CompPoly's `.lake/packages`; the three projects use their pinned roots above. Each module M is built from its source file and the outputs of its imports:

1. parse the file with our parser, including the notations, syntax and macros declared in M and its imports;
2. elaborate every command of the file;
3. check every constant M adds with leap-kernel;
4. write M's output, its constants and the elaboration data its importers read (instances, simp sets, reducibility, attributes, notations, macros, extension entries).

A project module's output is only ever produced by our stack: stock's version of a project module is never loaded, and no command falls back to stock Lean. Lean code that a file runs (tactics, macros, elaborators and initializers written in Lean) runs on our stack's meta layer.

A module that fails is stood in for by stock's export of it, so that its importers can be measured; a module with a stand-in in its import closure is measured on stand-ins and is not ours. Those measurements rank what to build next. A module panic also counts as a failure. The build restarts in a fresh process, replays the import-ordered prefix, and checks the module's stock stand-in. If installing the stand-in panics, the build marks it unavailable and blocks its importers.

`python3 -B bench/file-build/dependencies.py OUT PROJECT [MODULE...]`, on a VM, builds the selected dependency graph. `PROJECT` is `small` (the eight small packages together), a package name (`batteries`, `Qq`, `aesop`, `plausible`, `Cli`, `importGraph`, `LeanSearchClient`, `proofwidgets`, `mathlib`), or `comppoly`, `compstark`, `aeneas`. Named modules select their import closure. `mathlib` defaults to the union of the three projects' Mathlib imports; `mathlib Mathlib` builds the complete library. The graph runs in import order in one build, so package boundaries preserve our constants, native extension entries, parser state and stand-in propagation. A focused run rebuilds its package import closure. Stock artifacts provide comparison data and failed-module stand-ins; successful modules are always built from source.

`dependencies.sh OUT PART --deps SET` builds a part over the dependency set SET (Lean core's `core` part over none), and a complete part writes its own set to `OUT/set`: SET with the part's modules (`leap-elab deps-set`). `compstark-deps` builds CompStark's own packages (its CompPoly, VCVio and the rest) over the Mathlib set the projects share. `OUT/inputs` holds the filtered stock module and metadata exports, parser input, source links, module owners and expected module list. `OUT/build` holds the combined build and module artifacts; `OUT/packages/P` holds each package's status rows and links to its artifacts. `OUT/summary.json` reports completeness and the headline: compatible modules built on own imports out of all selected modules, dependencies included. Dependency validation runs separately from the fast per-head regression lane, with the project import union before the complete Mathlib library.

`dependencies.sh OUT core` builds `Init` and `Std` from `~/code/leap-scratch/projects/lean4-core`, starting with the import-free `Init.Prelude`. Use `init` or `std` to select one root and its import closure. `dependencies.sh OUT lean --deps CORE_SET` builds Lean and Lake from the toolchain sources over the set from the `core` build. The parser reads builtin state and initializer declarations from the previous dependency set named by `LEAP_TOOLCHAIN`, or `deps/ours` when the comparison lane uses the stock runtime. When the set contains `LeapMeta`, the meta layer runs its artifact IR too.

File builds load the Lake workspace once and use each module’s resolved build-type, package and library `leanOptions`. Weak options apply when the frontend or a header import has registered them. For a source tree assembled from several packages, `leap-elab build … OUT --lake-workspace DIR [MODULE...]` selects the workspace that owns the targets. The dependency harness supplies it for mixed builds.

A build runs its modules in lanes, separate processes that each have their own kernel worker: as many as the cores, the available memory (1.5 GiB a lane, from CompStark's full build at 8 lanes) and the modules to build allow, up to 8; `LEAP_BUILD_LANES=N` sets the number. The build loads the dependencies once (their environment, the Lean runtime, the parser tables and the dependencies' kernel image) and forks the lanes from that state, which they share until they write it; it supervises them single-threaded, and forks a lane that crashed or stalled in a module afresh to replay without it. Each module runs in a process of its own. Between forks, the build's process (the zygote) installs each module the lanes publish (`OUT/lanes`) that a module still unbuilt imports, from its module artifact, once; it then claims for an idle lane the ready module with the longest remaining chain of importers (in source bytes) whose imports it installed, and forks the lane, which inherits them, and a kernel worker for it from its own, which holds the dependencies' kernel image and the installed modules' kernel sections; the lane's process builds the module, publishes it and ends. Nothing a module's process makes outlives it, so the build's memory is the shared state and the modules running at once, not what each lane gathered; each process pays its own setup instead, which the 8-core span charges to every module, and the zygote's installs run one at a time (`bench/span.py`). With less than 1 GiB of memory available, the zygote forks no lane while another builds. The build's `status.jsonl`, `trace.jsonl` and module outputs are the lanes' combined; its `memory.json` covers all of them.

## The numbers

| number | what |
| --- | --- |
| modules built on own imports | every command elaborates, the output passes leap-kernel, and no stock stand-in is in the module's import closure |
| compatible with stock | of those, the modules whose importers see what stock's export gives them under the compatibility contract: names users can write in source, and all types, match stock exactly; definition bodies match up to a renaming of auxiliary declarations (internal user names (`Name.isInternal`, ignoring the `_private.M.0` prefix), names carrying macro scopes, names of matchers (`D.match_N` or `D.match_N_M` on a branch) or private `unsafe` term helpers (`D.unsafe_N` and `D.unsafe_impl_N`), and names nested under those matchers and helpers. There is one injective renaming per module; an auxiliary declaration one side has and the other does not is no difference; binder names with macro scopes compare up to an injective renaming of their own declaration); theorem proofs are anything the kernel accepts, and so are proofs inside a definition body, inline or by the auxiliary theorems they use (statements included), and proofs nested inside any constant's type, which compare only by the proposition they prove (the terms around them compare exactly); a definition's reducibility height compares up to what its body's proofs mention; stock's structurally identical copies of an auxiliary declaration may map to a single one of ours. The exported constants compare in their export forms, and the elaboration-data records and parser entries must be stock's too: records under the same renaming, a record that mentions an auxiliary declaration present on one side only, and the namespace record of a namespace only auxiliary declarations are in, left out |
| instructions | user instructions per stage (load, parse, elaborate, compile, check, write) of the built and compatible modules against stock `lean` building the same files, using each module's Lake options and source-scoped options on both sides, and the geometric mean of stock's over ours |
| speed | the 8-core span of our build (`trace.jsonl`, `bench/span.py`) and of stock's on the project's import graph, and stock's over ours |
| lean core elaborators on the meta layer (inclusive) | the outermost runs of Lean's own elaborators, tactics and commands on the meta layer, each with every instruction of its run, nested work included (`coreTactics`): the modules that ran one, the runs, their instructions and their share of elaboration |

The board lists kernel-base setup instructions separately. VM-local cache misses rebuild the base, and the instruction totals for the file build and its modules exclude this setup. Wall time is not recorded. A module that fails is reported with the first command that failed and why; the failures of all modules, on stand-ins included, by command kind or reason are the ranking of what to build next.

## Running it

`bench/file-build/board.sh OUT [PROJECT...]`, run where the scratch directory's inputs are, builds the elaborator, runs `leap-elab build` on every module of each project into `OUT/PROJECT` and prints `board.py`'s table against stock's per-module baseline (`baseline.sh`). `OUT/PROJECT/status.jsonl` has a line per module: its status, the stage, command and reason it stopped at, whether it was stood in for, whether it is measured on stand-ins, whether it is compatible with stock's and if not its first difference, and the instructions per stage. `instructionParts` gives two parts of them: the import work the meta layer does on first use, which `elaborate` includes (`importWork`), and the work of the threads the build thread started that ended, which `total` counts and no stage does (`otherThreads`). For built modules, `irCompatible` records the IR verdict separately. `irDifference` gives the complete lists of missing, extra and changed functions or metadata extensions, or the verified auxiliary-name pairs. IR comparison uses one bijection for module functions and their references, including closed `Name` values that denote paired auxiliary functions. Identical compiler-generated functions on either side with only module-local direct calls may share a single counterpart after canonicalization. An unused boxed wrapper of a folded copy may be omitted when it forwards to that copy. It compares other literals exactly, canonicalizes locals and join points, and checks code, borrow annotations and code-generation metadata. `OUT/PROJECT/M.diff.json` lists where all of a built module's constants, private ones included, differ from stock's export of it under the contract; `leap-elab equiv-show` prints a constant's first difference. The status row’s `artifact` names `OUT/PROJECT/artifacts/HASH.oleap`. Its entries section holds what a built module exports to the persistent extensions the engine keeps no records of (Aesop rule sets, `simps` configurations, …): the entries Lean's `.olean` stores, as a compacted region of Lean objects, which importing modules hand to the extensions' `addImportedFn`; a stand-in's come from stock's `.olean`. `leap-elab build ... OUT MODULE...` builds the named modules and the project modules they import, for a focused run. A build keeps what it makes from the dependencies (their snapshot and kernel image) in a per-project cache under `~/.cache/leap/projects`; `LEAP_BUILD_CACHE=DIR` puts every project's cache in DIR instead, without pruning, for a run that removes DIR itself (the elaborator's file-build tests). `OUT/PROJECT/externs.json` lists the unverified externs (symbol and Lean constant) that the build's interpreted code reached, as a compiled program reports the externs its code references.

A module with `countersSound: false` in `status.jsonl` has unreliable instruction counts. The board keeps its build, compatibility and memory results, omits it from instruction comparisons and omits the project's simulated span. A failed or discontinuous perf read invalidates subsequent counts on the same thread until the counters restart in a forked lane.

Lean's compiler orders part of its work by the hashes of its free variables' names (the parameters `extendJoinPointContext` adds to a join point, and through them which lambdas and closed terms it shares). Its names come from a generator: stock's continues the module's own, whose index counts every name drawn before the compile, and leap's starts from the compiled declarations' names alone (`Leap.compileNGen`), so leap's IR does not depend on the Lean runs before a declaration. Where that order shows, the IR differs from stock's in the numbering of those lambdas and closed terms: in Lean core, `Lean.Server.FileWorker.RequestHandling`'s `handleDocumentSymbol.toDocumentSymbols`. It is a recorded IR deviation (`bench/file-build/ir-deviations.tsv`: module and reason, which only the orchestrator adds to), the one the CI's verdict (`bench/gate/verdict.py`) excuses.

Lean code runs from native code where it has some, and from the interpreter's prepared code for the rest. Installing leap compiles the toolchain's Lean code (Lean's own modules and LeapMeta, as stock ships its own compiled) to a library next to the `leap-elab` binary that every project shares (`leap/native.sh` after `cargo build` and lean-meta's `lake build`, reusing each module's object file in `~/.cache/leap` while the module and the compiler stay the same); a run that finds it missing builds it first. The interpreter's prepared code is kept by content in `~/.cache/leap` on the machine that runs `leap-elab`. The code of a project's dependencies and of the modules a file build makes runs from the interpreter, as stock's does: compiling it costs more than a build saves running it natively. `LEAP_NATIVE=off` runs Lean code from its IR only: the interpreter, the reference that native code's outputs equal byte for byte. `LEAP_NATIVE=profile` builds native code with frame pointers and internal symbols, for perf's call graphs through native code. Building native code is not charged to a run's instructions; `LEAP_NATIVE_REPORT=1` says what was loaded and how much of the library a run touched.

`bench/file-build/standin_causes.py OUT` classifies a board's failed stand-ins by the construct of the constant stock's export mentions that our build of an import does not make, weighted by the modules each one blocks. It discovers project columns or dependency package columns under `OUT/packages` and follows blocker chains across package boundaries.

Validation runs this board on each head of main and prints the changes against the previous run.

`python3 -B bench/file-build/diverge.py PROJECT MODULE DECLARATION_OR_LINE` compares tactic goals against stock Lean 4.35 on the pinned project's stock import environment. It exports the exact command prefix, restores module visibility, naming caches and scope directives, and records stock InfoTrees and native InfoTree tactic steps. It runs on a VM. `--out DIR` selects an empty output directory; `--trace CLASS` enables traces on both sides; `--bin PATH` selects an instrumented binary with its matching checkout image already on the VM. The command prints the first recorded difference with both goal lists before and after. `report.txt` and `report.json` retain every step and available messages, including native `M.messages`. Source ranges and repeated visits align steps. Comparison ignores whitespace, goal tags, metavariable IDs and the export format's `have`/`let` flag; other printed differences remain diagnostic. Tactic snapshots include speculative runs that backtracking discards and show implementation-detail locals on both sides. The probe also compares the selected declarations’ types and values under the module compatibility contract, including hygienic-name sharing; `native/command.bin` retains their diagnostic terms. Source-indexed structural term checkpoints include expected types, values and binder types before declaration reset; live `do` checkpoints capture each element before its enclosing binders close. These locate differences hidden by goal pretty printing. Missing tactic records are explicit gaps. No checked module output is produced. Exit codes: 0 for agreement, 1 for a difference or incomplete comparison, 2 for a probe error.

Dependency modules use `diverge.py PACKAGE MODULE DECLARATION_OR_LINE`; use `mathlib-source` as the package selector for a Mathlib source module. Stock module and parser inputs are prepared privately from the pinned package.

Type and value differences print the first differing subterm on each side and its structural path (`type.binderType`, `value.body.argument`, …), visiting functions before arguments and binder types before bodies. A matching recorded term checkpoint identifies the producing syntax when available.

`LEAP_PROFILE_META=1` retains the meta-layer profile in `native.log`; its raw totals include import-state preparation. Use an ordinary file build when measuring elaboration without diagnostic recording.


## The board

The per-head project regression board uses stock package imports. Dependency builds report package columns as well and count those modules in their end-to-end headline.

| | aeneas | comppoly | compstark |
| --- | ---: | ---: | ---: |
| **modules** | | | |
| all | 270 | 466 | 207 |
| built on own imports | 14 | 168 | 73 |
| of those, compatible with stock | 10 | 143 | 61 |
| failed | 15 | 16 | 7 |
| blocked by an import stock's export could not stand in for | 0 | 0 | 0 |
| measured on stand-ins (not ours) | 241 | 282 | 127 |
| **first blockers** | | | |
| command elaboration | 15 | 15 | 6 |
| kernel check | 0 | 1 | 1 |
| **failures by stage** | | | |
| elaborate | 15 | 15 | 6 |
| check | 0 | 1 | 1 |
| **on stand-ins** | | | |
| failed | 176 | 54 | 50 |
| built | 65 | 228 | 77 |
| **on stand-ins: failures of all modules by command kind or reason** | | | |
| Aeneas.Std.ScalarElab.uscalarCommand | 18 | 0 | 0 |
| project initializer not run: Aeneas.Extract.rustTypes (registers rustType) | 16 | 0 | 0 |
| the elab's elab_rules: not ported yet | 11 | 0 | 0 |
| project initializer not run: Aeneas.Extract.rustTraitDecls (registers rustTraitDecl) | 10 | 0 | 0 |
| project initializer not run: Aeneas.Extract.rustFuns (registers rustFun) | 10 | 0 | 0 |
| tactic not supported: Tactic.tacticPratt | 0 | 10 | 0 |
| Aeneas.Simp.Parser.Command.registerSimpAttr | 9 | 0 | 0 |
| unsupported syntax Aeneas.term_⦃_=>_⦄ | 9 | 0 | 0 |
| Lean.Parser.simprocPattern | 8 | 0 | 0 |
| attribute not supported: scalar_tac_simps | 6 | 0 | 0 |
| tactic not supported: Aeneas.Utils.tacticSplit_conjs_ | 6 | 0 | 0 |
| attribute not supported: command_elab | 5 | 0 | 0 |
| constructor: target is not an inductive type | 0 | 5 | 0 |
| tactic not supported: Aeneas.ScalarTac.tacticScalar_tac_ | 4 | 0 | 0 |
| unsupported syntax ConcreteBinaryTower.term《_,_》 | 0 | 4 | 0 |
| match (syntax) : antiquotation splice `$[...]` pattern | 3 | 0 | 0 |
| tactic not supported: Aeneas.Utils.tacticDcases_:_ | 3 | 0 | 0 |
| Lean.Parser.Command.guardCmd | 3 | 0 | 0 |
| unsupported syntax Aeneas.term_⦃_⦄ | 3 | 0 | 0 |
| unsupported syntax Aeneas.Std.term__#usize | 3 | 0 | 0 |
| unsupported syntax Aeneas.Std.term__#u32 | 3 | 0 | 0 |
| Lean.Parser.Command.mutual | 1 | 2 | 0 |
| Lean.guardMsgsCmd | 3 | 0 | 0 |
| omega could not prove the goal | 0 | 1 | 2 |
| rfl: the two sides are not definitionally equal | 0 | 1 | 2 |
| **instructions of the compatible modules (G)** | | | |
| load | 0.83 | 4.96 | 3.39 |
| parse | 0.05 | 4.99 | 2.41 |
| elaborate | 0.34 | 108.06 | 27.60 |
| check | 0.07 | 14.89 | 5.85 |
| write | 0.00 | 0.84 | 0.38 |
| stock | 17.44 | 1178.39 | 615.30 |
| **speed** | | | |
| geomean of stock over ours | 33.1x | 18.8x | 22.6x |
| **Lean core elaborators on the meta layer (inclusive)** | | | |
| modules | 80 | 284 | 161 |
| runs | 1330 | 5191 | 8800 |
| instructions (G) | 41.95 | 39.04 | 6.32 |
| share of elaboration (%) | 72.6 | 10.3 | 4.4 |

| construct | failed stand-ins | modules behind them |
| --- | ---: | ---: |

## The parser

`leap/src/parse/` ports Lean 4.35's parser: the combinators natively, and every parser, builtin or declared by a module, read from its definition in the environment. The builtin categories and tables are rebuilt by replaying the registrations of Lean's builtin initializers in initialization order. Its reference is stock's parse of every file of the three projects: `file-build/parse.sh PROJECT OUT` writes `ParseExport.lean`'s builtin state and imported parser entries, and per file `ParseDump.lean`'s trees with their source information and the user instructions `parseCommand` took. `leap-elab parse-diff OUT PROJECT=ROOT=ENV...` parses every file with leap's parser in the environment snapshot ENV and compares each command's tree with stock's, the rebuilt builtin tables with stock's, and the instructions with stock's parse. With `--stock-state-scaffold` it applies the parser-state change stock's elaboration of each command made, measurement scaffolding until the elaborator registers a file's own syntax.

A module's macro declarations and parser and macro registrations are part of its output. Running a macro the project defines, in the same file or an own import, needs the compiler: `Meta.expand` runs executable IR from the dependencies' images only, and such a macro's use is a failure reason of its own on the board.

A parser written in Lean (a `Parser` around a function of its own, like Mathlib's superscripts, or one whose definition is beyond the evaluator) runs on the meta layer from its dependency's IR, applied to our parsers where it takes parsers. `leap-elab parse-stage PROJECT DEPS EXPORT STOCK OUT` measures the parse stage as the build runs it, with no stock state: the environment and the parser state start from the dependencies alone, each project module is parsed with the parser state its imports (our outputs) and its commands so far leave, every command is elaborated and its parser effects applied, and each command's tree and parser-state change are compared with stock's. `OUT/parse-stage.jsonl` has a line per module: identical, different, or blocked by the first command whose parser-state change the elaborator does not make yet (in the module or upstream).

A build's memory is its cgroup's peak anonymous memory (below), and a module's in bytes of its process's private dirty memory (`Private_Dirty`), with its workers': each module's status records its starting, ending and peak private memory (`memory.before`, `after`, `peakPrivate`, `growth`). These leave out the pages a lane copied from the zygote since its last walk (a copy replaces a resident page, so the anonymous memory resident does not grow); a census of the copies (`bench/memory-census`) measures them. A lane's PSS counts its share of the pages it shares with the zygote and the other lanes, which grows as they exit, and its private clean pages are file pages no sibling has mapped yet: both measure the build around the module as much as the module, and its private dirty memory does not. `memory.json`'s `peakRss` is the peak of the processes' resident memory summed (`memory-samples.jsonl`'s `rss`): a lane is charged in full the anonymous pages it shares with the zygote and its siblings, so it counts a shared page once per process that has it and is not the tree's PSS, which needs a walk of every process (`bench/memory-census/peak.py`). Its `peakPid` and `peakSample` identify the row in `memory-samples.jsonl` with the module, process IDs and contributions to that peak. A child sharing its parent’s address space before exec is listed with `sharedVmWith` and contributes zero additional bytes. Validation's file builds run in a cgroup of their own from cold caches (each the only job on its VM, the page cache dropped before it), and `memory.json`'s `peakCgroup` is the peak of the cgroup's anonymous memory, sampled every 10 ms (`bench/cgroup-anon-peak.py`), the peak the guards compare. That anonymous memory includes the build's mutable memory kept in files: the cgroup's shared memory (tmpfs, memfd, shared anonymous mappings) and the resident pages of every disk file one of its processes maps shared and writable, counted once per file, so state moved from the heap into a file the build maps still counts, and `peakCgroupPrivate`, `peakCgroupShmem` and `peakCgroupMapped` give the peak's three parts (the processes' private anonymous memory, the shared memory and the mapped files); `peakMemory`, which validation compares with stock's, is the peak of that anonymous memory plus the page cache the build read (every file page it fetched, readahead included, but not the pages it wrote: the smaller of the cgroup's charged page cache, without the mutable memory above, and its processes' `read_bytes`), with its parts `peakMemoryAnon` and `peakMemoryFile`. Anonymous memory is charged to the cgroup that allocates it and a file page is fetched once, by the process that first reads it, so from cold caches neither depends on what other processes map, and the build's outputs, whose pages are written rather than fetched, do not count.

A process's resident anonymous memory is the count the kernel keeps (`/proc/PID/status`), read at every sample. Its share of file-backed memory and its private dirty memory need a walk of its page tables (`smaps_rollup`), which a sample makes only where the figures need it: a module's sampler walks a process it never walked or whose anonymous memory grew by 64 MiB or a quarter of its private memory since its last walk, and none at a module's boundaries, where a walk of a lane's process took tens of milliseconds of it (a lane's process starts from no private memory at its fork); the build's sampler walks each process every ten seconds; neither a process's sooner than two seconds after its last. Between walks a process's file-backed share is the last walk's, or its resident file-backed memory before its first, and a module's private memory the last walk's and the anonymous memory resident since. `memory.json`'s `smapsWalks` and `smapsWalkSeconds` count the walks its samplers made and their time. Such a walk holds the process's address-space lock and slows it: no tool that walks page tables (`smaps`, `smaps_rollup`, a PSS profiler) may sample a build whose time is measured. At 8 lanes one sample a second of the build's processes doubled CompPoly's wall time.
