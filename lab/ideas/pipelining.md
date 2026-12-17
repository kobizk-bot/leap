# Pipelined module builds

A module's importers wait today for its whole build: elaboration, kernel check, compilation and the artifact. Pipelining starts them once the module's declarations are elaborated and checked, and compiles the module in parallel with them. An importer waits for an import's compiled code only when it runs that code (a tactic, a macro, `#eval`, an initializer) or starts its own compile, which reads the imports' compiled state for inlining and specialization.

## Model

The 8-core span (`bench/span.py`) of a build's trace with these dependencies:

- a module's `elaborate` and `check` wait for each project import's elaboration and check, and the zygote's install of them;
- its `compile` waits for its own elaboration and its imports' compiles;
- with blocking, its elaboration is split at its first call into each project import's code, and the part after the call waits for that import's compile.

The first calls come from a census of every module process: the first time a function needs its code in the process (lean-rt's `Rt::code`), with the zygote's absorbing of learned code off so that every call is the process's own, mapped to the function's declaring module.

## Measurements

Traces of full 8-lane builds on one VM (AMD EPYC 9455, measured build):

| | as built | pipelined | with blocking | modules running a project import's code |
|---|---|---|---|---|
| Aeneas | 369 G | 280 G (−24%) | 338 G (−8%) | 209 of 270 |
| CompPoly | 373 G | 325 G (−13%) | 325 G (−13%) | 136 of 466 |
| CompStark | 625 G | 609 G (−3%) | | |

Every pipelined critical path ends in a chain of compiles: Aeneas's `Step.Step` (40 G) then `Step.StepStar` (44 G), CompPoly's `NTTFast.Packed.Instances` (68 G) then `NativeLast` (88 G), CompStark's `KoalaBear.Fast` (181 G) then `Poseidon2.PackedKoalaBear` (203 G, all of it Lean's compiler, with native code cached). Aeneas's tactic modules run their imports' code early, which is what blocking takes back. A faster compile shortens these chains whether or not the build pipelines.

## Work

Lean compiles each command's definitions at its end (`compileDecls`), so the module's compile is interleaved with its elaboration and nothing overlaps until it is split out:

1. A module elaborates with its compile queue deferred, and compiles it afterwards in the original order; a command that runs a definition not yet compiled compiles the queue up to it first. Owner: the meta layer (the compiler track).
2. Artifacts in two stages, the declarations, kernel section and entries, then the compiled code, each published and installed by the zygote as it is ready. Owner: artifacts.
3. A process that runs an import's code, or starts its own compile, before the import's second stage is installed waits for it and installs it. Owner: lean-rt (LLVM).
4. The zygote forks importers at the first stage; the trace records both stages and the waits. Owner: build-speed.

## Measured deferral

Step 1 as a deferred compile queue with barriers (a compile flushes the queue when a command changes the attributes or options compiles read, when a compile cannot defer, when Lean code reads a compiler-owned extension, and before a realization) gives step 2 nothing to overlap. File builds run under `Elab.async`, as Lean's command line does. With deferral there, the barriers flush every deferred compile before its module ends, in every module of CompStark's `Poseidon2` chain (`PackedKoalaBear`'s compile does not defer at all) and in CompPoly's `NTTFast.Packed.Instances` (58.5 G of compile, 0.02 G deferred) and `NativeLast` (69.3 G, 1.2 G deferred). No module of those chains has compile left at its end. The spans above assume that a chain module's compile is its tail. A pipelined build needs a split that keeps the compile out of the module's own elaboration, or modules whose compiles reach no barrier.

## Correctness conditions

- A deferred compile's messages are the command's, in stock's order.
- Each definition compiles with the attributes and options of its command (a later `[csimp]`, `@[inline]` or `set_option` does not apply to it).
- No command between a definition and its deferred compile observes the compiler's output: its auxiliary declarations, IR and extension entries.
- The compiled code, the artifacts and the kernel sections are the same as an unpipelined build's.
