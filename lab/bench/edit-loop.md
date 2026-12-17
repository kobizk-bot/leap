# Edit loop

Time from a source edit to feedback on the edited file, and to a complete `lake build`, on a real project with Lean's module system.

## Method

CompPoly at `fd569e6` (465 modules, all using the `module` keyword) on Lean 4.35.0, with Mathlib and CompPoly fully built, in a private clone sharing the main checkout's prebuilt packages. [run.py](edit-loop/run.py) applies each edit, checks the edited file the way an agent does (`lake env lean`, with Lean's profiler, once normally and once with `debug.skipKernelTC`), runs `lake build`, then reverts and rebuilds. [lsp.py](edit-loop/lsp.py) opens the file in `lake serve` and times each edit from `didChange` until the server reports no processing left for the new version. [profile_dependents.py](edit-loop/profile_dependents.py) profiles a random sample of 12 of the modules a hub edit rebuilds. Raw data: [build](edit-loop/build-results.json), [language server](edit-loop/lsp-results.json), [dependents](edit-loop/dependents-profile.json).

Edits:

- **leaf-proof**: a `have _ : True := trivial` inserted at the start of a tactic proof in `Multilinear/Equiv`, which no module imports.
- **hub-proof**: the same edit in `Univariate/Raw/Proofs`, which 260 of the 465 modules import transitively.
- **mid-statement**: a new public theorem appended to `LinearAlgebra/Dense/Basic` (77 transitive importers).
- **hub-statement**: a new public theorem appended to `Univariate/Raw/Proofs`.

Shared 16-core host with a load average between 4 and 23 during the runs; times are medians of 1 to 3 runs, and CPU is user plus system time of all processes.

## Result

| edit | file check (CLI) | of which import | of which kernel | file check, kernel skipped | language server edit | `lake build` wall | `lake build` CPU | modules rebuilt |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| none | | | | | | 2.2 s | 3.8 s | 0 |
| leaf-proof | 2.7 s | 1.0 s | 0.12 s | 2.6 s | 0.7 s | 3.7 s | 6.4 s | 1 |
| hub-proof | 4.8 s | 1.0 s | 0.89 s | 4.1 s | 2.8 s | 107 s | 474 s | 77 |
| mid-statement | 1.6 s | 0.4 s | 0.00 s | 1.6 s | | 58 s | 237 s | 79 |
| hub-statement | 4.8 s | 1.0 s | 0.89 s | 4.4 s | 0.25 s | 271 s | 1,570 s | 262 |

The language server's hub-statement edit appends at the end of the file, so it re-elaborates only the new command; 0.2 s of every language server time is the server's edit debounce. Opening a file in the language server took 6 to 7 s.

**Early cutoff works for proofs, and `import all` defeats it.** After the hub-proof edit the module's public `.olean` was byte-identical (only `.olean.private`, `.olean.server` and `.ilean` changed), and Lake skipped 183 of the 260 importers. Every one of the 77 modules it rebuilt has an `import all`, which makes Lake hash the imported modules' private data ("transitive imports (all)" in the module's trace). 102 of CompPoly's 465 files use `import all`, 48 of them on `Univariate.Basic`.

**A new public declaration rebuilds every importer.** Appending one unused theorem to the hub rebuilt all 262 modules downstream, 26 CPU-minutes, although none of them can refer to the new name.

**The rebuilt modules spend their time in import and elaboration.** Over the 12 sampled dependents (53 CPU-seconds): import 31%, interpretation of metaprograms 13%, kernel 3.9%. A rebuilt module takes 2.4 to 8.5 s, of which 1.0 to 2.5 s is import.

**Kernel checking is off the critical path.** In Lean 4.35, `addDecl` runs each kernel check as a task chained after the previous declaration's check (`src/lean/Lean/AddDecl.lean`), concurrently with elaboration of the following commands. Skipping it saved 0.1 to 0.7 s per file check.

## Reading

For an agent iterating on one file, feedback costs 2 to 5 s from the command line, of which about 1 s is import, and 0.3 to 3 s in a warm language server; the kernel is irrelevant to both. The cost that dominates is what follows a change to a widely imported module: one to five minutes of wall time and up to 26 CPU-minutes of rebuilding modules that, in most cases, cannot observe the change. Two levers follow, in order of cost:

1. In the project, replace `import all` by exposing what importers need (`@[expose]`, public lemmas), so private changes stop at the file as the module system intends. On this edit the rebuild would then be expected to shrink from 77 modules to the edited one.
2. In the toolchain, cut off at the declaration level: rebuild an importer only if something it used changed, by recording during elaboration which constants and environment-extension entries (instances, simp sets, notation, attributes) each module consulted. That would turn the 262-module rebuild after an unused new theorem into none, and is the [content-addressed store](../ideas/content-addressed-store.md) applied to builds. The hard part is soundness of the "used" set: a new instance or simp lemma changes elaboration downstream without being named.

A persistent worker holding imports saves about 1 s per module checked, about a third of a dependent's rebuild cost, and is worth less than either cutoff.

## Comparing CLI feedback on real proof edits

Time the command a developer runs from launch through exit, including workspace resolution, native libraries, import checks, diagnostics and cleanup. For a failing edit, also record time to the first diagnostic on the edited file. A progress line or a replayed warning from an import gives no feedback on that edit.

Use separate, equally prepared workspace copies on the same quiet VM with identical sources, dependency revisions, Lean version, options and CPU access. Compare `lake build TARGET` with `leap build TARGET`. Record a single-file check with explicit `-D` options separately if the workflow uses it. Check the exit status, target diagnostics and which modules were rebuilt. A warning promoted to an error changes the outcome.

Measure the first invocation, successive distinct proof edits, a switch to a related file and back, and an unchanged run separately. Keep the normal caches between edits. Apply the same new edit to both copies and confirm both checked the changed file. Alternate which tool runs first. Report elapsed seconds for each pair, the median stock-to-Leap ratio and peak memory. A module's printed build time helps locate a bottleneck but excludes work developers wait for.
