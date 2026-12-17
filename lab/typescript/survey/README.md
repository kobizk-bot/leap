# TypeScript verification coverage survey

The survey runs pinned real TypeScript modules through the existing frontend, typed encoding and sound checker, shallow-model generator, and `verify_ts` kernel checking. It measures coverage and preserves first diagnostics; it does not rewrite algorithms to make them pass.

Read [the stage summary](reports/README.md), [the measured coverage and ranked blockers](reports/coverage.md), [the fifteen verification candidates](reports/candidates.md), and [the implementation priorities](analysis.md). [corpora.json](corpora.json) pins TheAlgorithms/TypeScript, es-toolkit and scure-base. Corpus clones live outside this repository and are not committed.

## Reproduction

Use Node with native TypeScript stripping, Python 3, Linux `prlimit`, and the Lean toolchain pinned by `semantics/lean-toolchain`. Install the frontend dependencies and build the existing Lean entry points before surveying:

```sh
cd typescript/parse
npm ci
cd ../semantics
LEAN_NUM_THREADS=1 prlimit --as=17179869184 -- lake build JS.Verify jstypecheck
cd ../..
python3 typescript/survey/fetch.py ~/code/leap-scratch/ts-corpora
npm ci --ignore-scripts --prefix ~/code/leap-scratch/ts-corpora/scure-base
python3 typescript/survey/survey.py ~/code/leap-scratch/ts-corpora /tmp/ts-survey-report
python3 typescript/survey/report.py /tmp/ts-survey-report
```

`fetch.py` checks existing revisions and refuses to replace a checkout at another revision. The runner requires the pins and unmodified tracked corpus files. The frontend discovers each file's project tsconfig and uses its compiler options, library declarations and module resolution. scure-base extends the pinned `@paulmillr/jsbt` configuration, so its locked development dependencies must be installed first. The other corpora do not require installed packages for the measured source files. Missing project dependencies and TypeScript errors remain compiler-environment blockers, distinct from the frontend's rejection of a runtime import declaration after TypeScript accepts it. `run.json` hashes the frontend sources and discovered project configurations, including installed extended configurations.

The runner uses three subprocess workers. Each checker/Lean invocation has a 16 GiB address-space ceiling and a 300-second timeout; Lean also has a 14,336 MB allocation limit, one worker thread and 2,000,000 elaboration heartbeats. A worker has a 1200-second total timeout. Resource failures are separate from unsupported-source failures. Generated proofs use the existing kernel-checked pipeline; the positive-control test actually runs `verify_ts`.

The output directory is a checkpoint: completed stage measurements resume only with matching recorded provenance. Use a fresh output directory after changing the pipeline, compiler, corpus pins or worker source. The repository's committed reports are a frozen result, so reproduction should use a separate directory.

## Units and interpretation

An original-module record runs the complete unmodified source file. An exported-function record references that module's result because each pipeline entry point checks a complete module. An additional dependency probe keeps the function's containing top-level statement and a conservative fixed point of same-file declaration dependencies, preserving relative imports and all side-effect imports. Unrelated module initialization can be removed by this probe; its success would not verify the original complete module.

Retained statements keep their exact text, line and column. Removed statements become spaces while retaining newline characters. A temporary sibling `.ts` file keeps relative import resolution; diagnostics normalize its path back to the original source. The worker removes this file and its Lean/AST temporary directory. The runner discards its sibling-probe filenames from the inventory and records process IDs before terminating its own workers on timeout.

Dependencies use identifier spelling, including type references. This deliberately overapproximates same-file dependencies: a local/property name can retain an unrelated declaration with the same spelling. Dependencies imported from other files remain imports and are not flattened. An entire multi-binding variable statement stays together. Multiple codec methods can therefore share one probe, and their first blocker can be outside the selected method. `functions.jsonl` includes both local-statement features and dependency-closure features to make that visible.

The direct function inventory includes named/default functions, arrow/function-valued variables and local aliases. Overloads count once at their implementation, although overload declarations can themselves be rejected by the frontend. Re-export barrels count as modules; functions are counted at their defining files. Additional `callable-member` and `instance-method` records cover one level of exported object members and class instance methods, including inherited and TypeScript-private members exposed through the compiler's class type. Built-in prototype methods of primitive/array exports are excluded. Static class methods and members deeper than one object level are outside this supplementary member inventory. Method locations point to the export statement when the implementation comes from a factory or inherited declaration.

`frontend` is the ordinary deep-AST translation. `typedFrontend` is the typed encoding, which can reject erased type syntax even when the ordinary frontend accepts it. `typechecker` is the actual `jstypecheck` executable. `generator` is shallow-model/link-proof generation. `verify` runs a Lean file containing `verify_ts` and checks all generated commands. A rejected prerequisite marks subsequent dependent stages `blocked`, without inventing a downstream rejection. Generation runs even when typed encoding or sound checking rejects because `verify_ts` is independent of that layer.

The first-failure ranking counts each callable once, including separate public codec methods. It is not a count of independent bugs or a count of distinct implementations. The stage-specific ranking also includes independent generator rejections after typing failures. Static features and named calls estimate the extension's affected surface; they are not simulated extension outcomes. Downstream blockers remain censored, so a next-stage opportunity must not be reported as a guaranteed verified function.

## Artifacts

- `reports/run.json`: corpus pins, Leap base revision, tool source hashes, toolchain versions and resource limits.
- `reports/measurements.jsonl`: distinct actual stage runs, keyed by original file or dependency-statement indices.
- `reports/modules.jsonl`: complete-module results, features and re-export names.
- `reports/functions.jsonl`: callable name/kind, original source location, original-module stages, probe stages and feature/call inventories.
- `reports/summary.json`, `reports/calls.json`, `reports/coverage.md`: deterministic aggregations and positioned examples.
- `candidates.json`, `reports/candidates.md`: fifteen proposed properties, assumptions, required extensions and measured first blockers.
- `categories.json`: category-specific work in the semantics, typing layer and generator.

## Validation

```sh
node --test typescript/survey/test.mjs
node typescript/parse/node_modules/typescript/bin/tsc --noEmit --allowJs --strict --module nodenext --target esnext --allowImportingTsExtensions --typeRoots typescript/parse/node_modules/@types typescript/survey/inventory.ts typescript/survey/worker.ts
python3 typescript/survey/validate.py typescript/survey/reports
```

The tests exercise overload/default/alias/member discovery, exclusions, dependency closure and exact retained offsets, an actual accepted kernel link, a positioned frontend rejection with blocked dependent stages, and a TypeScript-accepted function rejected by the sound checker for a potentially absent element.
