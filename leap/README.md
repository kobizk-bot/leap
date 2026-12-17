# leap-elab

An elaborator for Lean 4 in Rust, part of [a Lean stack in Rust](../lab/ideas/rust-stack.md). It builds whole files of Lean projects from their source ([file builds](../bench/file-build.md)), and leap-kernel checks the results.

When changing kernel calls, worker sessions or artifact replay, see [Calling the kernel from the elaborator](KERNEL-CALLERS.md).

```sh
cargo build --release && ./target/release/leap-elab build-env MODULES META ENV_DIR   # environment snapshot from the modules' binary exports and the elaboration data (reusing ENV_DIR's snapshot up to the first changed module)
./target/release/leap-elab build-meta META ENV_DIR             # replace a snapshot's elaboration data (after META changes)
./NAME-regress.sh BIN CORPUS OUT                              # a feature's fixture built by `leap-elab build` with an existing binary and checked against stock
```

`MODULES` is Mathlib exported by [bench/term-elab/export](../bench/term-elab/export) with `--modules=MODULES`, lean4export with expressions deduplicated up to binder names and binder infos (stock lean4export merges alpha-equivalent terms, which loses the binder infos elaboration depends on): one file per module in import order, of the module's constants in the binary form of [Binary.lean](../bench/term-elab/export/LeapExport/Binary.lean), so that a changed module is exported again alone (`--modules=MODULES -- M`). `META` is the elaboration data written by `TermElab.lean meta`, one file per module, which `build-env` stores in the snapshot. `CORPUS` is the verification projects' exports (`~/code/leap-scratch/verif-elab`, [verif-elab.md](../bench/verif-elab.md)). `LEAP_TRACE=1` traces term elaboration, `LEAP_TRACE_TC=1` instance search, `LEAP_TRACE_DEFEQ=1` unification problems, `LEAP_TC_STATS=1` prints each instance problem with the instructions it took, and `LEAP_TRACE_OMEGA=1` the facts, atoms and constraints of each `omega`.

| path | what |
| --- | --- |
| [`src/name.rs`, `src/level.rs`, `src/expr.rs`, `src/term.rs`](src) | interned names, universe levels and hash-consed expressions; the environment's part of the store is mapped from the snapshot, the elaborator's part is discarded after each declaration |
| [`src/env.rs`, `src/ingest.rs`, `src/info.rs`](src) | constants, the snapshot, and the exported elaboration data (instances, reducibility, structures, ...) |
| [`src/meta/`](src/meta) | Lean's `MetaM` on the store: local contexts and metavariables (`mod.rs`), instantiation and abstraction (`inst.rs`), `whnf`, `inferType`, `isDefEq` and level unification, the discrimination tree and tabled instance synthesis |
| [`src/elab/`](src/elab) | Lean's `TermElabM`: postponement and synthetic metavariables (`mod.rs`), applications and field notation (`app.rs`), binders (`binders.rs`), notations (`notation.rs`), name resolution (`resolve.rs`), scope commands and declarations (`decl.rs`) |
| [`src/elab/predef/`](src/elab/predef) | Lean's `Elab/PreDefinition`: definitions from their elaborated bodies to kernel constants (structural recursion through `.brecOn`, well-founded recursion with GuessLex, `partial`, smart unfolding, nested proofs as auxiliary lemmas), equation lemmas, match equations and functional induction principles realized on demand, and a development corpus of stock pre-definitions (`leap-elab predef-lines ENV OUT`) |
| [`src/kernel.rs`](src) | the elaborator's terms and constants as leap-kernel's, through its typed interface |

[REPORT.md](REPORT.md) has the design.
