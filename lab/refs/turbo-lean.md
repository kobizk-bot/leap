# turbo-lean

## What it is

[Th0rgal/turbo-lean](https://github.com/Th0rgal/turbo-lean): "High-performance, distributed build, verification, and counterexample tooling for Lean 4", built on [Th0rgal/lean-sys](https://github.com/Th0rgal/lean-sys). Two parts: `TurboLean`, an incremental verification oracle (a Rust CLI of about 120k lines driving a Lean "zygote" worker), and `LeanNative`, a compiler from pure Lean kernels to C99/Rust FFI, SIMD, CUDA, Metal and TPU targets. Written by coding agents by its own account (`AGENTS.md` sets rules for agent workers and an LLM "Tier-1 auditor"); the public history starts on 2026-10-30 with the code already in place.

## Claims

From the README:

- Edited theorems re-verified in about 2 ms from warm `ZygoteWorker` checkpoints; false lemmas rejected in under 1 ms on CPU SIMD, CUDA or Metal; counterexamples triaged in about 3 ns through in-process C-ABI gates.
- 298 unique `LeanNative.*` theorems audited in `AxiomAudit.lean`, 122/122 tight specs, no `sorryAx`.
- An anti-reward-hacking gate: transitive axiom checks, blocking `sorryAx`, `native_decide`, `extern`, `implemented_by` and `unsafe` bypasses, statement pinning in under 10 µs, Ed25519/BLAKE3 receipts.

## Verified

Checked at turbo-lean `6edf174` and lean-sys `46e35ff` on Lean 4.35.0, by reading the code and running the CLI on a 101-theorem test file (`import Lean`, `omega`/`simp` one-liners).

- **The ~2 ms re-verification** is the worker's internal elaboration time for one declaration, not the wall time of a check. The worker (`lean/TurboLean/ZygoteWorker.lean`) keeps the imported environment and the `Command.State` after each declaration prefix in memory, re-runs `IO.processCommands` on the edited declaration only, then re-checks the new declarations with `Kernel.Environment.replay`. That is the same move as the language server's incremental elaboration, plus an independent kernel replay. The README's 1,280x compares this in-worker number against a cold `lake env lean` of the whole file, imports included. On our file the in-worker time was 9 to 18 ms per edited one-line theorem, while `turbo-lean check --decl` took 4 to 7 s wall clock, against 1.6 to 2.2 s for plain `lean` on the whole file. Even a cache hit took about 1.9 s, and the worker's import environment was often not reused (0.6 s re-import). Part of the wall time is a fail-closed Lake re-check of dependents, triggered because the host's Git (2.43) is older than the 2.46 it trusts. The repository has no harness that reproduces the benchmark table.
- **The <1 ms rejection** is the time of a sampling loop, not a proof of falsity. `fast-check` transpiles the statement's source text (a hand-written parser for arithmetic and `Word256` fragments in `accelerators.rs`/`gpu_fastcheck.rs`) and evaluates it on 100,000 boundary and pseudo-random inputs. On two false `Nat` lemmas it found counterexamples with a reported `kernel_ms` of 1.5 to 2.4 ms and 0.8 to 1.3 s wall clock; the output marks them `lean_native_certified: true`, but no Lean kernel checks the counterexample. It is QuickCheck with a fast evaluator.
- **The ~3 ns triage** is one call to `leansys_verify_counterexample_triage`, a function of four bytes that checks that a triage label is consistent with three flags the caller supplies (`LeanSys/Spec.lean:1149`). Its "tight spec" restates the same boolean expression. Nothing is triaged in those 3 ns.
- **"Verified" native compilation** covers in-repo models only, as the README's own assurance table admits. `lowerLCNFCode_sound` relates two in-repo evaluators over a toy "LCNF" (`LeanNative/IR/LCNF.lean`: scalar, 256-bit, pair and array operations, Bool cases; no calls, recursion or general inductives), not Lean's `Lean.Compiler.LCNF`. Backend theorems target in-repo semantics for MLIR and an ARM64 kernel; the production LLVM, PTX, Metal, StableHLO and C emitters have no soundness theorem, and the general soundness of the translation validator is unproven. `ConLeche`, the "kernel" theorems, is a self-contained CIC model, not Lean's kernel or `.olean` files.
- **The axiom audit** holds: `lake build LeanNative.Proofs.AxiomAudit` succeeds (84 jobs, 34 s), so the 303 listed theorems use only `propext`, `Quot.sound` and `Classical.choice`. That says the listed theorems are proved, not that they state what the README says.
- **The gate** is real engineering: every new declaration is replayed through the kernel independently of elaboration options, `debug.skipKernelTC` and similar options are refused, axioms are collected transitively, and statements are pinned by a BLAKE3 hash of `(levelParams, type)`.

## Relevance

Goals 1 and 4, mostly as a catalogue of ideas rather than results. The warm-worker design (cached prefix `Command.State` per file, kernel replay of only the new declarations, statement hashes to detect edits that change interfaces) is the right shape for an agent loop and worth reproducing against [`bench/`](../../bench) with honest wall-clock numbers; the classification "only proof bodies changed, so dependents need no re-check" is the same proof-irrelevance argument as dean's statement keys. The anti-reward-hacking checklist (options, axioms, `csimp`, `extern`, nested inductives) is a useful list for any verifier. The compiler work does not bear on goals 3 or 5: its proofs are about in-repo models, not Lean's compiler.
