# con-leche and con-ron

## What it is

[leanprover/con-leche](https://github.com/leanprover/con-leche): an external Lean checker written in Lean with a machine-checked consistency proof against its own code, and [leanprover/con-ron](https://github.com/leanprover/con-ron), its port to Rust, related to it by proofs through [Aeneas](aeneas.md). Both were written by Claude under the supervision of Joachim Breitner at the Lean FRO, and both ship with Lean 4.35 as `lake check --paranoid` checkers.

The design idea: let the checker do extra type comparisons that soundness does not strictly need (the "certification tax"), so that a direct set-theoretic model proof goes through without Lean's hard metatheory (subject reduction, confluence). It uses its own term representation rather than `Lean.Expr`, handles mutual and nested inductives uniformly by positivity analysis instead of the nested-to-mutual translation, treats theorem bodies as opaque, and accepts only the three standard axioms.

## Claims

From the READMEs and `PERF.md`:

- `ConLeche.no_False_declaration`: an export stream containing `theorem … : False` is never accepted in `--verified` mode, stated over the raw input bytes, parser included. `model_exists`: every accepted environment has a model in ZF without infinity and choice plus an ω-chain of Grothendieck universes; the assumption is bridged to Carneiro's ω-inaccessibles hypothesis in `lean4lean-model`.
- Trusted: the driver (file reading, thread scheduling), Lean's compiler and runtime, and its GMP-backed `Nat` arithmetic for literals.
- Mathlib (691,203 declarations, one worker): official kernel 10.26 T instructions, 11.44 GiB, 28.9 min; con-leche `--verified` 7.05 T, 4.27 GiB, 10.7 min; the certification tax is about 10% of instructions over `--trusted`. 100 s at eight workers.
- con-ron: a Lean "twin" of con-leche's pure checker over Rust-like data structures is proved to refine con-leche (Theorem 1), and the Rust code is proved to refine the twin through the Aeneas-generated model (Theorem 2), composing to the same `model_exists` and `no_False_declaration`. Its own README calls this "not a high assurance verification effort", given the reliance on Aeneas. Its purpose: a compiler or runtime bug is unlikely to be present in both Lean and Rust, so checking with both covers that class.

## Verified

Both binaries ship in the Lean 4.35.0 toolchain here (`con-leche`, `con-ron`). On a 562 MB export of `Std` from Lean 4.35.0 (made with the bundled `leanexport`, 10.2M lines), `con-ron --jobs=4` accepted in 21.1 s wall clock (318 G user instructions, 0.98 GB peak) on a shared, loaded host. The [Lean Kernel Arena](lean-kernel-arena.md) entry for con-leche shows 0 wrong accepts among 80 must-reject tests, 0 wrong rejects among 137 must-accept tests, and declines on 9 (among them `cedar`, which uses `native_decide`).

## Relevance

Goal 5 directly, and goal 1: a checker with a consistency proof that is also 2.7x faster than the official kernel single-threaded, so verified and fast are not in tension at the kernel level. The con-ron construction (verified pure algorithm in Lean, Rust implementation linked to it by Aeneas refinement) is a template for a fast verified kernel and for any Lean-specified system component (goal 3). The gaps it leaves are the ones a fully formal stack must close: the driver, the compiler and runtime of the implementation language, and bignum arithmetic.
