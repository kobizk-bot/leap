# Lean4Lean

## What it is

[digama0/lean4lean](https://github.com/digama0/lean4lean), by Mario Carneiro: a Lean 4 kernel written in Lean, derived directly from the C++ kernel, plus a formalization of Lean's type theory (`Lean4Lean/Theory`) and a partial proof that the implementation satisfies it (`Lean4Lean/Verify`). Paper: "Lean4Lean: Verifying a Typechecker for Lean, in Lean", [arXiv 2403.14064](https://arxiv.org/abs/2403.14064) (v3, September 2025; TYPES 2025 version in [LIPIcs](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.TYPES.2025.2)). The set-theoretic semantics comes from Carneiro's master's thesis, *The Type Theory of Lean* (CMU, 2019), and its consistency target is stated in [digama0/lean4lean-model](https://github.com/digama0/lean4lean-model).

## Claims

- The first complete Lean 4 typechecker besides the C++ one; checks all of Mathlib, 20 to 50% slower than the C++ kernel (paper).
- Shares the C++ kernel's algorithms, and likely some of its bugs: "it's not really an independent implementation" (README). `bugs-found.md` lists kernel bugs the project found; the paper reports one soundness bug found and fixed through the verification work.
- The metatheory has all main definitions stated; the proof that the kernel functions meet it is partial. `lean4lean-model` states consistency of the formalized theory assuming ω inaccessible cardinals, and leaves it `sorry`ed pending the model construction.

## Relevance

Goal 5. Lean4Lean is the most complete formal statement of Lean's type theory, and the place a verified kernel or verified compiler would take its semantics from. [con-leche](con-leche.md) took a shortcut through the same thesis: a consistency proof for a checker that does extra work, instead of a proof that the real algorithm is correct. Lean4Lean ships with Lean 4.35 as one of the `lake check --paranoid` checkers (see the [Lean Kernel Arena](lean-kernel-arena.md)).
