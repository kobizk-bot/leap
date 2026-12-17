# Lean Kernel Arena and external checkers

## What it is

[arena.lean-lang.org](https://arena.lean-lang.org) ([leanprover/lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena)), run by the Lean FRO: a benchmark that runs independent Lean kernel implementations on the same `lean4export` NDJSON exports. Test kinds: invalid inputs that must be rejected (soundness), valid ones that must be accepted (completeness), corner cases with no prescribed outcome, and real corpora (Init, Std, cedar, cslib, Mathlib, …). Time is reported as virtual CPU time from user instruction counts at 6.0 G instructions per second. Checkers include:

- **official**: Lean's C++ kernel, via `leanchecker`.
- **[nanoda](https://github.com/ammkrn/nanoda_lib)** (Rust, Ammkrn): the oldest independent checker; used inside [zklean](zklean.md). Book: [Type checking in Lean 4](https://ammkrn.github.io/type_checking_in_lean4/).
- **[lean4lean](lean4lean.md)**, **[con-leche and con-ron](con-leche.md)**: checkers with formal correctness or consistency work.
- **[nano-lean](https://github.com/sdiehl/nano-lean)** (Rust, Stephen Diehl): normalization by evaluation over hash-consed de Bruijn terms, parallel; also ships `nl-watch` (cached re-checking of a Lake project on save) and `olean-export`, a Rust exporter with a compact binary format (`blean`).
- **[sokonanoda](https://github.com/intgrah/sokonanoda)** (Rust): a distant fork of nanoda whose conversion check is replaced by a closure-based one, inspired by smalltt.

Lean 4.35 bundles lean4lean, nanoda, con-leche and con-ron with the toolchain; `lake check --paranoid` accepts a project only if all of them and the official kernel do ([release notes](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/)).

## Claims

From the Arena site (round in progress, read 2026-11-03), Mathlib virtual time and peak memory:

| checker | Mathlib | memory | must-reject tests wrongly accepted |
| --- | ---: | ---: | --- |
| nano-lean | 1.3 min | 5.2 GB | 0 of 80 |
| sokonanoda | 1.4 min | 5.3 GB | 0 of 80 |
| nanoda (4 threads) | 15.2 min | 6.0 GB | 1 of 80 |
| con-leche (4 workers) | 21.6 min | 5.1 GB | 0 of 80 (3 declined) |
| official v4.34.1 | 32.3 min | 9.9 GB | 0 |
| lean4lean | 38.8 min | 11.6 GB | 0 |

nano-lean's README: all of Mathlib (718k declarations) from its binary export in 57.4 s on one thread and 11.85 s on 14 threads of an M4 Max, at about 710 to 750 G instructions.

## Verified

On a 562 MB, 10.2M-line export of `Std` (and `Init`) made with Lean 4.35.0's bundled `leanexport`, one checker at a time on a shared 16-core host (load around 7), wall clock and user instructions from `perf stat`:

| checker | threads | wall | instructions | peak RSS |
| --- | ---: | ---: | ---: | ---: |
| nano-lean `b153385` | 4 | 6.8 s | 53 G | 0.94 GB |
| con-ron (Lean 4.35.0) | 4 | 21.1 s | 318 G | 0.98 GB |
| con-leche (Lean 4.35.0) | 4 | 36.3 s | 671 G | 0.68 GB |
| official `leanchecker --from-export` | 1 | 101 s | 631 G | 0.94 GB |

All four accepted. nano-lean's lead holds in instructions, not just in parallelism: 12x fewer than the official kernel. nanoda (Lean 4.35.0's `nanoda_bin`, our own configuration) was stopped at 35 GB resident; the Arena runs it at 0.7 GB on `std`, so the configuration rather than the checker is the likely cause.

**Our own checkers.** [langbench](https://github.com/mitschabaude-bot/langbench) had coding agents write independent checkers in seven languages ([results](https://github.com/mitschabaude-bot/langbench/blob/main/results/lean-kernel/comparison.md)); the Rust one reached 0.08x the official kernel on Mathlib at 4 threads. Its continuation by Claude Opus (`~/bench/runs/rust-opus` on the agent server), with no restrictions on reading other checkers, reports 980 G user instructions on Mathlib with profile-guided optimization at 4 threads and 9.2 GB peak (`efd76e6`, falling further in ongoing work), against 553 G for sokonanoda on the same host; parts of its term store and universe handling are verified in Verus, its evaluator and conversion are not. On an 828-case regression suite (Arena tests, con-leche's end-to-end fixtures, and witnesses of soundness bugs found in the langbench checkers) it passes 804, while sokonanoda with the Arena's flags passes 714 and accepts 81 inputs that must be rejected, among them recursors with wrong K flags or rules and large elimination from a nested `Prop` inductive. The Arena's 80 must-reject tests do not catch these.

### Full pinned Mathlib replay in leap

Our [Mathlib baseline](../protos/mathlib-kernel/README.md) audits and exports all 770,558 safe, total constants from Mathlib `85e3a25` on Lean 4.34.0-rc2. Bundled con-ron 4.35.0 accepts the original export in verified mode, completing all pending checks, with about 139 s reported internally on four workers. Nano-lean `0682747` accepts all constants in 25.08 s after omitting 106 kernel-irrelevant grouping fields; the raw export fails its importer. These are different measurement methods and not a controlled speedup ratio.

On 132 available con-leche must-reject e2e fixtures, con-ron rejects all; that nano-lean build accepts 20. Stock Lean 4.35.0 rejects 13 of those 20 and accepts seven, separating actual stock-kernel disagreements from stricter con-ron expectations. This is evidence about the pinned builds and cases, not an exhaustive soundness audit.

## Relevance

Goals 1 and 5. External checkers are already 20 to 25x faster than the official kernel on Mathlib, and one checker with a consistency proof is 1.5 to 2.7x faster; the kernel is not where Lean's speed has to come from, except for independent re-checking, which is exactly the job of hosted verifiers, `lake check` and dean (see the [kernel share](../bench/kernel-share.md)). The Arena's soundness suite is small; a shared, larger corpus of must-reject inputs, like the one built for langbench, is a cheap contribution with outsized value.
