# EasyProver

## What it is

"Scaling Lean Theorem Proving for Real-World Code Verification", [arXiv 2610.38174](https://arxiv.org/abs/2610.38174). A Lean proving system built from recursive agents with isolated contexts, asynchronous search, parallel tactic probing and an elastic elaboration service. Also introduces Aegis, a benchmark that turns competitive programming problems into verification tasks over real implementations: safe Rust solutions, translated to Lean with Aeneas, with generated specifications labelled by kernel-checked proofs or refutations.

## Claims

From the abstract:

- With an off-the-shelf frontier model and no training: 669/672 PutnamBench, all six IMO 2026 formalizations, 597/600 NTP4VC verification conditions and all 189 VERINA tasks, by proof or refutation.
- Aegis: 2,045 differentially validated Rust-Lean program pairs and 11,533 candidate specifications; EasyProver proves 1,054 of a stratified sample of 2,000 statements (52.7%) within 30 minutes each.

## Relevance

Goals 1 and 3. The elastic elaboration service is a design reference for distributed elaboration, and Aegis is a candidate [benchmark](../../bench) workload with implementation-level obligations: fixed-width arithmetic, explicit failure, loops, casts and functionalized mutation.
