# Aeneas

## What it is

[AeneasVerif/aeneas](https://github.com/AeneasVerif/aeneas): verification of safe Rust by translation to a pure functional model in Lean (also F*, Rocq and HOL4), using [Charon](https://github.com/AeneasVerif/charon) to extract Rust's MIR. Rust's ownership discipline lets mutable borrows become value transformations with backward functions, so most programs need no memory reasoning; panics become an error monad. Ho and Protzenko, "Aeneas: Rust Verification by Functional Translation", ICFP 2022. Lean is the main backend, with custom tactics and automation.

## Claims

- Microsoft verifies new Rust code in SymCrypt with Aeneas and Lean, starting with SHA-3 and ML-KEM ([MSR blog](https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/)).
- "Scaling Verification of Cryptographic Software with Aeneas, Rust, and Lean" ([arXiv 2609.15648](https://arxiv.org/abs/2609.15648)): a 237 KLOC Lean development proves safety, panic-freedom and functional correctness of 16.7 KLOC of Rust for post-quantum cipher suites on x86-64 and ARM; agents write the proofs, the Lean kernel checks them.
- Used to link con-ron's Rust checker to its Lean twin ([con-leche and con-ron](con-leche.md)) and to produce the Aegis benchmark of [EasyProver](easyprover.md).

## Relevance

Goal 3, and a workload for goal 1: 237 KLOC of Lean for 16.7 KLOC of Rust is a 14:1 ratio, so implementation-level verification produces large, automation-heavy Lean developments whose build time is the bottleneck. The translation itself is trusted (Charon, the Aeneas model of Rust semantics, the Rust compiler below it), which is the gap verified compilation (goal 5) would address.
