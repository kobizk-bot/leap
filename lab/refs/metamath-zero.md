# Metamath Zero

## What it is

[digama0/mm0](https://github.com/digama0/mm0), by Mario Carneiro: a proof language and checker in the Metamath tradition, where a proof is a fully explicit sequence of substitutions into axioms and checking does no reduction, unification or search. Paper: "Metamath Zero: The Cartesian Theorem Prover", [arXiv 1910.10703](https://arxiv.org/abs/1910.10703). Specifications (`.mm0`) are kept separate from proofs (`.mmb` binary proof files), and `mm1` is a front end with a Lisp-like metaprogramming layer that produces them.

## Claims

From the paper:

- A translation of set.mm, over 34,000 proofs, checks in 195 ± 5 ms, the fastest verification of set.mm.
- The reference platform is x86-64 Linux, and the long-term aim is to verify the verifier's implementation down to the binary executable, so that it can serve as a root of trust.

## Relevance

Goals 1 and 5, as the extreme point of the [beyond-the-kernel](../ideas/beyond-the-kernel.md) design space: if proofs are explicit enough, checking is nearly free and the checker small enough to verify at the machine-code level. Lean proof terms leave definitional unfolding and reduction to the kernel, which is what makes Lean checking expensive and Lean proofs compact. A Lean-to-explicit-derivation compiler would trade proof size for checking time and checker simplicity, which matters for zk (goal 2), where every step of the checker is paid for in the prover.
