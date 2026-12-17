# Checking without a small kernel

## Goals

1 (fast building and checking), 2 (zk), 5 (formal theory of Lean).

## Sketch

Lean follows the de Bruijn criterion: an untrusted elaborator produces explicit proof terms, and a small kernel re-checks them. The kernel is about 5 to 20% of build time ([kernel share](../bench/kernel-share.md)); import and elaboration are the rest. So the question is less "how do we make the kernel faster" than "which architecture makes the whole pipeline faster, and what does it give up". The known alternatives:

- **LCF style** (HOL Light, HOL4, Isabelle). Theorems are an abstract type whose only constructors are the inference rules; tactics call them directly and no proof term is stored. Checking is folded into proof search, so there is no separate replay to pay for, but also nothing to re-check independently, export, cache by content or prove in zero knowledge. Isabelle can record proof terms, off by default because of their cost. The trust story is a verified kernel: [Candle](../refs/cakeml.md) is HOL Light verified down to machine code. Not faster in total, since the tactic work is the same, and it gives up goal 2.
- **Trusted elaborator, no kernel** (Agda, Idris; F* and Dafny with an SMT solver). Saves the kernel's share and the cost of building full terms, at the price of trusting the whole elaborator or solver. The expensive parts (unification, instance search, SMT) remain.
- **Certificates checked by small checkers.** Search runs outside, and only a certificate is checked: SAT with LRAT in Lean's `bv_decide`, SMT proof reconstruction, Lean's `decide` by kernel evaluation. This is where a fast, trusted evaluator pays: `bv_decide`'s LRAT checker runs as compiled code through `Lean.ofReduceBool`, putting Lean's compiler in the trusted base, which a [verified compiler](../refs/certicoq.md) would remove.
- **Very small proof formats.** [Metamath Zero](../refs/metamath-zero.md) checks a translation of set.mm, over 34,000 proofs, in about 200 ms: the proof is a fully explicit derivation, and the checker does no reduction or search at all. Speed moves into the producer, and proof size grows.
- **Trust a cache instead of re-checking.** What Lake already does: imported `.olean` files are not re-checked. dean makes this explicit with content addresses and attested bases; signatures move trust to whoever checked first. The fastest re-check is no re-check.
- **Succinct proofs.** Verify a SNARK of a kernel run instead of re-running it ([zklean](../refs/zklean.md), [Ix](../refs/ix.md)): milliseconds to verify, about four orders of magnitude more to prove.

None of these removes the dominant costs. The measured levers are elsewhere: import (38 to 54% of per-file CPU in the sample, paid again by every process that imports Mathlib), the interpreter running metaprograms (13% on the Mathlib sample), and re-elaboration of unchanged code. A Lean-compatible architecture that keeps proof terms for independent checking and zk, but never re-does elaboration or import work it has done before, is the design target: elaboration results and environments cached by content address ([content-addressed store](content-addressed-store.md)), persistent workers holding imported environments (as turbo-lean's zygote and the language server do), and a fast external kernel only where independent checking is the job.

## Builds on

[dean](../refs/dean.md), [Lean Kernel Arena](../refs/lean-kernel-arena.md), [con-leche](../refs/con-leche.md), [Metamath Zero](../refs/metamath-zero.md), [CakeML and Candle](../refs/cakeml.md), [turbo-lean](../refs/turbo-lean.md), [Lean's build pipeline](../refs/lean-build-pipeline.md).

## Open questions

- What does import actually cost, and why per process? Measure `importModules` for Mathlib against the size of the environment, and compare with a forked worker that inherits an imported environment, on a full Mathlib build.
- How much of the interpreter's 13% disappears if Mathlib's tactics and metaprograms are precompiled? One build with `precompileModules` on the tactic libraries answers it.
- Is the kernel share 5% or 20%? A profiled full Mathlib build ([kernel share](../bench/kernel-share.md)).
- Can certificate-producing tactics (`bv_decide`, `omega`, `grind`) emit certificates that a fast external checker verifies, keeping proof terms small for export and zk? Count how much of Mathlib's term size comes from such tactics.
