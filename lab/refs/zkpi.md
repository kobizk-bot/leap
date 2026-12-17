# zkPi

## What it is

"zkPi: Proving Lean Theorems in Zero-Knowledge", Evan Laufer, Alex Ozdemir and Dan Boneh (Stanford), [ePrint 2024/267](https://eprint.iacr.org/2024/267), CCS 2024. A zkSNARK for the statement "this Lean theorem has a proof", with the proof hidden. The core problem the paper names is an efficient zkSNARK for dependent type checking; the approach has the prover supply the type checker's derivation (inference trees), which is easier to check in a circuit than to construct. It covers a restricted subset of Lean's type theory.

## Claims

The paper's §7.2 evaluates 2,000 sampled theorems, half from each library: 57.9% of the standard-library sample and 14.1% of the Mathlib sample succeeded. Missing features include quotients, inductive families and eta expansion; memory/time exhaustion also causes failures. These are sample success rates under its resource limits, not feature-completeness claims. Reported proof generation is at most about 4.5 minutes; the pipeline allows 30 minutes and setup can dominate.

## Verified

Our [controlled coverage probes](../protos/custom-kernel/coverage/README.md) reproduce quotient and eta failures in the pinned implementation. A small indexed case reaches circuit compilation, while a `Nat.le_trans` certificate fails native simulation despite passing the native checker. The identity control produces a verified proof. These are seven selected cases, not a reproduction of the paper's library-wide sample.

## Relevance

Goal 2: the academic baseline for zk Lean, with a custom circuit for type checking rather than a general zkVM running a checker. [zklean](zklean.md) takes the other route (an off-the-shelf checker in SP1) and gets full coverage of what nanoda checks at a large prover cost; [Ix](ix.md) builds a dedicated zkDSL for its own checker. The trade-off between a custom checking circuit and a general zkVM is the main design decision for a zk Lean stack.
