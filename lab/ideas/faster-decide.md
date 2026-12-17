# Faster `decide`

## Goals

1 (fast building and checking), 4 (tooling). Status: proposal; no new speed measurements yet. [Discussion](../discussion/faster-decide.md).

## Sketch

Treat proof by computation as a workload of its own. Our [kernel-share measurements](../bench/kernel-share.md) record a `decide`-heavy production submission with 755 seconds of single-threaded replay, while random Mathlib and CompPoly files spend much less of their time in the kernel. This makes `decide` a plausible expensive tail, not yet an established dominant cost across builds.

Separate three costs: synthesizing a `Decidable` instance, evaluating it during proof construction, and reducing the resulting term during independent kernel replay. Speeding up the tactic alone may leave replay unchanged. Report each phase and total wall time.

Start with changes that preserve the existing acceptance policy:

1. Compare ordinary `decide` with `decide +kernel` on the pinned toolchain. The [Lean tactic reference](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/#Lean.Parser.Tactic.decide) describes the latter as avoiding duplicate evaluation during proof construction. Measure independent replay separately; that claim does not imply replay disappears.
2. Improve the decision procedure: use efficient data representations, share repeated subcomputations, and replace reducibility-hostile instances where justified. Require the same theorem statement and dependencies in every comparison.
3. For expensive domains, compute a certificate using a fast producer and prove a small checker correct once. Each theorem supplies a certificate whose validation reduces cheaply. Count certificate generation, serialization, proof construction, storage, and replay; a large certificate can simply move the bottleneck.
4. Reuse an already checked theorem through [dean lookup](dean-lookup.md). This helps repeated computations; it cannot make a novel computation cheap.

Native evaluation is a separate trust choice. Lean's [proof-validation manual](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) explains that native proofs depend on compiler correctness. Record transitive axioms and the verifier's actual policy rather than presenting a native timing as an equivalent kernel-only speedup. Any new evaluator or kernel reduction optimization also needs its own correctness argument.

## Builds on

[Kernel share](../bench/kernel-share.md), [dean](../refs/dean.md), [checking without a small kernel](beyond-the-kernel.md), and [dean lookup](dean-lookup.md). These are complementary approaches: cheaper fresh computation and reuse of prior computation.

## Open questions

| Question | Cheapest experiment |
| --- | --- |
| Which computations dominate? | Collect the slowest declarations from a pinned production submission and one representative ordinary workload; profile instance synthesis, tactic evaluation, and replay. Include fast declarations as controls. |
| Does `+kernel` help end to end? | Compile equivalent theorem variants in separate modules; export and replay each with the same checker, cache disabled. |
| Is the decision algorithm or reduction machinery responsible? | Compare equivalent instances on one expensive proposition and count reduction work where instrumentation allows. |
| Would certificates beat direct reduction? | Pick one repeated domain, implement the smallest checker, prove its soundness, and compare total fresh and repeated costs. |

First deliverable: a reproducible phase breakdown with exact revisions, input hashes, options, CPU/wall time, peak memory, term/export sizes, and axiom sets. Follow with one optimization only if it improves total time under the same acceptance policy. Leave failed experiments in `protos/`.
