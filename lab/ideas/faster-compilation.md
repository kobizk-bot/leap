# Faster compilation and the development loop

## Goals

1 (fast building and checking), 4 (tooling). Status: proposal; no new benchmark results. [Discussion](../discussion/faster-compilation.md).

## Sketch

Optimize the wall time between an edit and usable feedback, and separately the time to a complete build or independent verification. Here “compilation” includes orchestration, imports, elaboration, proof checking, code generation and native compilation; measuring them separately prevents optimizing the wrong phase.

The [existing sample](../bench/kernel-share.md) puts import at 38–54% of per-file CPU time and kernel checking near 4–5% on randomly selected files. It is a small sample with prebuilt dependencies, not a full-build profile. The [build-pipeline reference](../refs/lean-build-pipeline.md) describes upstream work on artifact caching, private interfaces, parallelism and incrementality. Establish the baseline on the pinned toolchain before adding competing machinery.

Investigate in this order, revising the order if measurement disagrees:

1. **Avoid rebuilding unchanged work.** Use compatible upstream artifact caches; measure hits, misses and download overhead. Check whether private proof edits actually invalidate dependents on the workload's module system. Keep cache identity tied to all relevant build inputs.
2. **Keep imports and elaborator state warm.** Prototype a persistent worker for a fixed toolchain and project snapshot. Reuse a valid command prefix after edits, then re-elaborate the affected suffix. Measure startup, IPC, state validation and memory alongside in-worker time. The [turbo-lean review](../refs/turbo-lean.md) demonstrates why internal millisecond timings alone are insufficient.
3. **Reduce avoidable elaboration.** Profile expensive typeclass search, simplification, generated terms and repeated metaprograms. Try localized source or tactic changes before a compiler fork. Reusing declarations below an edit requires accounting for parser and elaborator state, including notation, instances, attributes, options and plugins; declaration dependency hashes alone do not capture this.
4. **Tune code generation and scheduling where they matter.** Separate proof feedback from runnable artifacts when the workflow permits it; build required metaprogram/native dependencies before use. Measure job counts, critical path and memory pressure. More workers can increase wall time through contention.
5. **Reuse dean results.** Add [statement lookup](dean-lookup.md) for repeated proof work and [decide optimizations](faster-decide.md) for costly fresh computation. Report their contribution separately from general compilation changes.

An additional workflow experiment is to [disable local kernel type checking](skip-local-type-checking.md) during iteration and defer or offload full validation. Measure both local feedback and time to a checked result.

## Builds on

[Lean build pipeline](../refs/lean-build-pipeline.md), [turbo-lean](../refs/turbo-lean.md), [EasyProver](../refs/easyprover.md), [content-addressed store](content-addressed-store.md), and the shared [benchmarks](../../bench/README.md).

## Open questions

| Question | Cheapest experiment |
| --- | --- |
| What dominates the actual agent loop? | Pin a representative project and record a clean build, no-op build, proof-body edit, statement edit and dependency edit. Separate warm and cold states explicitly. |
| Is import reuse worth a daemon? | Compare stock CLI, an existing language-server session, and one persistent-worker prototype on the same edit sequence, including total client latency and resident memory. |
| Does existing caching solve most of the problem? | Compare disabled, local-hit, remote-hit and miss cases; record toolchain/platform compatibility and transfer time. |
| Is the bottleneck native compilation or elaboration? | Collect per-phase timings for the critical modules and change one relevant setting at a time. Verify required runnable outputs still work. |
| Does reuse survive realistic edits correctly? | Compare incremental outputs and independent validation against a clean rebuild after proof, interface, notation, instance, option and plugin changes. |

First deliverable: a reproducible edit-to-feedback benchmark with exact project/toolchain revisions, hardware, cache states, repeated-run median and tail latency, CPU, peak memory and time to full validation. Choose one intervention from the measured bottleneck; publish both wins and regressions. A fast feedback result must say whether full validation has completed.
