# Kernel share of checking time

How much of the time to build and check Lean code is spent in the kernel, measured with Lean's profiler.

## Method

Lean 4.35.0, in a checkout of CompPoly (`fd569e6`) with its Mathlib dependency prebuilt. Each file is re-elaborated with `lake env lean -Dprofiler=true FILE` (no `.olean` written), on a shared 16-core host. The profiler's cumulative categories add up to the process's user plus system time. "type checking" is the kernel; "import" is loading the `.olean` files of the imports; everything else is elaboration in the wide sense (tactics, `simp`, typeclass inference, the interpreter running metaprograms, linters, compilation). Files: 16 Mathlib modules and 10 CompPoly modules drawn uniformly at random (Python `random.Random(1)`), plus three CompPoly certificate files picked as kernel-heavy.

## Result

| workload | files | CPU total | import | kernel | kernel, excluding import |
| --- | ---: | ---: | ---: | ---: | ---: |
| Mathlib, random | 16 | 49.2 s | 38% | 3.7% | 6.0% |
| CompPoly, random | 10 | 19.4 s | 54% | 5.3% | 11.7% |
| CompPoly `XPowTwoPowModCertificate` | 1 | 9.6 s | 11% | 18% | 20% |

Per file, the kernel's share of non-import time ranged from 0 to 24%. On the Mathlib sample the largest non-import categories were the interpreter running metaprograms (12.7%), typeclass inference (9.5%, plus 2.5% under `sym typeclass inference`), plain elaboration (6.9%), `simp` (4.9%) and tactic execution (4.8%), each larger than or comparable to the kernel. The other two certificate files (`SexticCertData`, `RabinCertificate`) spent 0.1% and 3.2% in the kernel; their cost is elaboration and interpretation.

A whole-library cross-check gives a higher share. The official kernel replays all of Mathlib in about 41 CPU-minutes on this host ([langbench](https://github.com/mitschabaude-bot/langbench/blob/main/results/lean-kernel/corpora.md)), and a full Mathlib build takes 9 min 30 s at 2300% CPU on an AMD EPYC 9455, about 3.6 CPU-hours ([Lean FRO, April 2026](https://lean-lang.org/presentations/20260424_INRIA/)). Allowing for the faster cores there, the kernel is roughly 10 to 20% of a full build, if replay costs what the in-build check costs. Scaled up, the random sample predicts only about 16 kernel-minutes for Mathlib: 16 files miss the heavy tail of large and evaluation-heavy files.

dean's production measurements give the verifier's view of the same question: on Proximity Prize checks kernel replay is about 6% of a 190 s run, the rest being Mathlib import inside the exporter, while a `decide`-heavy submission spent 755 s single-threaded in replay alone ([dean `docs/benchmark.md`](https://github.com/zksecurity/dean-monorepo/blob/main/dean/docs/benchmark.md)).

## Reading

For building and developing, the kernel is a minor fraction, between about 5% and 20%: import and elaboration dominate, and even an infinitely fast kernel would cut a build by at most a fifth. The kernel matters where it is the whole job: independent re-checking (`lake check`, `leanchecker`, comparator, hosted verifiers such as lean-verifier), where the official kernel needs about 41 minutes single-threaded for all of Mathlib on this host ([langbench](https://github.com/mitschabaude-bot/langbench/blob/main/results/lean-kernel/corpora.md)) and the fastest external checkers about 1 to 2 minutes (see the [Lean Kernel Arena](../refs/lean-kernel-arena.md)); and in the rare kernel-heavy files that prove by evaluation. The cheapest experiment that settles the share is a profiled full build of Mathlib (`-Dprofiler=true` through Lake), summing the categories across all files.
