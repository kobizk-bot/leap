# Project builds

Leap completed 12 timed project comparisons. It matched stock Lean’s diagnostics on 12 and built faster on 6.

Each project row covers the default build at the linked commit. Exact means Leap built the same modules as stock Lean and emitted matching diagnostic messages, including warnings. We compare messages by module and exclude build progress. A commit link pins the source, including the project’s dependency manifest.

Speedup is stock time divided by Leap time. Values below 1× mean Leap took longer. Both memory columns show stock first, then Leap. Lower is better.

| Project | Lean | Leap commit | Compatibility | Stock s | Leap s | Speedup | Peak anon MiB | Peak PSS MiB |
|---|---|---|---|---:|---:|---:|---:|---:|
| [con-leche @ 442df7edad](https://github.com/leanprover/con-leche/tree/442df7edad19516790536bd8b7d495c2ad08b884) | 4.36.0 | 2f906590f1 | FAIL, 1 failed, 138 blocked | — | — | — | — | — |
| [plausible @ 054b228ce0](https://github.com/leanprover-community/plausible/tree/054b228ce0ac61d767c6e71ba73a24728f191b72) | 4.36.0 | 2f906590f1 | Exact (13 modules) | 4.19 | 9.35 | 0.45× | 267 / 642 | 594 / 1,045 |
| [Qq @ ff055a2fcc](https://github.com/leanprover-community/quote4/tree/ff055a2fcc835935e0ae607339b455a5f5896b4b) | 4.36.0 | 2f906590f1 | Exact (14 modules) | 7.30 | 11.84 | 0.62× | 299 / 641 | 665 / 1,051 |
| [batteries @ b4b25a3886](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) | 4.36.0 | 2f906590f1 | Exact (188 modules) | 20.63 | 18.48 | 1.12× | 1,117 / 988 | 1,785 / 1,671 |
| [aesop @ 66ff77cf0c](https://github.com/leanprover-community/aesop/tree/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) | 4.36.0 | 2f906590f1 | Exact (167 modules) | 18.87 | 18.32 | 1.03× | 770 / 860 | 1,207 / 1,279 |
| [proofwidgets @ 2f0f3520da](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) | 4.36.0 | 05eb5ef857 | Exact (27 modules) | 7.71 | 12.13 | 0.64× | 549 / 582 | 1,392 / 1,123 |
| [cslib @ cf7f896be1](https://github.com/leanprover/cslib/tree/cf7f896be139c3dc3c3289e716a2c61a9a98d38c) | 4.36.0 | c33e7e4075 | Exact (311 modules) | 52.17 | 68.98 | 0.76× | 2,724 / 1,853 | 4,221 / 3,043 |
| [Lean core @ 611c117bfa](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) | 4.36.0 | 361d58be67 | Exact (2,419 modules) | — | — | — | — | — |
| [con-nf @ 4f2d84a7e6](https://github.com/leanprover-community/con-nf/tree/4f2d84a7e6716c91c6619776afcfc2cb9f4e86e6) | 4.36.0 | 05eb5ef857 | Exact (65 modules) | 40.92 | 38.24 | 1.07× | 1,034 / 711 | 2,112 / 1,420 |
| [pfr @ 54dc86a9c2](https://github.com/teorth/pfr/tree/54dc86a9c2eb28daf5b9f7593205cdc12345f27c) | 4.36.0 | c33e7e4075 | Exact (85 modules) | 76.01 | 125.70 | 0.60× | 1,743 / 2,125 | 4,073 / 3,476 |
| [flt @ c507a32267](https://github.com/ImperialCollegeLondon/FLT/tree/c507a322670425d83dfe50d92647a4a3a6e35812) | 4.36.0 | c6e49f94ee | Exact (261 modules) | 176.16 | 94.06 | 1.87× | 3,220 / 2,211 | 7,026 / 3,838 |
| [pnt @ 471f10c816](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9) | 4.36.0 | c6e49f94ee | Exact (210 modules) | 148.41 | 215.16 | 0.69× | 3,413 / 2,706 | 5,389 / 4,170 |
| [sphere-eversion @ 33ab3d6268](https://github.com/fpvandoorn/sphere-eversion/tree/33ab3d626854a0f0f04ed5772e3102d652e96475) | 4.35.0 | fcbb5a2a8c | Exact (61 modules) | 56.87 | 45.50 | 1.25× | 2,409 / 1,625 | 4,083 / 4,211 |
| [carleson @ c62e784114](https://github.com/fpvandoorn/carleson/tree/c62e784114cbe90a3cef7c94106d5f8c28640c1a) | 4.35.0 | fcbb5a2a8c | Exact (121 modules) | 103.05 | 100.35 | 1.03× | 2,767 / 1,938 | 4,272 / 4,359 |
| [grh-compact @ 72fead102f](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) | 4.35.0 | fcbb5a2a8c | FAIL, 5 modules | — | — | — | — | — |

## Method

We ran each timed comparison on the same Linux VM with 16 virtual CPUs and 31 GiB RAM (AMD EPYC family 26, model 68, stepping 0). We used the default parallelism of each build tool. The order was stock, Leap, Leap, stock (ABBA). Times are the arithmetic mean of two runs per tool. Each memory figure is the higher peak across those runs.

Before each timed run we removed the project’s build outputs and workspace configuration cache, used a fresh home directory and dropped the OS page cache. We built the project and its dependencies from source except for the pinned Mathlib dependency closure. Both tools used the same cached Mathlib revision. Downloading and preparing those artifacts was outside the timed interval. We preloaded the corresponding dependency cache into each home directory for projects that use Mathlib. The standalone library rows build those libraries from source.

We measured elapsed time for the full default command, including startup. We sampled anonymous memory from the build cgroup and summed proportional set size (PSS) across its processes, including kernel workers, every 150 ms plus scan time. PSS apportions shared pages across processes. Short peaks can fall between samples.

A failed build has no speedup. The GRH row uses the compact edition. Lean core is a compatibility check on Init, Std and Lean. The self-host build consumes parser exports and compares declarations as it builds, so its time would include work absent from stock compilation.

The [individual runs](runs.tsv) include full commits, Mathlib pins, CPU times, instruction counts and CPU steal time. Run `python3 report.py` in this directory to regenerate this page.
