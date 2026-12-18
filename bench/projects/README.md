# Project builds

Each project row covers the default build at the linked commit. Exact means Leap built the same modules as stock Lean and emitted matching diagnostic messages, including warnings. We compare messages by module and exclude build progress. A commit link pins the source, including the project’s dependency manifest.

Speedup is stock time divided by Leap time. Values below 1× mean Leap took longer. Each row has its own stock baseline. Compare speedups within rows because the runs can be on different machines. Both memory columns show stock first, then Leap. Lower is better.

## Lean 4.36.0

Leap 0.9 matched stock Lean’s diagnostics on 11 of 11 timed projects and built 5 faster. Leap main matched stock Lean’s diagnostics on 5 of 5 timed projects and built 3 faster.

| Project | Leap commit | Compatibility | Stock s | Leap s | Speedup | Peak anon MiB | Peak PSS MiB |
|---|---|---|---:|---:|---:|---:|---:|
| [con-leche @ 442df7edad](https://github.com/leanprover/con-leche/tree/442df7edad19516790536bd8b7d495c2ad08b884) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (712 modules) | 183.35 | 95.91 | 1.91× | 3,054 / 2,509 | 3,981 / 3,033 |
| [plausible @ 054b228ce0](https://github.com/leanprover-community/plausible/tree/054b228ce0ac61d767c6e71ba73a24728f191b72) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (13 modules) | 8.18 | 10.02 | 0.82× | 243 / 334 | 637 / 914 |
| [Qq @ ff055a2fcc](https://github.com/leanprover-community/quote4/tree/ff055a2fcc835935e0ae607339b455a5f5896b4b) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (14 modules) | 8.40 | 5.50 | 1.53× | 270 / 316 | 611 / 902 |
| [batteries @ b4b25a3886](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (188 modules) | 21.53 | 22.68 | 0.95× | 1,107 / 940 | 1,778 / 1,539 |
| [aesop @ 66ff77cf0c](https://github.com/leanprover-community/aesop/tree/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (167 modules) | 18.98 | 17.41 | 1.09× | 842 / 718 | 1,314 / 1,337 |
| [proofwidgets @ 2f0f3520da](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (27 modules) | 8.11 | 6.83 | 1.19× | 610 / 470 | 1,429 / 1,087 |
| [cslib @ cf7f896be1](https://github.com/leanprover/cslib/tree/cf7f896be139c3dc3c3289e716a2c61a9a98d38c) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (311 modules) | 58.99 | 75.31 | 0.78× | 2,632 / 1,857 | 4,112 / 3,133 |
| [cslib @ cf7f896be1](https://github.com/leanprover/cslib/tree/cf7f896be139c3dc3c3289e716a2c61a9a98d38c) | [main 01baf4e26b](https://github.com/zksecurity/leap/commit/01baf4e26b38dacdd7c4a090da643559d30c47b4) | Exact (311 modules) | 62.17 | 66.11 | 0.94× | 2,523 / 1,780 | 4,017 / 2,756 |
| [Lean core @ 611c117bfa](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (2,419 modules) | — | — | — | — | — |
| [con-nf @ 4f2d84a7e6](https://github.com/leanprover-community/con-nf/tree/4f2d84a7e6716c91c6619776afcfc2cb9f4e86e6) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (65 modules) | 55.09 | 57.08 | 0.97× | 921 / 702 | 2,098 / 1,548 |
| [con-nf @ 4f2d84a7e6](https://github.com/leanprover-community/con-nf/tree/4f2d84a7e6716c91c6619776afcfc2cb9f4e86e6) | [main 01baf4e26b](https://github.com/zksecurity/leap/commit/01baf4e26b38dacdd7c4a090da643559d30c47b4) | Exact (65 modules) | 60.56 | 52.23 | 1.16× | 907 / 652 | 2,184 / 1,302 |
| [pfr @ 54dc86a9c2](https://github.com/teorth/pfr/tree/54dc86a9c2eb28daf5b9f7593205cdc12345f27c) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (85 modules) | 83.56 | 114.18 | 0.73× | 3,679 / 2,088 | 4,087 / 3,475 |
| [pfr @ 54dc86a9c2](https://github.com/teorth/pfr/tree/54dc86a9c2eb28daf5b9f7593205cdc12345f27c) | [main 01baf4e26b](https://github.com/zksecurity/leap/commit/01baf4e26b38dacdd7c4a090da643559d30c47b4) | Exact (85 modules) | 73.19 | 77.42 | 0.95× | 1,809 / 1,716 | 4,074 / 2,729 |
| [flt @ c507a32267](https://github.com/ImperialCollegeLondon/FLT/tree/c507a322670425d83dfe50d92647a4a3a6e35812) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (261 modules) | 146.57 | 71.54 | 2.05× | 3,163 / 2,270 | 7,032 / 3,847 |
| [flt @ c507a32267](https://github.com/ImperialCollegeLondon/FLT/tree/c507a322670425d83dfe50d92647a4a3a6e35812) | [main 01baf4e26b](https://github.com/zksecurity/leap/commit/01baf4e26b38dacdd7c4a090da643559d30c47b4) | Exact (261 modules) | 166.81 | 79.20 | 2.11× | 3,371 / 2,120 | 7,051 / 3,377 |
| [pnt @ 471f10c816](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9) | [0.9 a611a785ca](https://github.com/zksecurity/leap/commit/a611a785ca2a65109b2f2feb8c792a2dd77371af) | Exact (210 modules) | 123.11 | 153.77 | 0.80× | 3,825 / 2,662 | 5,706 / 4,244 |
| [pnt @ 471f10c816](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9) | [main 01baf4e26b](https://github.com/zksecurity/leap/commit/01baf4e26b38dacdd7c4a090da643559d30c47b4) | Exact (210 modules) | 123.09 | 92.20 | 1.34× | 3,327 / 2,163 | 5,415 / 3,434 |

## Lean 4.35.0

Leap 0.9 matched stock Lean’s diagnostics on 3 of 3 timed projects and built 3 faster.

| Project | Leap commit | Compatibility | Stock s | Leap s | Speedup | Peak anon MiB | Peak PSS MiB |
|---|---|---|---:|---:|---:|---:|---:|
| [sphere-eversion @ 33ab3d6268](https://github.com/leanprover-community/sphere-eversion/tree/33ab3d626854a0f0f04ed5772e3102d652e96475) | [0.9 0c5c855415](https://github.com/zksecurity/leap/commit/0c5c855415c6f5e30cb57534459bf4a226a3f10a) | Exact (61 modules) | 64.07 | 49.85 | 1.29× | 2,766 / 1,178 | 4,221 / 2,623 |
| [carleson @ c62e784114](https://github.com/fpvandoorn/carleson/tree/c62e784114cbe90a3cef7c94106d5f8c28640c1a) | [0.9 0c5c855415](https://github.com/zksecurity/leap/commit/0c5c855415c6f5e30cb57534459bf4a226a3f10a) | Exact (121 modules) | 106.65 | 95.44 | 1.12× | 2,913 / 1,428 | 4,558 / 2,836 |
| [grh-compact @ 72fead102f](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) | [0.9 0c5c855415](https://github.com/zksecurity/leap/commit/0c5c855415c6f5e30cb57534459bf4a226a3f10a) | Exact (794 modules) | 1463.43 | 1035.66 | 1.41× | 10,332 / 5,301 | 18,194 / 7,403 |

## Method

Each comparison ran on one Linux VM with 16 virtual CPUs and 31 GiB RAM. We tested main on Lean 4.36.0 on AMD EPYC family 26, model 68, stepping 0; 0.9 on Lean 4.36.0 and 0.9 on Lean 4.35.0 on AMD EPYC family 26, model 2, stepping 1. We used the default parallelism of each build tool. The order was stock, Leap, Leap, stock (ABBA). Times are the arithmetic mean of two runs per tool. Each memory figure is the higher peak across those runs.

Before each timed run we removed the project’s build outputs and workspace configuration cache, used a fresh home directory and dropped the OS page cache. We built the project and its dependencies from source except for the pinned Mathlib dependency closure. Both tools used the same cached Mathlib revision. Downloading and preparing those artifacts was outside the timed interval. We preloaded the corresponding dependency cache into each home directory for projects that use Mathlib. The standalone library rows build those libraries from source. When Mathlib itself is the project, we also build it and its dependencies from source.

We measured elapsed time for the full default command, including startup. We sampled anonymous memory from the build cgroup and summed proportional set size (PSS) across its processes, including kernel workers, every 150 ms plus scan time. PSS apportions shared pages across processes. Short peaks can fall between samples.

A failed build has no speedup. The GRH row uses the compact edition. Lean core is a compatibility check on Init, Std and Lean. The self-host build consumes parser exports and compares declarations as it builds, so its time would include work absent from stock compilation.

The [individual runs](runs.tsv) include full commits, Mathlib pins, CPU times, instruction counts and CPU steal time. Run `python3 report.py` in this directory to regenerate this page.
