# Mathlib benchmarks

The figures in the main README, in full. leap 4.36-0.10 as released (5bb8207736), against stock Lean 4.36.0, with Mathlib at fc4f59e577fe. The machine is an Intel Core Ultra 5 235 (14 cores: 6 performance, 8 efficiency; 32 GB RAM; Linux 7.0.0), measured on 2026-12-18. Each figure is the median of two ABBA rounds from empty build outputs and caches. A ratio is stock divided by leap, so above 1 means leap is faster or uses less memory.

| Time | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 28m 04s | 14m 19s | 1.96× |
| Mathlib from source, as a project's dependency | 28m 06s | 14m 20s | 1.96× |
| New project importing Mathlib, cache download + build | 29s | 1m 03s | 0.46× |

| Peak memory | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 4.70 GiB | 2.30 GiB | 2.04× |
| Mathlib from source, as a project's dependency | 4.80 GiB | 2.37 GiB | 2.03× |
| New project importing Mathlib, cache download + build | 0.54 GiB | 1.18 GiB | 0.46× |

The cache rows build a new project that imports Mathlib with each tool's own cache, from an empty home: `lake exe cache get` then `lake build` against `leap cache get` then `leap build`. The from-source rows point leap's cache at an empty directory, so that leap builds Mathlib too.

Peak memory is the build's peak anonymous memory: what its processes allocate, which has to fit in RAM. It leaves out mapped files such as `.olean`s, which the OS can drop and reread.
