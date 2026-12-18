# Mathlib benchmarks

The figures in the main README, in full. leap 4.36-0.9, measured at a611a785ca, which differs from the tag only in tests and the changelog, against stock Lean 4.36.0, with Mathlib at fc4f59e577fe. The machine is an Intel Core Ultra 5 235 (14 cores: 6 performance, 8 efficiency; 32 GB RAM; Linux 7.0.0), measured on 2026-12-18. Each figure is the median of two ABBA rounds from empty build outputs and caches. A ratio is stock divided by leap, so above 1 means leap is faster or uses less memory.

| Time | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 27m 56s | 14m 33s | 1.92× |
| Mathlib from source, as a project's dependency | 28m 05s | 14m 38s | 1.92× |
| New project importing Mathlib, cache download + build | 28s | 1m 05s | 0.43× |

| Peak memory | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source, as the workspace | 4.93 GiB | 2.54 GiB | 1.94× |
| Mathlib from source, as a project's dependency | 4.70 GiB | 2.54 GiB | 1.85× |
| New project importing Mathlib, cache download + build | 0.53 GiB | 1.22 GiB | 0.43× |

The cache rows build a new project that imports Mathlib with each tool's own cache, from an empty home: `lake exe cache get` then `lake build` against `leap cache get` then `leap build`.

Peak memory is the build's peak anonymous memory: what its processes allocate, which has to fit in RAM. It leaves out mapped files such as `.olean`s, which the OS can drop and reread.
