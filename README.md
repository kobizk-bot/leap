# leap

Leap is a Lean 4 toolchain written from scratch in Rust, built around [`leap-kernel`](kernel/), an independent safe-Rust kernel whose typed checking engine has a [machine-checked proof of soundness and consistency](kernel/verification/README.md). It runs directly on existing Lean 4 projects without changing `lean-toolchain` or replacing your Lean installation.

## Usage

Install Leap:

```sh
curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh
```

Then run `leap` with the same commands as `lake` in any Lean project (for example `leap build`) and expect it to just work. For Mathlib projects, run `leap cache get` to fetch Leap's prebuilt dependency cache (`lake exe cache get` fetches stock `.olean` files).

For the full CLI reference, flags, toolchains, caches, editor setup, platform details, and troubleshooting, see [`.agents/skills/leap/SKILL.md`](.agents/skills/leap/SKILL.md).

## Goals

1. **Fast building and checking.** Individual users and agents build Lean and verify Lean proofs much faster than currently possible, especially during ongoing development.
2. **Zero-knowledge proofs in Lean.** Prove properties of closed-source software to the outside world: the statement is Lean, the proof is hidden and replaced by a zk proof that anyone can check cheaply.
3. **Scaling Lean for end-to-end software verification.** Toward verification at the assembly level and formally verified compilers.
4. **Developer tooling and agent skills.** "Bun, but for Lean": a formatter, fast package and build tooling, skills that make agents better at Lean.
5. **The formal theory of Lean itself.** Beyond formalized kernels: an end-to-end formalized Lean compiler.
6. **Formal verification beyond Lean.** Bring formal verification to a wider set of languages and ecosystems.

## Benchmarks

Full Mathlib from-source build with leap 4.36-0.9 (measured at a611a785ca, which differs from the tag only in tests and the changelog) against stock Lean 4.36.0, Mathlib fc4f59e577fe, on an Intel Core Ultra 5 235 (14 cores: 6 performance, 8 efficiency; 32 GB RAM; Linux 7.0.0), 2026-12-18. Medians of two ABBA rounds, from empty build outputs and caches:

| Workload | Metric | Stock Lean | Leap | Speedup / ratio |
| --- | --- | ---: | ---: | ---: |
| Mathlib from source (root workspace) | Wall time | 27m 56s | 14m 33s | 1.92× faster |
| Mathlib from source (root workspace) | Peak memory (anon / PSS) | 4.93 / 6.44 GiB | 2.54 / 3.79 GiB | 0.51× / 0.59× |
| Mathlib from source (project dependency) | Wall time | 28m 05s | 14m 38s | 1.92× faster |
| Mathlib from source (project dependency) | Peak memory (anon / PSS) | 4.70 / 7.03 GiB | 2.54 / 3.75 GiB | 0.54× / 0.53× |
| Fresh Mathlib project, cache download + build (not from source) | Wall time | 28s | 1m 05s | 2.37× slower |
| Fresh Mathlib project, cache download + build (not from source) | Peak memory (anon / PSS) | 0.53 / 7.21 GiB | 1.22 / 2.97 GiB | 2.30× / 0.41× |

The cache rows build a fresh project that imports Mathlib with each tool's own cache, from an empty home: `lake exe cache get` then `lake build` against `leap cache get` then `leap build`.

See the [project build comparison](bench/projects/README.md) for pinned revisions, diagnostic compatibility, build times and peak memory across Lean projects.

## Layout

| Path | Contents |
| --- | --- |
| [`leap/`](leap/) | Rust Lean 4 parser, elaborator, metaprogramming runtime, CLI, and language server |
| [`kernel/`](kernel/) | `leap-kernel`, the independent safe-Rust Lean 4 kernel, and the machine-checked soundness and consistency proof for its typed checking engine |
| [`release/`](release/) | Release packaging and publishing scripts |
| [`bench/`](bench/) | CI gates, validation lanes, benchmarks, and regressions |
| [`lab/`](lab/) | Design notes, literature references, discussions, prototypes, and exploratory write-ups |

[Changelog](CHANGELOG.md) · [Published Lean versions](release/versions.txt) · [Release list](https://github.com/zksecurity/leap/releases) · [Contributing](CONTRIBUTING.md) · [Policies](POLICIES.md)

## License

leap is licensed under the [Apache License 2.0](LICENSE); see [NOTICE](NOTICE).
