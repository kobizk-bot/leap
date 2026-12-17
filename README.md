# leap

Leap is a Lean 4 toolchain written from scratch in Rust, with its own independent type-checking kernel ([`leap-kernel`](kernel/)). It runs directly on existing Lean 4 projects without changing `lean-toolchain` or replacing your Lean installation.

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

Full Mathlib from-source build (Lean 4.36.0, Mathlib v4.36.0, 8 cores on an AMD EPYC family 26 model 68 / 96 MiB L3 Linux VM, kernel 7.0.0-44):

| Workload | Metric | Stock Lean | Leap | Speedup / ratio |
| --- | --- | ---: | ---: | ---: |
| Mathlib from source (root workspace) | Wall time | 50m 52s | 20m 39s | 2.46× faster |
| Mathlib from source (root workspace) | Peak memory (anon / PSS) | 3.55 / 5.20 GiB | 3.31 / 4.51 GiB | 0.93× / 0.87× |
| Mathlib from source (project dependency) | Wall time | 46m 55s | 20m 20s | 2.31× faster |
| Mathlib from source (project dependency) | Peak memory (anon / PSS) | 3.26 / 7.35 GiB | 3.28 / 4.57 GiB | 1.01× / 0.62× |

See the [project build comparison](bench/projects/README.md) for pinned revisions, diagnostic compatibility, build times and peak memory across Lean projects.

## Layout

| Path | Contents |
| --- | --- |
| [`leap/`](leap/) | Rust Lean 4 parser, elaborator, metaprogramming runtime, CLI, and language server |
| [`kernel/`](kernel/) | `leap-kernel`, the independent Rust Lean 4 kernel, and its Lean soundness verification |
| [`release/`](release/) | Release packaging and publishing scripts |
| [`bench/`](bench/) | CI gates, validation lanes, benchmarks, and regressions |
| [`lab/`](lab/) | Design notes, literature references, discussions, prototypes, and exploratory write-ups |

[Changelog](CHANGELOG.md) · [Published Lean versions](release/versions.txt) · [Release list](https://github.com/zksecurity/leap/releases) · [Contributing](CONTRIBUTING.md)

## License

leap is licensed under the [Apache License 2.0](LICENSE); see [NOTICE](NOTICE).
