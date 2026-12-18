# leap

Leap is a **fast, experimental Lean 4 toolchain** written from scratch in Rust. It runs directly on existing Lean 4 projects as a drop-in `lake` replacement, without changing `lean-toolchain` or replacing your Lean installation.

Leap's own Lean kernel, [`leap-kernel`](kernel/), has a [machine-checked proof of soundness and consistency](kernel/verification/README.md) and is >50x faster than the official kernel on the [Lean Kernel Arena](https://arena.lean-lang.org/). At the time of writing it's by far the fastest formally verified checker.

Leap currently supports Lean **4.35** and **4.36**, with 4.37 coming soon. It successfully builds most major Lean projects, see the [project matrix](https://github.com/zksecurity/leap/blob/main/bench/projects/README.md) for known compatibility results.

## Usage

> For detailed usage, see our [`SKILL.md`](.agents/skills/leap/SKILL.md).

Install Leap, and use it with the same commands as `lake` in any Lean project:

```sh
curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh
```

```sh
leap build
```

For Mathlib projects, run `leap cache get` to fetch Leap's prebuilt dependency cache.

Leap also has its own LSP that is compatible with the popular Lean4 VS code extension.

## Goals

1. **Fast building and checking.** Individual users and agents build Lean and verify Lean proofs much faster than currently possible, especially during ongoing development.
2. **Zero-knowledge proofs in Lean.** Prove properties of closed-source software to the outside world: the statement is Lean, the proof is hidden and replaced by a zk proof that anyone can check cheaply.
3. **Scaling Lean for end-to-end software verification.** Toward verification at the assembly level and formally verified compilers.
4. **Developer tooling and agent skills.** "Bun, but for Lean": a formatter, fast package and build tooling, skills that make agents better at Lean.
5. **The formal theory of Lean itself.** Beyond formalized kernels: an end-to-end formalized Lean compiler.
6. **Formal verification beyond Lean.** Bring formal verification to a wider set of languages and ecosystems.

## Benchmarks

leap 4.36-0.9 against stock Lean 4.36.0 on Mathlib, on a 14-core Intel Core Ultra 5 235. Ratio above 1 means leap is better.

| Time | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source | 27m 56s | 14m 33s | 1.92× |
| New project importing Mathlib, cache download + build | 28s | 1m 05s | 0.43× |

| Peak memory | Stock Lean | leap | Ratio |
| --- | ---: | ---: | ---: |
| Mathlib from source | 4.9 GiB | 2.5 GiB | 1.94× |
| New project importing Mathlib, cache download + build | 0.5 GiB | 1.2 GiB | 0.43× |

[Mathlib benchmarks](bench/mathlib.md) has the method and full figures, and the [project build comparison](bench/projects/README.md) covers other Lean projects.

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
