# dean

## What it is

Content-addressed caching for Lean kernel checking, by Kobi at zkSecurity. Lives in [zksecurity/dean-monorepo](https://github.com/zksecurity/dean-monorepo) alongside its comparator and lean4export forks, and runs in production inside [zksecurity/lean-verifier](https://github.com/zksecurity/lean-verifier) for the Proximity Prize.

- `dean/`: addressing, attested bases, incremental bases, the declaration cache, parallel replay, the `dean` CLI.
- `comparator/`: [leanprover/comparator](https://github.com/leanprover/comparator) as a library driver with a two-hook record.
- `dean-comparator/`: dean's features as comparator hooks: attested base, declaration cache, statement keys, content-keyed citation, a persistent `serve` mode, a differential soundness fuzzer.
- `lean4export/`: a fork of [leanprover/lean4export](https://github.com/leanprover/lean4export) with delta export, per-root export and export from a held constant map.

An address covers a declaration's type and value, the addresses of every constant it references transitively, and the toolchain. Things the kernel ignores (binder names, `mdata`, universe parameter names) are folded in anyway, so an address is finer than the equivalence it stands for: misses, never false hits. A theorem can also be keyed by its statement, so it is admitted on any verified proof of the same statement.

## Claims

From the dean README and `dean/docs/benchmark.md`:

- The median production submission re-checks 93% of the same declarations; caching cut one real run from 5434 s to 2876 s, and 33x with a preserved build tree.
- The attested base for the Proximity Prize leaves 41 of 593,057 declarations for the kernel.
- Citation on the playground box: a donor run of 1m51s deposits 15 statements, a citing run resolves one in 55 s, and a citation nothing proves is refused.
- Elaboration is untouched; workloads range from build-heavy to kernel-heavy.

## Relevance

Goal 1 directly, and the base of the [content-addressed store](../ideas/content-addressed-store.md). Also the most complete threat model for what a verifier may skip: `dean/docs/review-guide.md` and `dean/docs/architecture-review-guide.md`.
