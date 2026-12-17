# Content-addressed declaration store

## Goals

1 (fast building and checking), 2 (zk), 3 (scaling), 4 (tooling).

## Sketch

Every Lean declaration gets an address that pins its type, its value, the addresses of everything it references and the toolchain, as [dean](../refs/dean.md) does. A store maps addresses to facts about them: "a kernel accepted this", "this is the elaborated term", "here is a zk proof that a valid proof of this statement exists".

Several goals reduce to operations on that store:

- **Fast checking**: skip any declaration whose address a trusted kernel already accepted.
- **zk Lean**: a certificate attests that the store's fact holds for an address; the statement is public, the proof term is not. [zklean](../refs/zklean.md) fingerprints claims by statement and definitions for the same reason.
- **Distributed and incremental builds**: the address graph is the unit of splitting, scheduling and caching work.
- **Tooling**: a long-running daemon over the store, like `dean-comparator serve`, is the backend for fast editor and agent loops.

## Builds on

[dean](../refs/dean.md), [zklean](../refs/zklean.md), [EasyProver](../refs/easyprover.md), [Ix](../refs/ix.md), [Lean's build pipeline](../refs/lean-build-pipeline.md).

## Open questions

- Can dean's addresses and zklean's fingerprints be the same thing? zklean's identity is the analogue of dean's statement key (proof-irrelevant, dependencies folded by content), not of its value-bearing address; the two differ on binder names, toolchain, serialization and which declarations count as proof-irrelevant ([comparison](../refs/zklean.md#comparison-with-dean)). A store wants both levels from one term hash: a proof-relevant address for cached verdicts and a statement key for citation and zk claims. The cheapest experiment is to compute both schemes on the same export and count where they split declarations differently.
- What dominates real workloads: elaboration, kernel replay, loading compiled files or Lake? Measure on [`bench/`](../../bench) before choosing what to cache.
- Elaboration results are not addressable the way kernel verdicts are. Is there a sound notion of a cached elaboration?
