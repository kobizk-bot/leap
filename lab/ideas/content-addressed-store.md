# Content-addressed declaration store

## Goals

1 (fast building and checking), 2 (zk), 3 (scaling), 4 (tooling).

## Sketch

Every Lean declaration gets an address that pins its type, its value, the addresses of everything it references and the toolchain, as dean does. A store maps addresses to facts about them: "a kernel accepted this", "this is the elaborated term", "here is a zk proof that a valid proof of this statement exists".

Several goals reduce to operations on that store:

- **Fast checking**: skip any declaration whose address a trusted kernel already accepted.
- **zk Lean**: a certificate attests that the store's fact holds for an address; the statement is public, the proof term is not. [zklean](../refs/zklean.md) fingerprints claims by statement and definitions for the same reason.
- **Distributed and incremental builds**: the address graph is the unit of splitting, scheduling and caching work.
- **Tooling**: a long-running daemon over the store, like `dean-comparator serve`, is the backend for fast editor and agent loops.

## Builds on

dean, [zklean](../refs/zklean.md), [EasyProver](../refs/easyprover.md), [Ix](../refs/ix.md), [Lean's build pipeline](../refs/lean-build-pipeline.md).

## Open questions

- What dominates real workloads: elaboration, kernel replay, loading compiled files or Lake? Measure on [`bench/`](../../bench) before choosing what to cache.
- Elaboration results are not addressable the way kernel verdicts are. Is there a sound notion of a cached elaboration?
