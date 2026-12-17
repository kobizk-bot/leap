# Look up checked work in dean before compiling locally

## Goals

1 (fast building and checking), 4 (tooling). Status: proposal; existing citation is a starting point, not a claim that a remote build cache already exists. [Discussion](../discussion/dean-lookup.md).

## Sketch

Give an agent or editor a lookup path before it launches an expensive local proof or build. Distinguish the objects being reused:

| Object | Work potentially avoided | Work that remains |
| --- | --- | --- |
| Checked proof of an exact statement | Rediscovering and elaborating that proof; repeated replay under dean's cache policy | Elaborating the requested statement, resolving its dependencies, validating the citation |
| Compatible build artifacts | Compiling unchanged modules and dependencies | Checking build identity, fetching/loading artifacts, building misses |
| Remote elaboration result | Local proof construction on a miss | Remote computation, transport, validation and local integration |

Start with statement lookup, using dean's existing citation mechanism. A proposed client operation takes an elaborated target, universe parameters, dependency content identities, toolchain, and acceptance policy; it returns a miss or a candidate proof reference with provenance. Names or source text may help discovery but cannot establish identity. This operation is a proposed interface, not an existing API.

On a hit, resolve the proof through dean's citation path, then check the requested theorem in its intended environment. Dean's [review guide](https://github.com/zksecurity/dean-monorepo/blob/main/dean/docs/review-guide.md#term-store--a-submission-may-cite-what-another-run-proved) describes matching by type digest, importing the donor closure with collision handling, and checking the substituted proof's type. Its current term store is host-local; remote lookup needs transport, retention and provenance. Admitting cached donor dependencies retains dean's existing trust assumptions. A strict replay mode must check the fetched closure independently.

On a miss or incompatibility, fall back to the normal workflow. Deposit only results that satisfy the store's validation policy. Preserve dean's rule against re-offering assumption-tainted or borrowed proofs as fresh verified deposits. A digest hit by itself is not a proof.

The first client can return a reference consumed by hosted verification. For normal local Lean builds, a citation placeholder alone is insufficient: the build needs a usable theorem declaration and its dependencies. Prototype fetching and importing a proof module, or running dean-aware resolution, before claiming the local compilation problem is solved.

Build artifacts form a separate follow-up experiment. Reuse Lake/Mathlib cache infrastructure first. Key artifacts by the complete build inputs and relevant platform/ABI configuration; a dean statement key cannot identify an `.olean`, native library, or elaboration environment. Tactics, macros, notation, options and plugins affect elaboration even when the final theorem statement is unchanged.

## Builds on

[dean](../refs/dean.md), [content-addressed store](../../lab/ideas/content-addressed-store.md), [Lean build pipeline](../../lab/refs/lean-build-pipeline.md), [faster compilation](../../lab/ideas/faster-compilation.md), [faster decide](../../lab/ideas/faster-decide.md).

## Open questions

| Question | Cheapest experiment |
| --- | --- |
| Do targets recur with exactly compatible dependencies? | Extract statement keys from two pinned related submissions and count overlap, lookup cost, and proof-closure size. |
| Can a lookup save local work? | For one expensive theorem, compare local proof construction, hosted citation, and a fetched proof usable by ordinary local Lean. Count statement elaboration and downloads. |
| Are identity and failure handling correct? | Try same-name/different-definition dependencies, a changed toolchain or universe context, a corrupt blob, a missing closure, and a disallowed axiom. Require rejection or a normal fallback, never silent acceptance. |
| Is remote storage worthwhile? | Transfer one donor closure to a fresh host; measure bytes, cold/warm latency, retention needs, and replay cost. |

First deliverable: one donor/citer example with a local-build story and end-to-end timings, plus explicit misses and rejection cases. Do not broaden into a general remote execution service until this demonstrates saved local work.
