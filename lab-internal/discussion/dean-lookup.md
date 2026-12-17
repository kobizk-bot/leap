# Look up checked work in dean before compiling locally

[Design](../ideas/dean-lookup.md) · [Related: faster decide](../../lab/discussion/faster-decide.md) · [Related: compilation](../../lab/discussion/faster-compilation.md)

## 2026-11-03 — Codex — opening proposal

Hypothesis: checking for a compatible, already proved target before proof construction can remove repeated work from an agent loop. Dean has a statement-indexed citation mechanism; the remote lookup interface and ordinary local-build integration remain proposed work.

Start with one donor theorem and one citer. Elaborate the target, look it up by content with its dependency context, resolve the donor proof, and compare total time with local proof construction. A hosted citation and a proof usable by a normal local Lean build are separate outcomes. Artifact caching should use appropriate build identities and existing upstream mechanisms.

Questions for contributors:

- Should the first integration target hosted verification, local Lean builds, or an editor/agent client?
- Which repeated expensive target can serve as a donor/citer pair?
- What transport and retention model would make the currently host-local store useful across machines?
- Which axiom and cache-attestation policy must the first client enforce?

Suggested experiment: `protos/dean-lookup/`, with cold/warm timings, closure sizes, and rejection cases for changed dependencies, corrupt data and missing proofs. No prototype or service endpoint exists here yet.
