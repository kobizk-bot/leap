# zk proofs of kernel checking

## Goals

2 (zk), 1 (fast checking).

## Sketch

Prove "a Lean kernel accepted this environment, and these claims with these statement keys are theorems in it" with a succinct proof, revealing statements but not proofs. Three routes exist:

- **A general zkVM running a native checker**: [zklean](../refs/zklean.md) runs nanoda in SP1. Full coverage of what the checker accepts, but proving a check that takes 40 ms natively takes 5 to 20 minutes and about 20 GB.
- **A dedicated zkDSL for a dedicated checker**: [Ix](../refs/ix.md) compiles Lean to content-addressed ixon and type-checks it in an IxVM written in its Aiur zkDSL, sharding environments (Init in 21 shards, Mathlib planned in about 239).
- **A custom circuit for typing derivations**: [zkPi](../refs/zkpi.md) checks prover-supplied inference trees, covering a subset of Lean.

Two facts shape the design. First, prover cost tracks the checker's work, and checkers differ by an order of magnitude in instructions for the same input (on Lean's `Std`, nano-lean 53 G against the official kernel's 631 G, see the [Kernel Arena](../refs/lean-kernel-arena.md)), so native instruction count is a useful starting signal for guest selection. Actual zkVM cycles, instruction mix and memory costs must still be measured: native speed alone does not identify the cheapest guest, and hash-consing tables of 5 to 10 GB on Mathlib may be difficult to fit. Second, checking composes along the declaration graph: a shard can take its dependencies' statements as axioms, exactly as zklean takes Init's and dean's attested bases do, so per-shard proofs keyed by declaration address can be cached and aggregated recursively, and only changed declarations get re-proved. That is the [content-addressed store](content-addressed-store.md) with zk proofs as one of its facts.

Third, a SNARK makes nondeterminism nearly free, so the guest should check a certificate, not run a kernel. The [Metamath Zero](../refs/metamath-zero.md) trade, larger proofs for near-free checking, is a good one in zk: the certificate is a private witness, an untrusted native tool produces it with unbounded search (lazy delta unfolding, failed defeq attempts, cache lookups), and the circuit pays only for a linear check of the successful derivation, streamed without the hash-consing tables. Prover cost then tracks certificate size rather than kernel work. Measured on rust-opus, failed search is at most 2% of a fast kernel's judgments, so the gain comes from the per-judgment overhead of hashing, memo tables and environment pruning (about 1,100 to 1,350 native instructions per judgment), which a certificate replaces by witness-supplied indices checked with memory checking or lookups ([certificate size](../bench/certificate-size.md)). Three caveats. The trade loses where the derivation itself is large: kernel computation such as `decide`, big `rfl` reductions and GMP-accelerated `Nat` literals, so certificates should record choices and let the checker replay deterministic reduction, with bignum arithmetic as a precompile. The certificate must be in Lean's own type theory: encoding Lean into MM0 would make that encoding and the statement translation trusted. And coverage is the hard part, as zkPi's 14% of Mathlib shows: inductives, recursors, quotients, literals, structure eta and proof irrelevance all need certificate rules. The payoff extends beyond zk: a certificate checker is far smaller than a kernel, so it is the natural target for a soundness proof (goal 5), and the same certificates give fast native re-checking (goal 1).

Not public: Attestable (Shahar Papini and Shahar Samocha, previously StarkWare) reportedly has an efficient proof of Lean kernel execution, per Kobi on zkSecurity's Slack.

## Builds on

[zklean](../refs/zklean.md), [Ix](../refs/ix.md), [zkPi](../refs/zkpi.md), [con-leche](../refs/con-leche.md), [Metamath Zero](../refs/metamath-zero.md), [dean](../refs/dean.md), [Lean Kernel Arena](../refs/lean-kernel-arena.md).

## Open questions

The [custom-kernel evaluation](custom-kernel.md) proposes a shared-input comparison of zkVM kernel execution and a zk-oriented certificate checker, followed by an actual shard proof. Native checking is a related track, with separate performance criteria.

- What does a checker cost per native instruction inside a zkVM? Run zklean's guest in SP1's executor (no proving) on its bundled exports and compare cycle counts with native instruction counts.
- How small can shards get before the repeated statements of their dependencies dominate? Count, for Mathlib, the statement closure of each module against the module's own size.
- Can a fast checker be specialized for proving: fewer hash tables, bounded memory, deterministic scheduling? The langbench Rust checker is a candidate starting point.
- What is Attestable's approach and cost? Ask Kobi for the source.
- What does a certificate checker cost per node inside a zkVM or a custom circuit? A Mathlib certificate has about 770 M nodes and 500 M references; at about 1,100 native instructions per node for rust-opus, the per-node cost decides the gain over running a checker.
