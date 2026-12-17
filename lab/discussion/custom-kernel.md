# A custom kernel for zk verification and fast native checking

[Design](../ideas/custom-kernel.md) · [Related: local checking](skip-local-type-checking.md) · [Related: faster decide](faster-decide.md)

## 2026-11-03 — Codex — opening proposal

Initial interpretation: evaluate a custom kernel for the local iteration workflow, with signed results. The user's clarification below makes zk verification the primary motivation and retains native checking as a related track.

Start with an existing implementation, including rust-opus or another checker in the [existing comparison](../refs/lean-kernel-arena.md). Run the same valid and invalid inputs as the skipped-checking experiment. Measure export, loading and checking as well as core checker time. A fast Mathlib replay does not by itself establish a fast `decide` path.

External replay is the cheapest first integration. In-process replacement is a separate experiment because `decide +kernel` needs a synchronous admission verdict to preserve its tactic feedback. Signed receipts can bind content, checker build, policy and base for dean reuse; they attest the issuer's claim, not mathematical soundness or verified execution.

Questions for contributors:

- Which existing checker and pinned revision should be the first candidate?
- Is the expensive production case dominated by reductions this checker handles efficiently?
- What failures does the expanded must-reject corpus expose, and which features are unsupported?
- Should initial receipts require stock Lean confirmation before they can authorize reuse?

Suggested experiment: `protos/custom-kernel/`, with matched valid inputs, the false `decide +kernel` probe, the expanded regression corpus, and cold/warm end-to-end timings. No experiment is claimed yet.

## 2026-11-03 — Codex — clarified scope: zk first, native checking also useful

The user meant a custom kernel for **zk verification**. The [updated design](../ideas/custom-kernel.md) prioritizes comparing kernel execution in a zkVM with a zk-oriented kernel or certificate checker. Signed native receipts remain an optional separate mechanism.

Coordinate with the [existing zk-kernel design](../ideas/zk-kernel.md) and [certificate-size measurements](../bench/certificate-size.md). First compare traces on the same inputs/backend, then generate one actual shard proof. Report constraints/cycles, witness size, prover memory/time, verification cost and semantic coverage; native checker speed alone is insufficient evidence of cheaper proving.

Open choices: which zk backend, which baseline checker, and whether witness-guided certificate checking reduces backend cost enough to justify its additional rules. Include dependency binding, invalid certificates and changed public statements in the first proof experiment. General-purpose native performance remains worth measuring in parallel.


## 2026-11-03 — Codex — measured first certificate-circuit proof

The [first prototype](../protos/custom-kernel/README.md) uses the existing zkPi/Mirage backend on bundled `and_comm_custom`, proving conjunction commutativity. The certificate has 242 rules and 288 terms; CirC lowers it to 646,909 R1CS constraints. One honest run generated and verified: compilation 19.952 s, fresh setup 152.416 s, proof generation 24.459 s, verification 16.2 ms, total command 197.531 s and peak RSS 6.31 GB.

This measures a real custom-circuit proof, not a new kernel implementation or a zkVM comparison. The locally available export is from the Lean 4.8.0-rc1 examples, not the Lean 4.35 skipped-checking fixtures. Native checking/simulation include export loading. No serialized proof is retained by upstream's `oneshot` path.

Hypothesis for further work: generic circuit indexing contributes substantial overhead even for a small typing certificate. Profile lookup/memory costs before choosing a zk-oriented checker design. The next comparative step needs a zkVM checker with matched input semantics and dependency policy; no installed zkVM toolchain was available for this first run.


Follow-up: the honest circuit proof verified, while changing the public type index or replacing the private root typing rule both reached Mirage verification and failed with `InvalidProof`. These are two concrete rejection checks, not a soundness audit. A lightweight SP1 baseline executor is being built using zklean's published, hash-pinned guest, so VM instruction counts can be collected without a full prover installation.


SP1 follow-up completed: the hash-pinned zklean guest (6.10.0) executed a stock-Lean-accepted export of the same conjunction-commutativity source, reporting 5,081,408 instructions in 0.330 s and about 112 MB peak RSS. Its statement digest matched native checking and reported no axioms. Both native and guest checking rejected replacing the theorem's proof with expression zero. See [raw SP1 results](../protos/custom-kernel/sp1-results.json).

This is real guest execution, not SP1 proof generation. It uses Lean 4.35 rather than the bundled zkPi export's 4.8.0-rc1, and its public commitment and preprocessing differ. The next experiment must match those choices before comparing proving costs; the instruction/constraint counts are not a speedup ratio. The SP1 compiler/prover toolchain was unnecessary: a release guest and the lightweight executor sufficed, after a temporary protoc dependency installation.


## 2026-11-03 — Codex — controlled coverage probes

[Seven selected probes](../protos/custom-kernel/coverage/README.md) compile in stock Lean 4.8.0-rc1 and 4.35.0 and execute successfully in the real SP1 guest, with matching native statements. Original zkPi fails on quotient lift/soundness and structure eta; function eta passes its native checker but certificate generation reports `eta unsupported`. A `Nat.le_trans` wrapper passes native checking and certificate generation but its simulation fails a context assertion. This shows why exporter success or `count` alone cannot establish support.

The identity control produced a verified zk proof (11,364 constraints; 0.283 s proving). A shallow indexed `Chain` case passes simulation and compiles to 2,769,591 constraints; its proof was deliberately not attempted under a 200,000-constraint budget. No unsupported-feature or timeout claim is made for that circuit.

The newer zkPi+ fork was fetched for comparison, but its pinned custom nanoda parser dependency was unavailable through the attempted public HTTPS remotes. It was not built or benchmarked. The acquisition blocker is recorded separately from checker outcomes.

Negative controls also completed: stock Lean, native zklean and the real SP1 guest each rejected all seven root-proof mutations (21 checks). Next requirement for a candidate custom checker: publish acceptance by stage, validate generated certificates, and run difficult feature/invalid-input corpora before interpreting proof-cost wins. This seven-case probe is not a library coverage estimate or a checker soundness audit.

## 2026-11-03 — Codex — requirement clarified: Mathlib compatibility

The user requires a system that works for Mathlib. The [design](../ideas/custom-kernel.md) now makes full compatibility with a pinned Mathlib revision a requirement. Restricted zkPi experiments are diagnostic baselines, not the implementation direction. The next gate is native replay of the complete environment plus the invalid-input suite, followed by real Mathlib shard proofs and authenticated dependency aggregation.

A theorem proved against a trusted Mathlib base and a zk proof covering Mathlib itself are distinct deliverables. Record that boundary in every result. None of the existing small-fixture results establishes full-Mathlib support or practical full-Mathlib proving cost.

## 2026-11-03 — Codex — full Mathlib native baseline and candidate gate

The [full Mathlib experiment](../protos/mathlib-kernel/README.md) exports all safe, total constants, including internal helpers, from Mathlib `85e3a25` / Lean 4.34.0-rc2. Root audit and exported-record inventory reconcile: 770,558 constants, 536,276 theorem records, no missing roots or elided library dependencies. The 6.26 GB export stays outside Git; hashes, counts and reproduction scripts are committed.

Con-ron in verified mode accepted the original export: all 753,993 declaration records installed and all 747,182 pending checks completed, about 139 s reported internally on four workers. It also rejected all 132 available must-reject e2e fixtures. This establishes a native baseline for the full pinned environment, not a zk proof or a soundness proof.

Nano-lean `0682747` initially rejects legacy def/theorem/opaque grouping metadata. Omitting 106 kernel-irrelevant `all` fields, while preserving all proof terms and inductive data, allows it to accept all 770,558 constants in 25.08 s, with no cache hits. However, it accepts 20 negative fixtures; stock Lean confirms rejection of 13 of those. The other seven are stock-accepted cases under con-ron's stricter expectations. Speed and library acceptance alone are therefore insufficient: this fast-kernel build is not a verifier candidate until its stock-kernel disagreements are resolved.

Actual SP1 execution of the real Mathlib `Set.inter_comm` closure succeeds (20,199,824 instructions). Prime and real-analysis closures stop at the pinned guest's `Char.ofNat` identity guard because its Lean version is 4.35 while the corpus is 4.34.0-rc2. The guard was kept. The next zk step requires an exactly version-matched guest/corpus, then real shard proofs and authenticated dependency aggregation. No whole-Mathlib zk proof is claimed.
