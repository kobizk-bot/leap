# Evaluate a custom kernel for zk verification and fast native checking

## Goals

2 (zk), 1 (fast building and checking), 4 (tooling), 5 (formal theory of Lean). Status: [complete pinned Mathlib native replay measured](../protos/mathlib-kernel/README.md), with real Mathlib SP1 closure probes; whole-Mathlib zk proving remains unestablished. [Discussion](../discussion/custom-kernel.md).

## Sketch

The primary proposal is a custom Lean-compatible kernel or certificate checker optimized for proving its execution in zero knowledge. General-purpose native checking is a related track. The [zk-kernel design](zk-kernel.md) collects the architectural alternatives and existing certificate-size measurements; this proposal defines the comparative evaluation rather than duplicating that design.

### Primary track: zk verification

**Requirement: work for Mathlib.** The target is the full Lean kernel language used by a pinned Mathlib revision, not a restricted theorem language. zkPi remains a historical cost/architecture baseline; extending that implementation is not the default route. Start with an existing Lean-compatible kernel and preserve its semantics while optimizing how its execution is proved. A candidate that omits quotients, indexed inductives, eta conversion or other required features does not meet this requirement.

Acceptance gates, in order:

1. Replay the complete pinned Mathlib environment natively, including its required dependencies, with every declaration accounted for. Unsupported declarations, skips, crashes and resource exhaustion are failures to complete this gate. Also run the expanded invalid-input suite: accepting Mathlib alone does not establish soundness.
2. Execute real Mathlib theorem/module closures in the zk backend and produce actual proofs for representative shards, including expensive reduction and difficult kernel features. Preserve the original statements and allowed axioms.
3. Scale by sharding and binding the dependency graph. Each shard must authenticate the exact dependencies checked by other proofs; aggregate those obligations into a checked environment root. Prove that omitted declarations are outside the requested claim's closure, rather than silently dropping work.

Distinguish two supported claims: checking a new theorem against an explicitly trusted Mathlib base, and proving the entire Mathlib dependency closure in zk. A trusted-base experiment can be useful early, but does not satisfy the latter claim. The existing seven-case probes and SP1 executions satisfy neither full-Mathlib gate, and a zkVM instruction count is not a proof-generation measurement.

Compare an existing kernel running in a zkVM with a checker designed for the proving backend: bounded memory, cheaper term representation, witness-supplied references and reduction choices, and specialized arithmetic where appropriate. An untrusted producer may emit a certificate; the constrained checker must validate every rule and reference needed to establish the claim. Moving work outside the circuit helps only when the circuit can cheaply and soundly verify its result.

Bind the public claim to the exact Lean statement and dependency identities, supported semantics/version, axiom policy, and any trusted base. Proof terms and certificates can remain private. Verify that the proved program or circuit identity is the intended checker. If checking is sharded, dependency obligations must be discharged by other verified proofs or be explicitly part of the trusted base; treating arbitrary dependencies as axioms does not establish the original theorem.

Measure guest cycles or circuit constraints/lookups, witness size, peak prover memory, proof-generation time, verification time, proof size, and setup/recursion costs. Native wall time is a useful baseline but cannot rank zk designs by itself: hash tables, memory access and large-integer operations have backend-dependent costs. Include `decide`-heavy inputs, ordinary declarations and invalid candidates so an optimization cannot win by silently dropping coverage.

A zk proof establishes acceptance by the encoded checker, subject to the proof system's assumptions. Establishing that this acceptance implies Lean validity still requires a soundness argument for the checker and its encoding. A signed operator receipt is a different assurance mechanism and is not the primary meaning of verification here.

### Related track: general-purpose native checking

Instead of simply skipping local kernel checking, evaluate a faster Lean-compatible kernel for the proof terms produced during iteration. Start by adapting an existing checker from the [Kernel Arena reference](../refs/lean-kernel-arena.md), including the team's rust-opus checker, before building another implementation. Measure ordinary and computation-heavy declarations separately: whole-library speedups do not establish faster `decide` reduction.

There are two distinct integrations:

- **External replay:** elaborate locally with stock kernel checking disabled, export candidate declarations, and check them with a custom kernel locally or remotely. Include export, dependency loading and communication in the timing. An unchecked candidate must enter a verified cache only after the checker accepts its entire required closure or resolves dependencies against an explicitly trusted base.
- **In-process replacement:** route declaration admission to a custom kernel while retaining Lean's elaborator. This could preserve synchronous feedback for tactics such as `decide +kernel`, but requires a compatible admission interface, environment updates and error propagation. An external replay worker alone does not restore those tactic semantics.

Begin with external replay as the cheapest feasibility experiment. The [skipped-checking prototype](../protos/skip-local-type-checking/README.md) supplies valid computation fixtures and invalid candidates. In particular, skipped `decide +kernel` can produce an apparent proof of `1 = 2`; a replacement checker must reject it. Report local elaboration, export, checker startup/loading, checking and time to a verified result. Count a trusted base consistently in both baselines.

### Optional signed results for native checking

A proposed signed receipt binds the exact declaration/closure digest, statement identity, Lean semantics/toolchain version, checker implementation/build digest, relevant options, allowed axioms, trusted-base identity, and verdict. A dean consumer must explicitly allow that checker and policy. Preserve stock-kernel and custom-kernel provenance separately; neither a shared statement key nor a signature makes their assurance interchangeable.

The signature attests that a particular operator says a particular checker accepted these inputs. It does not establish the checker's soundness or prove that the operator ran the claimed binary. Hardware execution attestation or a proof of checking would be separate extensions. Initially keep custom-checker receipts experimental and compare against stock Lean before permitting them to authorize cache admissions.

The [coverage follow-up](../protos/custom-kernel/coverage/README.md) exposes concrete boundaries in original zkPi: quotient/eta failures and a recursive proof whose generated certificate fails simulation. A proposed checker must pass certificate validation, not merely native type inference or witness generation. A large compiled indexed example remains unproved under the experiment's configured budget.

The [full Mathlib baseline](../protos/mathlib-kernel/README.md) now demonstrates native coverage of the complete pinned safe environment with con-ron, plus rejection of 132 available negative fixtures. A faster kernel accepts that environment after metadata adaptation but disagrees with stock Lean on 13 rejected inputs, so it is not yet eligible as the zk verifier. Real Mathlib guest probes also expose a toolchain-identity mismatch; matching guest and corpus versions is the next prerequisite.

## Builds on

[Lean Kernel Arena and our checkers](../refs/lean-kernel-arena.md), [checking without a small kernel](beyond-the-kernel.md), [disable local kernel checking](skip-local-type-checking.md), [faster decide](faster-decide.md), [dean lookup](dean-lookup.md), and [zk kernel checking](zk-kernel.md).

## Open questions

| Question | Cheapest experiment |
| --- | --- |
| Does the baseline actually handle Mathlib? | Pin a toolchain and complete Mathlib export; replay every declaration and dependencies, report acceptance/skip/failure counts, and run the expanded must-reject corpus before selecting the kernel. |
| Which checker design is cheapest to prove? | On the same small export, compare a stock checker guest with a certificate-checking guest in one pinned zk backend; collect execution traces before attempting a full proof. |
| Does a smaller trace give a practical proof? | Prove one representative shard end to end, recording witness generation, prover memory/time, verifier time and public-input bindings. Test a changed statement and a malformed certificate. |
| Does sharding preserve the theorem's dependencies? | Check a two-shard example where the second depends on the first; require the aggregate to bind the exact dependency claim and reject an unmatched dependency. |
| Does a candidate checker accelerate this particular computation? | Replay the existing valid `decide` fixtures through stock Lean and one pinned custom checker; compare single-threaded and matched parallel runs, including end-to-end overhead. |
| Is its accepted language compatible? | Run the shared must-accept/must-reject corpus plus the false `decide +kernel` and malformed-declaration probes. Classify unsupported features, crashes, timeouts and semantic disagreements separately. Passing a finite corpus is evidence, not a soundness proof. |
| Does warm replay help the edit loop? | Compare a cold process with a worker holding a pinned base; invalidate dependencies by content after an edit and measure the full path to the current revision's verdict. |
| Can dean consume the verdict without losing provenance? | Prototype receipt generation and verification; require changed input, checker build, base, policy or signature to invalidate reuse. |
| Is in-process replacement worth engineering? | After external replay measurements, trace the admission calls made by `decide +kernel` and specify the smallest adapter that returns synchronous success or failure. |

First deliverable: `protos/custom-kernel/` comparing baseline kernel execution with a zk-oriented checker on one pinned backend and shared inputs, starting with trace costs and then one actual proof. Record coverage, acceptance disagreements and end-to-end proving costs. Native comparisons can proceed alongside this. No checker implementation, receipt format or production trust policy is selected by this proposal.
