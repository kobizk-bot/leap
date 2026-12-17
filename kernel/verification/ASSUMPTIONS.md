# When does the kernel soundness argument apply to Leap?

**The proof is in progress. This page makes no claim that a released Leap executable is verified.** There are two questions to answer independently. Does the formal proof establish the result for every execution allowed by its model? Does the program we ship actually run within that model?

## What a successful check means

The [session theorem](refinement/layered/Layered/Theorem.lean) concerns a history of calls and answers. For each kernel state (called an *input* in the code) at each point in that history, its [conclusion](refinement/src/LeapRefinement/Statement/Soundness.lean) gives a well-formed environment for the declarations whose checks have settled (each passed its check and has not been rolled back). It justifies successful inspections and [positive query results](refinement/src/LeapRefinement/Statement/AnswerHolds.lean) under their stated conditions. For example, a positive equality result can justify equality, but a negative answer or refusal does not establish that equality is impossible.

The consistency guarantee applies to sets of declarations closed under the theorem’s dependency rules. Include the required built-ins even when a declaration does not mention them. The only permitted safe axioms are `propext`, `Classical.choice` and `Quot.sound` at their specified types.

A build may continue after a proof is rejected. [Recovery](../../leap/src/kernel/worker.rs) can discard the body and install a named axiom instead, and a downstream theorem may then depend on that axiom. Suppressing a kernel refusal’s diagnostic so it is not logged still fails the source build, and Leap publishes no artifact from that failed attempt. Lean code can still let a module build by catching a refusal exception or by clearing the error after it has been logged, as `#guard_msgs` does when it expects the error. If recovery keeps a refused declaration in the environment, it is exported as a replacement axiom. Check any theorem’s dependencies with `#print axioms` in the environment you intend to use. A successful build alone cannot tell you whether the original proof was accepted. In the [recovery example](../../leap/tests/fixtures/caught_kernel_refusal_use.lean), `kernelProbeBad` depends on an axiom of its own name, while `flippedRetried` has no axiom dependencies. See [what Leap’s kernel guarantee covers](../../lab/ideas/kernel-soundness/production-applicability.md#6-what-each-result-means) for the build-reporting paths and the [release notes](../../CHANGELOG.md) for how the recovery budget can differ from stock Lean.

The [multi-process theorem](refinement/layered/Layered/Stateful/DagSim.lean) also relates imports and snapshots to their producers. It requires a consistent account of which process supplied which data. Its conclusion allows a specific alternative to soundness, namely two distinct module sections written by the processes with the same BLAKE3 digest. Applying the soundness conclusion requires ruling out that collision across all distinct sections emitted by successful module commits in the family of processes, including sections nobody imports.

## What to trust and what to check

| Condition | Evidence you can inspect | Limit of that evidence |
| --- | --- | --- |
| The kernel in the executable is the one modeled in Lean. | [Extraction recipe](aeneas/REPRODUCE.md) (translating the Rust kernel into Lean), [pinned inputs and tool versions](refinement/generated/Kernel/Generated.stamp), [image check](audit/check-image.py), and the release’s binary digests. | A source match cannot establish that the compiler or extraction tools preserve semantics. A binary digest identifies a file without establishing how it behaves. |
| The logical foundations and modeled library operations behave as specified. | [Base assumptions](../../lab/ideas/kernel-soundness/stateful-layer-premises.md) list the Lean axioms, the additional large-cardinal assumption for consistency, and the laws used for Rust libraries. [Host rules](refinement/src/LeapRefinement/Host/WellBehaved.lean) specify memory, synchronization, threads, and files. | These are assumptions about the proof system and the environment. Checking the kernel against the rules does not verify the compiler, the operating system, or the libraries. |
| The client uses the right input and respects ownership. | [Caller rules](refinement/src/LeapRefinement/Statement/Host.lean), [worker requests](../../leap/src/kernel/worker.rs), and [checker dispatch tests](../src/parse/checkers.rs). | Each path must respect borrowing, pair calls with their exits, and retire an input after an unwind. A count of shared pointers cannot show that the last owner outlives every reader. |
| Imported data comes from the intended producer and stays intact. | [Snapshot writer and backing](../src/snapshot.rs), [checkpoint validation](../../leap/src/build/checkpoint.rs), and [multi-process rules](refinement/layered/Layered/Stateful/DagHost.lean). | A successful rename cannot rule out interference with the staging file (the temporary file written before publication). Mapped bytes must remain stable while in use. Authorization to load an existing file alone does not establish who produced it. |
| Every way to reach or influence the kernel has been accounted for. | [Compiler inventory and replay instructions](consumer-inventory/README.md), [native adapters](../../leap/lean-rt/src/native/abi.rs), [foreign calls](../../leap/lean-rt/src/capi.rs), and [process startup](../../leap/src/kernel/worker.rs). | Direct call lists miss possible callbacks, loaded code, and communication between processes. A possible target is not necessarily the actual target. Each relevant command, worker, and subprocess needs its own assessment. |

## How to check a particular build

From a Git checkout with the stamped source revision available, run the following against the revision under review.

```sh
python3 -I kernel/verification/audit/check-image.py HEAD
```

This checks the source tree, extraction recipe, generated files, and kernel interface fingerprint against the statement. To check the proof itself, follow the [build and audit instructions](README.md#checking-the-refinement-exports) and inspect the [proof plan](../../lab/ideas/kernel-soundness/stateful-layer-plan.md) for open dependencies of both results. Lean can build a theorem that depends on an admitted step (`sorry`).

For a distributed executable, start with the record for **that exact release**. For example, the [v0.1.5 record](consumer-inventory/releases/v0.1.5/release.json) identifies the source, compiler and executable digests. Its [CLI](consumer-inventory/releases/v0.1.5/cli.json) and [elaborator and worker](consumer-inventory/releases/v0.1.5/elaborator-worker.json) inventories describe the compiled operations. Both files mark coverage as `unestablished`. They apply only to that build. Follow the [inventory checks](consumer-inventory/README.md) to compare the archive and binaries with the record.

A release assessment should identify the exact distribution, inventory and proof revisions. For each process, link the evidence for its entry points, callbacks, request handling, resource lifetimes and error paths. Mark unresolved paths explicitly. If a matching record or an argument is missing, coverage remains unestablished. A successful audit of the kernel worker alone leaves the client and other processes open.

See the [elaborator guide](../../leap/KERNEL-CALLERS.md) for concrete change scenarios and [the full account of the call boundary](../../lab/ideas/kernel-soundness/stateful-layer-m6.md#1-call-alphabet-and-release-coverage) for the proof obligations.
