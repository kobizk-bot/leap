# Disable local kernel type checking during iteration

## Goals

1 (fast building and checking), 4 (tooling). Status: [first CLI experiment measured](../protos/skip-local-type-checking/README.md); editor, build isolation and remote checking remain proposed work. [Discussion](../discussion/skip-local-type-checking.md).

## Sketch

Offer an explicit development mode that skips local kernel checking of newly elaborated declarations. Keep parsing, elaboration, unification and tactic execution so agents still get useful feedback and produce candidate proof terms. This removes the final local kernel check; elaboration itself still performs substantial type-related work, and a `decide` tactic may still spend time evaluating a decision procedure.

The [turbo-lean review](../refs/turbo-lean.md) records `debug.skipKernelTC` as an option its verifier refuses. Inspect the pinned Lean implementation before using such an option in a prototype: establish exactly which checks it bypasses and whether the build and editor paths honor it. Treat it as an experimental mechanism rather than a supported user-facing interface.

Two workflows are worth comparing:

- **Defer checking:** iterate locally without kernel checking, then run a fully checked clean build or independent replay at a checkpoint.
- **Offload checking:** send candidate declarations and their dependency closure to a remote checker, potentially backed by dean, while local work continues. Associate each verdict with the exact submitted content, toolchain and policy; an edit invalidates a verdict for the previous content.

Show local success as “elaborated, kernel check pending.” Keep unchecked outputs in a separate build/cache namespace so ordinary builds cannot silently import them as checked artifacts. Stock Lean trusts imported `.olean` files, so merely restoring checking for the final module is insufficient: final validation must rebuild the affected unchecked dependency closure in a clean checked environment or independently replay it. Only fully validated results can enter dean's verified store or satisfy a verification gate.

This is a scheduling and workflow proposal. The expected local saving is bounded by the kernel work actually removed; our [existing sample](../bench/kernel-share.md) suggests modest savings for ordinary files and potentially larger ones for evaluation-heavy declarations. Offloading can improve local responsiveness without reducing total CPU or time to a verified result.

## Builds on

[A custom kernel](custom-kernel.md) is an alternative to postponing validation: evaluate a faster checker locally or remotely, and retain explicit provenance for its results.

[Faster compilation](faster-compilation.md), [faster decide](faster-decide.md), [dean lookup](dean-lookup.md), [Lean build pipeline](../refs/lean-build-pipeline.md), and [turbo-lean](../refs/turbo-lean.md).

## Open questions

| Question | Cheapest experiment |
| --- | --- |
| How much local latency disappears? | Compare normal and skipped checking on the same ordinary and `decide`-heavy edit sequences; include tactic evaluation and import costs. |
| Which checks are actually skipped? | Inspect the pinned option's call sites and exercise build and editor paths with a deliberately malformed generated declaration. Require the independent checker to reject it. |
| Can unchecked outputs contaminate validation? | Build an unchecked dependency, then validate its importer. Verify that the final workflow rebuilds or replays the dependency rather than trusting its `.olean`. |
| Does remote checking keep up? | Submit a sequence of edits and measure queueing, transport, stale-result handling, feedback latency and time to the final checked revision. |

The [first prototype](../protos/skip-local-type-checking/README.md) measures normal versus skipped CLI checking on synthetic workloads. Ordinary theorem latency barely changed; computation-heavy cases improved substantially. It also confirms that `decide +kernel` can accept a false goal when checking is skipped, and a normal importer can trust an unchecked false proof. A normal source recheck rejects the invalid candidate. Deferred/remote workflows and isolation of a real project's build artifacts still need experiments.
