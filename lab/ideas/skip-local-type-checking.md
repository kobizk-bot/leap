# Disable local kernel type checking during iteration

## Goals

1 (fast building and checking), 4 (tooling).

## Sketch

Offer an explicit development mode that skips local kernel checking of newly elaborated declarations. Keep parsing, elaboration, unification and tactic execution so agents still get useful feedback and produce candidate proof terms. This removes the final local kernel check; elaboration itself still performs substantial type-related work, and a `decide` tactic may still spend time evaluating a decision procedure.

The [turbo-lean review](../refs/turbo-lean.md) records `debug.skipKernelTC` as an option its verifier refuses. Inspect the pinned Lean implementation before using such an option in a prototype: establish exactly which checks it bypasses and whether the build and editor paths honor it. Treat it as an experimental mechanism rather than a supported user-facing interface.

Two workflows are worth comparing:

- **Defer checking:** iterate locally without kernel checking, then run a fully checked clean build or independent replay at a checkpoint.
- **Offload checking:** send candidate declarations and their dependency closure to a remote checker, potentially backed by dean, while local work continues. Associate each verdict with the exact submitted content, toolchain and policy; an edit invalidates a verdict for the previous content.

Show local success as “elaborated, kernel check pending.” Keep unchecked outputs in a separate build/cache namespace so ordinary builds cannot silently import them as checked artifacts. Stock Lean trusts imported `.olean` files, so merely restoring checking for the final module is insufficient: final validation must rebuild the affected unchecked dependency closure in a clean checked environment or independently replay it. Only fully validated results can enter a store of verified results or satisfy a verification gate.

This is a scheduling and workflow proposal. The expected local saving is bounded by the kernel work actually removed; the kernel's share of ordinary files suggests modest savings there and potentially larger ones for evaluation-heavy declarations. Offloading can improve local responsiveness without reducing total CPU or time to a verified result.

## Builds on

[A custom kernel](custom-kernel.md) is an alternative to postponing validation: evaluate a faster checker locally or remotely, and retain explicit provenance for its results.

[Faster compilation](faster-compilation.md), [faster decide](faster-decide.md), [Lean build pipeline](../refs/lean-build-pipeline.md), and [turbo-lean](../refs/turbo-lean.md).

## Open questions

| Question | Cheapest experiment |
| --- | --- |
| How much local latency disappears? | Compare normal and skipped checking on the same ordinary and `decide`-heavy edit sequences; include tactic evaluation and import costs. |
| Which checks are actually skipped? | Inspect the pinned option's call sites and exercise build and editor paths with a deliberately malformed generated declaration. Require the independent checker to reject it. |
| Can unchecked outputs contaminate validation? | Build an unchecked dependency, then validate its importer. Verify that the final workflow rebuilds or replays the dependency rather than trusting its `.olean`. |
| Does remote checking keep up? | Submit a sequence of edits and measure queueing, transport, stale-result handling, feedback latency and time to the final checked revision. |

With checking skipped, `decide +kernel` can accept a false goal, and a normal importer then trusts the unchecked false proof; a normal source recheck rejects it. Any workflow here has to keep that candidate out of checked artifacts.
