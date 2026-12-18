# Ideas

Design documents for parts of leap, and directions we mean to pursue.

## Design

- [A Lean stack in Rust](rust-stack.md): the long-run design, an elaborator around one engine shared with leap-kernel, with metaprogramming kept in Lean.
- [Native module artifacts](module-artifacts.md): the memory-mapped, content-addressed file each built module is stored as.
- [Info's imported view and the module's overlay](info-view-overlays.md): how elaboration data splits into the imports' view and the module's own changes.
- [Parallel elaboration within a module](intra-module-parallelism.md): theorem proofs on task workers beside the command thread.
- [How leap counts heartbeats](heartbeats.md): the heartbeat metric, its rules and its checks.

## Kernel soundness

- [What Leap's kernel guarantee covers](kernel-soundness/production-applicability.md): the scope of the kernel's soundness theorems, call alphabet, and release-coverage checklist.
- [The kernel's end statement in leap's terms](kernel-soundness/kernel-end-statement-leap.md): the single-session (`Leap.Statement.kernel_sound`) and multi-process (`Leap.Statement.MultiProcess.kernel_sound`) soundness theorems stated in terms of Leap's calls and metalean's typing rules.
- [Kernel soundness: trusted base and assumptions](kernel-soundness/stateful-layer-premises.md): what remains trusted outside the proof and the conditions required to apply the theorems.
- [A derivation contract for the value-based kernel](kernel-soundness/kernel-contract.md): how safe declaration checking yields derivations while keeping closures, numeral computation, and sharing.
- [The calculus boundary for a value-based Lean kernel](kernel-soundness/calculus-boundary.md): how native arithmetic, projections, and partially applied recursors cross into metalean's typing derivations.
- [Admission of inductive blocks and quotients](kernel-soundness/inductive-admission.md): rules for admitting inductive blocks and quotient declarations on submitted terms.
- [Metatheory of nested inductives](kernel-soundness/nested-inductive-metatheory.md): unique typing and subject reduction for nested inductive blocks.
- [A set model for nested inductive blocks](kernel-soundness/nested-inductive-consistency.md): set-model consistency for supported positive nested positional inductive blocks.
- [Native arithmetic by checked equations](kernel-soundness/native-equations.md): equation-schema checks that justify native big-integer arithmetic on `Nat` numerals.

## Directions

- [Faster `decide`](faster-decide.md): proof by computation as a workload of its own.
- [Faster compilation and the development loop](faster-compilation.md): the time from an edit to usable feedback.
- [Disable local kernel type checking during iteration](skip-local-type-checking.md): deferred or offloaded checking, kept apart from checked artifacts.
- [Evaluate a custom kernel for zk verification and fast native checking](custom-kernel.md): a Lean-compatible checker built for proving its execution.
- [Fast first build from the leap cache](fast-cache-first-build.md): a fresh project's first build from the cache, much faster than stock's.
- [Content-addressed declaration store](content-addressed-store.md): facts about declarations keyed by address.
- [Checking without a small kernel](beyond-the-kernel.md): the alternatives to the de Bruijn criterion and what each gives up.
- [zk proofs of kernel checking](zk-kernel.md): succinct proofs that a kernel accepted an environment.
- [TypeScript as a Lean frontend](typescript-frontend.md): importing `.ts` modules as ordinary Lean functions, tied to the code by a verified compiler back to JavaScript.
