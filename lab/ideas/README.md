# Ideas

One page per idea, named `<short-name>.md`. Each page has:

- **Goals**: which of the six goals in the top-level README it serves.
- **Sketch**: how it could work.
- **Builds on**: references and other ideas.
- **Open questions**: what must be answered before it is worth building, and the cheapest experiment that answers each.

## Index

- [Faster `decide`](faster-decide.md)
- [Look up checked work in dean before compiling locally](dean-lookup.md)
- [Faster compilation and the development loop](faster-compilation.md)
- [Disable local kernel type checking during iteration](skip-local-type-checking.md)
- [Evaluate a custom kernel for zk verification and fast native checking](custom-kernel.md)
- [Content-addressed declaration store](content-addressed-store.md)
- [Checking without a small kernel](beyond-the-kernel.md)
- [zk proofs of kernel checking](zk-kernel.md)
- [Weaving `vlean` into `leap`](vlean.md)
- [TypeScript as a Lean frontend](typescript-frontend.md)
- [A Lean stack in Rust](rust-stack.md)
- [Native module artifacts](module-artifacts.md)
- [Memory architecture](memory-architecture.md)
- [`leap build`: building Lake projects on the stack](leap-build.md)
- [A Lean language server on leap](language-server.md)
- [Metatheory of nested inductives](kernel-soundness/nested-inductive-metatheory.md)
- [The calculus boundary for a value-based Lean kernel](kernel-soundness/calculus-boundary.md)
- [A derivation contract for the value-based kernel](kernel-soundness/kernel-contract.md)
- [A set model for nested inductive blocks](kernel-soundness/nested-inductive-consistency.md)
- [An entry-point contract for the incremental kernel](kernel-soundness/kernel-entry-points.md)
- [Admission of inductive blocks and quotients](kernel-soundness/inductive-admission.md)
- [The kernel's end statement in leap's terms](kernel-soundness/kernel-end-statement-leap.md)
- [The signed statement `KernelSound` and the definitions of `EndStatement/`](kernel-soundness/kernel-end-statement.md)
- [Refinement of the Rust kernel](kernel-soundness/kernel-refinement.md)
- [Macro-scope parity](macro-scope-parity.md)

Questions, counterproposals and experiment coordination live in [`discussion/`](../discussion/README.md), with a thread linked from each new design.
