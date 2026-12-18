# Calling the kernel from the elaborator

A kernel answer belongs to a particular input, environment and operation. When changing the elaborator, trace one request from the client through the worker to the kernel and back. Repeat the trace for refusal, cancellation and a broken connection. At each step, identify who owns the input, which declarations are visible, and which state the client may use next.

The [assumptions and evidence](../kernel/verification/ASSUMPTIONS.md) explain why these rules matter. Some rules below concern what the elaborator may report to its users. The kernel alone cannot establish that the client submitted the intended expression or reported the answer faithfully.

## Changing a query or a declaration

- **Preserve the caller’s view.** Resolve names against the selected environment and branch. Include the local dependencies of the expression and their let values. Reject out-of-scope locals and unresolved metavariables. For a private declaration, check which copy and which body are visible. A name match alone cannot justify substituting a declaration from another module.
- **Keep temporary handles inside the transaction.** In [Kernel::query](src/kernel.rs), the kernel checkpoint and the conversion memo belong together. Read a reduction result or diagnostic back before rollback. Roll back both on success and refusal. Pending declarations submitted before this checkpoint belong to a separate, retractable layer. Propagate rollback failure even if the query succeeded. Never reuse an expression handle from the discarded state.
- **Report the operation that actually succeeded.** For `Kernel.check`, the kernel checks the expression with `infer_under`. The elaborator computes the type returned to Lean with `infer_checked`. See [the metaprogramming boundary](META.md#the-boundary). If recovery installs an axiom after rejecting a body, preserve the refusal and the replacement in the report. A later successful lookup says nothing about the rejected proof.

Review [the query tests](src/kernel.rs) for dependent lets, invisible locals and temporary auxiliaries. In [the worker](src/kernel/worker.rs), compare `check_stand_in` with `check_recovering`. A preliminary declaration may still be visible to the elaborator. Check which replacement, if any, the kernel actually installed. Retries reuse the configured limits without deducting what the previous check spent. Only a structured `DeterministicTimeout` from the individual check or an attempted replacement counts as budget exhaustion and stops further fallback. Exercise a rejected declaration followed by a dependent theorem and inspect the latter’s axioms.

## Changing worker requests, concurrency or cancellation

| Transition | What must remain true | Where to check |
| --- | --- | --- |
| Enter a public call | Allow at most one open public call per lane, including calls that take no handles. Across lanes, calls may use the same handle concurrently only if all uses are shared reads. This applies to inputs, checkpoint tokens and frozen handles alike. | [Worker request loop](src/kernel/worker.rs), [session rules](../kernel/verification/refinement/src/LeapRefinement/Statement/Host.lean) |
| Acquire, move or drop a handle | Use a handle only after a call returns it. Moving it into a call ends the caller’s ownership unless the call returns it. Drop a live handle at most once and only when no open call uses it. | [Handle liveness and borrowing](../kernel/verification/refinement/src/LeapRefinement/Statement/Host.lean) |
| Return or lose a reply | Match each exit to its call and arguments on the same lane. A lost reply leaves the exit unknown. Until you establish that the call returned or unwound, respect all its borrows, keep exclusive handles unavailable and assume no handles were returned. | [Request framing and session teardown](src/kernel/worker.rs) |
| Unwind | Retire the receiver input from future calls on every lane, even after a shared read. It can be dropped once all uses end. Moved handles stay consumed, including a pool handle passed to `bind_checkers`. A borrowed checkpoint token keeps its usual rules. | [Session rules](../kernel/verification/refinement/src/LeapRefinement/Statement/Host.lean), [multi-process rules](../kernel/verification/refinement/src/LeapRefinement/Statement/MultiProcessHost.lean) |
| Reuse an endpoint | Keep the session identity and cancellation signal associated with the right request. A late cancellation must not cancel the next request. Preserve the tokens of jobs already in flight. | `new_slot`, `open_session_slot`, `requests` and `replay_bootstrap_sections` in [worker.rs](src/kernel/worker.rs) |
| Replace an input or its checker pool | `bind_checkers` consumes its argument. Bind a clone of the slot’s pool handle before dispatch. A job already dispatched keeps its original pool, while a queued job first dispatched after rebinding uses the new selection. | [Checker dispatch and delivery](../kernel/src/parse/checkers.rs), [worker slots](src/kernel/worker.rs) |

A waiting checker thread holds its own pool clone and task sender. Dropping the last public handle does not stop that thread or free the pool. Trace the lifetime of task captures and backing storage through startup failure, panic and dropped replies.

After loading a new input into a reused slot, check the first request that settles tentative work. In `requests`, binding happens before settlement. Moving it below settlement can send work to the wrong pool. Also inspect the separate image-writing thread, which does not inherit the endpoint’s thread-local slot. Check the failed-start and panic tests in [checkers.rs](../kernel/src/parse/checkers.rs) when changing thread reuse or destruction order.

## Changing imports, checkpoints or restart

1. **Validate before mutation.** Check module identity, dependencies, visibility and the selected declaration before installing cached data. Follow [validate_stand_in_artifact](src/build/checkpoint.rs) and [check_stand_in_adoption](src/meta/visible.rs). Never expose a private body through a weaker export.
2. **Track the source of the bytes.** Distinguish a section authorized as preexisting from one produced by a successful commit. Record the module and digest together. Preserve the trust journal across restarts. `AllowPreexisting` is refused once the build has started. Do not use it to recover missing authorization after a retry.
3. **Protect the mapping.** Keep the backing allocation alive and its bytes unchanged until the last reader releases it. Publish a fresh staged file by rename. Other writers must leave the staging file and its path alone. Check [snapshot handling](../kernel/src/snapshot.rs) and [image loading](src/build/checkpoint.rs).
4. **Recover from an acknowledged state.** After a worker dies, establish whether a checkpoint was published and whether it records success. Rebuild the correct visible module set before retrying. Never infer success from a flushed log or a surviving file alone. Trace [recovery](src/build/recovery.rs) through [module entry](src/build/driver.rs) and the worker’s commit or rollback reply.

The [worker tests](src/kernel/worker.rs) cover truncated frames, refusal after build start, trust across restart and failed image loads. When changing a path, exercise its failing case as well as a normal build. For example, kill a test worker after publication but before acknowledgement and check which state a retry observes.

## Adding a call, callback or process mode

Follow the actual callee, including code loaded at runtime, native adapters, boxed tasks and destructors. Identify what each callback can read, retain or call back into. A compatible function signature alone cannot establish that the target respects the borrowing rules. For a child process, trace launch arguments, inherited resources, request decoding and the receiving entry point separately from local calls. Check malformed messages and early process exit.

In the change description, identify the affected rule above, link the code that enforces it and give an example or test that would fail if it broke. If the set of calls, compiled targets or handoffs changes, update the [consumer inventory](../kernel/verification/consumer-inventory/README.md) for the relevant build. Record any path that still needs a justification.
