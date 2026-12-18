# Calling the kernel from the elaborator

A kernel answer belongs to a particular input, environment, and operation. When changing the elaborator, trace one request from the client through the worker to the kernel and back, then repeat the trace for refusal, cancellation, and a broken connection. At each step, verify who owns the input, which declarations are visible, and which state the client may use next.

See [assumptions and evidence](../kernel/verification/ASSUMPTIONS.md) for why these rules matter. The kernel alone cannot verify that the client submitted the intended expression or reported the answer faithfully.

## Changing a query or a declaration

- **Preserve the caller's view.** Resolve names against the selected environment and branch, include local dependencies and their let values, and reject out-of-scope locals or unresolved metavariables. For private declarations, verify which copy and body are visible rather than matching by name alone.
- **Keep temporary handles inside the transaction.** In [Kernel::query](src/kernel.rs), keep the checkpoint and conversion memo paired. Read back any reduction result or diagnostic before rolling back, roll back on both success and refusal, propagate rollback failures even after a successful query, and never reuse handles from discarded state. Pending declarations submitted before this checkpoint belong to a separate, retractable layer.
- **Report the operation that actually succeeded.** `Kernel.check` checks expressions with `infer_under`, while the elaborator computes the returned type with `infer_checked` (see [META.md](META.md#the-boundary)). When recovery installs an axiom after rejecting a body, preserve both the refusal and the replacement in the report.

When modifying queries or recovery, check [src/kernel.rs](src/kernel.rs) for dependent lets, invisible locals, and temporary auxiliaries, and compare `check_stand_in` against `check_recovering` in [src/kernel/worker.rs](src/kernel/worker.rs). Retries reuse configured limits without deducting spent budget, and only a structured `DeterministicTimeout` from the individual check or an attempted replacement counts as budget exhaustion and stops further fallback. Test a rejected declaration followed by a dependent theorem and verify the theorem's axioms.

## Changing worker requests, concurrency, or cancellation

| Transition | Invariant | Where to check |
| --- | --- | --- |
| Enter a public call | At most one open public call per lane. Across lanes, concurrent use of any handle (input, checkpoint token, frozen handle) must be shared reads only. | [worker.rs](src/kernel/worker.rs), [Host.lean](../kernel/verification/refinement/src/LeapRefinement/Statement/Host.lean) |
| Acquire, move, or drop | Use a handle only after a call returns it. Moving a handle ends ownership unless returned. Drop a live handle at most once when no open call uses it. | [Host.lean](../kernel/verification/refinement/src/LeapRefinement/Statement/Host.lean) |
| Return or lose a reply | Pair each exit with its call on the same lane. On a lost reply, keep all borrows active, keep exclusive handles unavailable, and assume no handles returned. | [worker.rs](src/kernel/worker.rs) |
| Unwind | Retire the receiver input from all lanes, even after a shared read, and drop only once all uses end. Moved handles (including `bind_checkers` pool handles) stay consumed, while a borrowed checkpoint token keeps its usual rules. | [Host.lean](../kernel/verification/refinement/src/LeapRefinement/Statement/Host.lean), [MultiProcessHost.lean](../kernel/verification/refinement/src/LeapRefinement/Statement/MultiProcessHost.lean) |
| Reuse an endpoint | Keep session identity and cancellation signals bound to the right request so late cancellations never hit the next request and in-flight tokens survive. | `new_slot`, `open_session_slot`, `requests`, `replay_bootstrap_sections` in [worker.rs](src/kernel/worker.rs) |
| Replace input or pool | Bind a clone of the slot's pool handle before dispatch (`bind_checkers` consumes its argument). Dispatched jobs keep their old pool; queued jobs dispatched later use the new one. | [checkers.rs](../kernel/src/parse/checkers.rs), [worker.rs](src/kernel/worker.rs) |

An idle checker thread holds its own pool clone and task sender, so dropping the last public handle does not stop it. Trace task captures and backing lifetimes across startup failure, panic, and dropped replies.

After loading a new input into a reused slot, keep pool binding ahead of the first settlement call in `requests`, and remember the image-writing thread does not inherit the endpoint's thread-local slot. Run the failed-start and panic tests in [checkers.rs](../kernel/src/parse/checkers.rs) whenever changing thread reuse or teardown order.

## Changing imports, checkpoints, or restart

1. **Validate before mutation.** Check module identity, dependencies, visibility, and selected declarations in [checkpoint.rs](src/build/checkpoint.rs) and [visible.rs](src/meta/visible.rs) before installing cached data. Never expose a private body through a weaker export.
2. **Track byte provenance.** Distinguish preexisting sections from committed ones, record module and digest together, and preserve the trust journal across restarts. `AllowPreexisting` is refused after build start and must never be used to recover missing authorization on retry.
3. **Protect mapped backings.** Keep backing allocations alive and immutable until the last reader releases them, and publish fresh staged files by rename without concurrent interference (see [snapshot.rs](../kernel/src/snapshot.rs) and [checkpoint.rs](src/build/checkpoint.rs)).
4. **Recover from acknowledged state.** After a worker dies, verify whether a checkpoint was published and recorded success, then rebuild the visible module set before retrying. Never infer success from a flushed log or surviving file alone (trace [recovery.rs](src/build/recovery.rs) and [driver.rs](src/build/driver.rs)).

The tests in [worker.rs](src/kernel/worker.rs) cover truncated frames, post-start refusal, trust across restart, and failed image loads. Always test failure paths alongside the normal path (for example, killing a worker after publication but before acknowledgement).

## Adding a call, callback, or process mode

Trace the actual callee (including runtime-loaded code, native adapters, boxed tasks, and destructors) to see what it reads, retains, or calls back into. A matching signature alone does not establish borrowing safety. For child processes, audit launch arguments, inherited resources, request decoding, malformed frames, and early exit separately.

In the change description, name the affected rule, link its enforcement code, and cite a test that fails if it breaks. If compiled targets or process handoffs change, update the [consumer inventory](../kernel/verification/consumer-inventory/README.md) and note any path that still needs justification.
