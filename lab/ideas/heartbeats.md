# How leap counts heartbeats

Leap’s heartbeat count approximates the work Leap executes. Speed takes priority over matching another implementation’s count. The heartbeat gates are deterministic behavior for the same build and a count at or below stock’s for the same elaboration. A deterministic change from main’s per-command count passes within that bound.

## The result in six lines

1. A heartbeat in leap is a fixed amount of leap's own work. Lean code counts the allocations stock's runtime counts, one heartbeat each. Native code counts one work unit per step it executes, and a unit of each path costs that path's measured instructions per unit over Lean code's instructions per counted allocation.
2. No cost and no charge is fitted against stock's counts or tuned to a budget. What comes from stock is the definition of a counted allocation.
3. For fixed source, imports, options and Leap version, the same build passes or times out regardless of schedule, lane count, cache warmth or execution tier. A heartbeat read visible to Lean code must also give a deterministic result.
4. "At or below stock" is a gate on the compatibility corpus, per aligned scope that completes on both sides. An excess is a performance bug in the path that spent the units; the fix is less work, never a smaller charge.
5. The kernel keeps its own step count and budget, as stock's kernel does. Stock exposes no kernel count, so that one is not compared.
6. Two things are not promised: that leap is below stock on every possible program, and that leap times out where stock does.

## What stock counts (Lean 4.35)

- `IO.getNumHeartbeats` is a thread-local counter. `lean_alloc_small_object` increments it, for every size: constructor objects, thunks, tasks (and the task implementation cell), promises, references, external objects, big-number cells. `lean_alloc_object` does not: closures, arrays, scalar arrays and strings are free. The C++ structural equality of terms adds one per pair of nodes it compares past its fast exits and its cache (`kernel/expr_eq_fn.cpp`). Lean code can read and set the counter; `IO.addHeartbeats` is a read and a set.
- A budget is `now − origin > max` on that counter, with natural-number subtraction, a strict comparison and 0 for no limit: `maxHeartbeats` (×1000) from a command's start, `synthInstance.maxHeartbeats` from an instance query's start, an asynchronous task's from its own start. It is tested where the code calls `checkSystem`. A core timeout is a runtime exception ordinary `try` does not catch; a typeclass timeout becomes an ordinary "failed to synthesize" error, which elaboration can recover from.
- The kernel has a second counter: one per `check_system` call, on its own thread-local, against the maximum `addDecl` passes. It has no public getter, and that budget does not spend the public counter. A kernel check run synchronously on the elaborating thread still allocates into the public counter.

So stock's count stands for work by counting allocations, with one explicit addition where its authors met an allocation-free loop that mattered, and it is zero on any other work that allocates nothing.

## The rules

**1. One counter per thread.** `IO.getNumHeartbeats` is the counted allocations plus `floor(cost)`, where `cost` sums each path's units at that path's cost; the counter is kept as whole heartbeats in 64 bits and a remainder below one heartbeat, in thousandths. A budget test is stock's test on the visible values: `visible_now − visible_origin > max`, natural subtraction, strict, 0 unlimited. A set to `n` makes the whole heartbeats `n mod 2^64`, as Lean's conversion does, and the remainder zero; an add is a read and a set, as in Lean. Those are transfers through the public interface, which stock's own code uses (`withRestoreOrSaveFull` adds a saved count back, `wrapAsync` adds the parent's spent prefix to a child after taking its origin), and they are kept apart from executed work: a monotone tally of executed units sits beside the visible counter for diagnostics. Flush the calling thread’s batched charges before a read, budget test, task boundary, set or callback into Lean code. Worker charges may be published in batches at a point fixed in command order, such as the commit of a compile result. M2c may skip a worker flush at a heartbeat read when the value seen by Lean code and the budget outcome stay deterministic and the count stays at or below stock’s. Account the worker’s actual compile work once to the command it serves, with its budget and explicit counter reads and sets respected. Worker completion timing cannot decide which charges a read sees.

**2. Lean code: stock's allocator family, one heartbeat each.** lean-rt counts an object when stock's runtime would: by kind, at the point the object is made, whatever its size and whichever tier or entry point made it (interpreter, native code's inline allocation, the C interface, a Rust primitive). Constructor objects, thunks, tasks and their implementation cell, promises, references, externals, big-number cells count; closures, arrays, scalar arrays and strings do not. One event has one owner on every path. In-place reuse and scalars count nothing.

**3. Native code: one unit per work item executed.** A unit is charged when an evaluator, a traversal, a lookup or a work queue consumes one item: a unification pair processed, a `whnf` transition taken, a node visited by a traversal, a probe of a table, a step of a typeclass generator or consumer, a recursive comparison dispatched, a pair of nodes a structural comparison (`Expr.eqv`) visits. The term store charges one unit for a lookup and one more when it makes the node. A primitive that consumes many elements at once charges `blocks(n)`: `n` is the bytes of its logical input that it reads (64-bit words counted as 8 bytes each), summed over the whole traversal whatever chunks or vector widths the implementation uses, and the charge is `ceil(n / 64)` units once, 0 for an empty input, the prefix actually inspected when it exits early. A wrapper that only delegates charges nothing. A cache hit costs the inspection done, not the computation saved.

**4. The increment is private.** Algorithms cannot add a number to the counter. They go through a closed set of primitives: the term store's constructors, the shared traversal and transition dispatch, the work-queue operations, `unit()` for one item and `blocks(n)` for a bulk primitive's element count. There is no API that takes a constant.

**5. Scopes and owners as in stock.** A command, a child proof or realization, a typeclass query and a task each have the origin stock gives them. Import work (an extension's state built at first read, a header's processing) is owned by the import and spends no command's budget; work on the current module's own entries is the command's. Each piece of work is counted once, by its owner. Renaming work as import, moving it to a worker process, or batching it differently does not change who owns it.

Scoped extension states may stay lazy. A scope transition charges the work Leap executes for the states it actually updates, including any work to record the transition. A state is logically built when the module’s own earlier operations have built it in command order. Physical presence in an inherited or warm cache does not make it logically built. Task and worker effects become visible at a point fixed in command order. A first read may construct an imported base and then catch up the current module’s scope changes. The import owns base construction. Charge the executed catch-up under the active command or task budget when it runs, even if both operations occur in the same function. The same rules apply to nested and temporary scopes. Restoring an environment restores its scope. Reconstructing an existing environment to start a worker belongs to executor setup. The lazy implementation can be validated directly against G2 and G3.

A command owns the overlay comparison that exports its changes. Charge the work as it runs inside the command, including lookups and tree comparisons that find no changes. The command profile includes that work. Budget enforcement follows the elaborator’s existing checks. A module-wide comparison performed at file export belongs to the module writer.

**6. Reproducible.** No measured quantity enters the count. A cache whose hits change a count has deterministic contents for a given module: an immutable prefix built in a canonical order and charged once to its own owner, with module-local or task-local overlays. A cache whose contents depend on which lane ran first is scoped that way or removed. An ordinary cache never replays a recorded cost; the only transfers of a count are the public ones of rule 1.

**7. The kernel is separate.** Its budget counts its own inference, reduction and conversion steps and only rejects. It does not spend `IO.getNumHeartbeats`, and since stock has no getter for its kernel's steps, it is not compared with stock.

**The boundary of rule 3.** Units cover the native primitives and the engine. A Lean program that loops without allocating, interpreted or compiled, advances nothing, exactly as in stock, and foreign code is not metered. Cancellation and recursion limits are independent of the count and stay.

## The cost of a unit

A counted allocation of Lean code is one heartbeat, as in stock. A unit of a native path costs what that path's work costs the machine against it: the path's instructions per unit, measured in isolation, over the instructions lean-rt spends per counted allocation when it runs Lean code. The count is the Lean allocations plus, for each path, its units times its cost.

- The reference is lean-rt's instructions per counted allocation, pooled over the commands of the compatibility corpus that run almost only Lean code (over 10,000 allocations, native units under 2% of them): 532 on one fixed machine, with the release build that R1 uses too.
- A path's cost comes from R1 (`r1_instructions_per_unit_by_path` in `elab/src/meta/unit_tests.rs`): the path's G4 case at two sizes, its own instructions being the case's less the other paths' units at their costs, measured before it. The costs are pinned in `units::PATH_COST`, in thousandths of an allocation.
- Costs are measured, never tuned: never adjusted to make a command or a file fit a budget, never fitted to stock's counts. A command over stock under the measured costs is speed debt in leap.
- A path is itemized only where the cost of one of its items varies too widely. Defeq's quick check compares whole terms structurally, so the pairs of nodes `Expr.eqv` visits are units of their own path, `eqv`, not part of a unification pair's cost.
- Re-measuring the costs is a table change, which the orchestrator approves with the R1 output.

## The checks

| | check | kind |
|---|---|---|
| G1 | A set of Lean programs whose counted events are identical by construction (allocation families, composite helpers, read, set, add, task hand-over) reports exactly stock's count, interpreted and compiled | gate |
| G2 | leap ≤ stock on every aligned scope that completes on both sides. A row is keyed by module, source span and ordinal (several commands can share a line), with the commands a command generates folded into its one inclusive row, and a row for a command is a claim about that command, not about each declaration in it. Scopes: commands, child proofs, and typeclass queries taken from the union of near-limit queries on either side, all timeouts and all recoveries that diverge. No percentage, no aggregate. Scopes that complete on one side only, or that have no partner, are reported in their own rows | gate, with the excesses of the day the gate starts listed as debt, each with an owner. A measured excess is outside the stock bound |
| G3 | Repeat the same build with varied schedules, lane counts, cold and warm caches, and interpreted and compiled execution. Require deterministic heartbeat reads observable by Lean code and the same pass or timeout for each budget. Trace raw command deltas and native units by path to diagnose changed work. A deterministic difference from main passes when the aligned scope meets G2. | gate |
| G4 | For each family of native work: a test whose allocation-free input of length n makes the count grow with n, and cases for the empty input, a hit, a miss, backtracking and an early exit | gate for a new family |
| G5 | The inventory of calls into the primitives of rule 4 (infra's charge-site record). A new raw increment, or an argument that is not one item or an element count, fails | gate |
| R1 | Each path's instructions per unit, measured in isolation, and Lean code's instructions per counted allocation, on the fixed VM | measures the costs of "The cost of a unit". A path whose cost per unit grows with its case's size gets a written finding: a missing unit, work that should be cheaper, or an item to split onto its own path |

G2's stock side is bracketed at matched origins with as little instrumentation as possible; a profiler trace allocates and can change what it measures, so traced numbers are checked against an untraced control. Both sides of G2 elaborate with `Elab.async` false, so that a command's row includes its proofs and linters: stock's `bench/heartbeats/stock-heartbeats.lean`, and leap's synchronous pass after each nightly project shard (`LEAP_ELAB_SYNC` on the root package's modules); every row names its task policy, and a row of another policy is not joined. Both sides sample after parsing and at the end of elaboration, before the frontend renders the final diagnostics. Formatting a message during elaboration, for example inside `#guard_msgs`, belongs to the command. Tasks user code spawns count on their own and are in neither side's row. G3 keeps the build's default policy.

## When leap counts more than stock

In this order: the join and the instrumentation (same span, same options, same task policy, linters on both sides); the scope (work attributed to the wrong owner); a difference in what the elaboration does (another search order, a cache stock has); then extra work on the path. The meter is changed only when an event's definition or implementation is shown wrong, and then globally with a unit test. Otherwise the path is made cheaper. If stock counts nothing for the work (an allocation-free primitive), the count stays honest and the orchestrator decides the conflict; a counter that clips itself to stock, or waives work, is wrong.

## For someone writing new code

- You cannot charge a number. If your code builds terms, traverses through the shared visitors or runs on the work queues, it is counted already.
- A loop or a recursion of your own that does none of those calls `unit()` once per item, or `blocks(n)` once for a bulk operation. No loop without a unit on its path.
- A new family of native work comes with G4's growth test.
- If a declaration counts more than stock, find the work. Do not look for a constant.

## What is realistic

- **Dominance over stock is checked, not proved.** Stock's `ByteArray.hash` reads any number of bytes for zero heartbeats; any meter that charges work is above it eventually. Different algorithms, caches and search orders give no event-by-event correspondence either. The claim is "every comparable scope we test is at or below stock", and untested inputs are reported as untested.
- **Timeouts will not coincide.** A count of leap's work is not stock's count. A search near its budget can end on different sides in the two, in either direction, and because a typeclass timeout is recoverable, the elaboration after it can differ. Nine Lean tests assert a timeout; each is inspected for whether it tests the mechanism or a threshold. Only the orchestrator approves a documented exception, and the budgets in compatibility inputs are not edited. Approved, as thresholds (which limit fires first, not what the elaboration proves): `elab/3554.lean`, where leap's native defeq reaches `maxRecDepth` before `maxHeartbeats 100` runs out, and `elab/simpDiag.lean`, where the same recursion limit ends `simp` one rewrite attempt later than stock's (`bench/lean-tests/deviations.tsv`).
- **Not every operation advances the count.** Allocation-free Lean loops and foreign code do not, as in stock.
- **The unit is a model.** One unit is one executed item, and a path's cost is the mean of its measured case. Items of one path still differ; the remedy is finer units, and beyond that the unevenness is stated, not hidden.
