# Generator, promise and async function test262 comparison

Official suite: `d11543772591a5c24b3229e6195a74c73e56032e`. This run uses sources at `f7d075d2d7ca0c5062072ab4b4acef241017e420` and compares against [iterators.md](iterators.md), whose sources are `3d8d689fe70c4687df2829febe1f0a7cd161c77e`. Both runs use Node v26.12.1, Lean 4.35.0, 10,000 fuel, twelve workers, a 20-second wall deadline and a 4 GiB address-space cap per worker.

The feature allow-list adds `generators`, `async-functions`, `top-level-await`, `Promise`, `Promise.prototype.finally`, `Promise.allSettled`, `Promise.any`, `promise-with-resolvers`, `promise-try` and `AggregateError`. The roots add the Promise, GeneratorPrototype, GeneratorFunction, AsyncFunction and AggregateError built-in directories. Tests with the `async` flag are selected, except negative ones: they include `doneprintHandle.js` with the host's `print` and pass when their output reports `Test262:AsyncTestComplete` once the job queue and timers have run. Async generators, async iteration (`for await`, `Symbol.asyncIterator`) and iterator helpers stay excluded.

## Counts

| Outcome | Iterators | Same roots | Change | New roots | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| pass | 10343 | 12387 | +2044 | 592 | 12979 |
| fail | 3 | 3 | +0 | 0 | 3 |
| unsupported | 2333 | 2639 | +306 | 36 | 2675 |
| frontend-rejected | 3687 | 3904 | +217 | 106 | 4010 |
| out-of-fuel | 3 | 3 | +0 | 0 | 3 |
| resource-limit | 0 | 0 | +0 | 0 | 0 |
| module-incompatible | 71 | 71 | +0 | 2 | 73 |
| early-negative | 2084 | 2526 | +442 | 0 | 2526 |
| skipped | 16169 | 13160 | -3009 | 123 | 13283 |

"Same roots" restricts this run to the roots of the iterators run; "New roots" are the added directories. The 3009 tests the wider allow-list selects in the same roots are 2044 passes, 442 early negatives (the generator and async syntax errors, 2494 correctly rejected in total), 217 frontend rejections (mostly `delete`) and 306 unsupported aborts. The passes include 356 generator declaration and expression tests, 55 `yield` tests, 85 async function, arrow and method tests, 133 top-level `await` tests, and the generator and async methods of classes and object literals. The 487 selected asynchronous tests that reach evaluation all pass. The new roots pass 524 Promise, 47 GeneratorPrototype, 11 AggregateError, 7 AsyncFunction and 3 GeneratorFunction tests. Exact directory counts are in [summary.md](summary.md) and [summary.json](summary.json); failures and module incompatibilities are in [failures.json](failures.json).

Most new unsupported aborts are the wrapper objects and unmodelled globals of earlier runs; those specific to suspension are a `yield` or `await` in a class declaration's heritage or computed key (17), in an update expression, super call or optional chain (14), in an assignment target (24), in a binding pattern's default (10), in a `for-of` binding (12) or in a computed key of an object literal (3), positions the evaluation machine has no frames for. `GeneratorFunction` and `AsyncFunction` called as constructors (CreateDynamicFunction) and `Function.prototype.bind` and `toString` are unsupported as before.

## Fidelity failures

The three failures are the `String/prototype/split/cstm-split-on-{boolean,number,string}-primitive.js` tests that [iterators.md](iterators.md) analyzes: the pinned test262 and Node follow a normative change made after ECMA-262 (2025), and the interpreter follows the 2025 algorithm. No generator, promise or async function test fails.

## Node oracle discrepancies

The two new module-incompatible cases, `Promise/try/avoids-wrap.js` and `avoids-wrap-for-subclass.js`, test a change to Promise.try made after ECMA-262 (2025): in [Promise.try, §27.2.4.8](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-promise.try), step 6 resolves a new capability with the callback's result, so a promise the callback returns is wrapped. Node 26 and the interpreter both follow the 2025 algorithm and fail the tests the same way.

| Minimal program | Node | Lean / ECMA-262 (2025) |
| --- | --- | --- |
| [Returned promise](../repros/promise-try-returned-promise.js): `Promise.try(() => p) === p` | `false` | `false` |

Run `node reproduce.mjs` to execute the minimal examples; [reproductions.json](reproductions.json) records their exact outcomes.

## Corpus and implementation validation

| Differential corpus | Pass | Fail | Unsupported | Out of fuel |
| --- | ---: | ---: | ---: | ---: |
| generators | 60 | 0 | 0 | 0 |
| async | 68 | 0 | 0 | 0 |
| iterators | 134 | 0 | 0 | 0 |
| descriptors | 131 | 0 | 0 | 0 |
| root | 124 | 0 | 4 | 0 |
| builtins | 185 | 0 | 0 | 0 |
| builtins-primitive | 218 | 0 | 0 | 0 |
| classes | 151 | 0 | 0 | 0 |

`lake build` (including the fuel-stability proofs of `JS.Logic`), `npm run check`, all seventeen frontend tests, all four test262 runner checks, the typing tests (`test/types/run.mjs`, `test/types/Import.lean`), `test/Descriptors.lean` and the JSON/import Lean checks pass. The root corpus's four unsupported cases match the iterators report.

The generators corpus covers `next`, `return` and `throw` in every generator state, `finally` blocks run by `return` (including a `yield` or `return` inside them), re-entrant `next`, `yield` inside expressions, calls, templates, logical and conditional operators, assignments, loops, `switch` and labeled statements, `yield*` delegation to arrays, strings, generators and user iterators with `return` and `throw` forwarding (and the TypeError and closing of an iterator without `throw`), closing generators by `break` and destructuring, generator methods in classes and object literals with `super`, the prototypes and property attributes of generator functions, and generators consumed by spread, Map, Set and Array.from. The async corpus covers the job order of `then` chains, `await` of values, promises and thenables, promises resolved with promises and async functions returning promises, `finally` ordering and its pass-through and override, rejection handling (including rejections handled late and ignored ones), the Promise constructor and every Promise static method, subclasses, async functions, arrows and methods, `await` in loops, `try`/`finally` and expressions, parameter errors, timers ordered by due time and creation with microtasks between them, `clearTimeout`, an exception thrown by a timer, `console.log` formatting and its order with jobs and timers, a promise that never settles, and top-level `await` that fulfills, waits for a timer, or rejects. Timers due at the same time but created at different times are left out: Node orders them by real time.
