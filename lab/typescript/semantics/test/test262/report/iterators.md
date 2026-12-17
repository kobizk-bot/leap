# Symbol, iterator, Map and Set test262 comparison

Official suite: `d11543772591a5c24b3229e6195a74c73e56032e`. This run uses sources at `3d8d689fe70c4687df2829febe1f0a7cd161c77e` and compares against [descriptors.md](descriptors.md), whose sources are `71dac6d90244aa6df3c39940196a4631c612e236`. Both runs use Node v26.12.1, Lean 4.35.0, 10,000 fuel, twelve workers, a 20-second wall deadline and a 4 GiB address-space cap per worker.

The feature allow-list adds `Symbol`, `Symbol.hasInstance`, `Symbol.isConcatSpreadable`, `Symbol.iterator`, `Symbol.match`, `Symbol.matchAll`, `Symbol.prototype.description`, `Symbol.replace`, `Symbol.search`, `Symbol.species`, `Symbol.split`, `Symbol.toPrimitive`, `Symbol.toStringTag`, `Symbol.unscopables`, `Map`, `Set` and `set-methods`. The roots add the Symbol, Map, Set, Iterator, ArrayIteratorPrototype, StringIteratorPrototype, MapIteratorPrototype and SetIteratorPrototype built-in directories. Iterator helpers, generators and `Symbol.asyncIterator` stay excluded.

## Counts

| Outcome | Descriptors | Same roots | Change | New roots | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| pass | 9232 | 9930 | +698 | 413 | 10343 |
| fail | 0 | 3 | +3 | 0 | 3 |
| unsupported | 2280 | 2330 | +50 | 3 | 2333 |
| frontend-rejected | 3341 | 3489 | +148 | 198 | 3687 |
| out-of-fuel | 3 | 3 | +0 | 0 | 3 |
| resource-limit | 0 | 0 | +0 | 0 | 0 |
| module-incompatible | 68 | 71 | +3 | 0 | 71 |
| early-negative | 2084 | 2084 | +0 | 0 | 2084 |
| skipped | 16260 | 15358 | -902 | 811 | 16169 |

"Same roots" restricts this run to the roots of the descriptors run; "New roots" are the added directories. The 902 tests the wider allow-list selects in the same roots are now 698 passes, 148 frontend rejections (mostly `delete`), 50 unsupported aborts (among them non-intrinsic species constructors and the unmodelled RegExp-based String methods), three module incompatibilities and the three failures below. The new roots pass 32 Symbol, 105 Map, 250 Set and 26 built-in iterator tests; the Iterator directory is almost entirely iterator helpers. Exact directory counts are in [summary.md](summary.md) and [summary.json](summary.json); failures and module incompatibilities are in [failures.json](failures.json).

The three new module-incompatible cases (`Array/prototype/methods-called-as-functions.js`, `global-code/unscopables-ignored.js`, `identifier-resolution/unscopables.js`) produce the same TypeError in Node and Lean; they depend on script-global `this` and `with`.

## Fidelity failures

The three failures are `String/prototype/split/cstm-split-on-{boolean,number,string}-primitive.js`. They test a normative change made after ECMA-262 (2025): [String.prototype.split, §22.1.3.23](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-string.prototype.split), step 2, calls GetMethod(separator, @@split) for every separator that is neither undefined nor null, so a getter on `Number.prototype[Symbol.split]` runs for a Number separator. The pinned test262 and Node follow the later edition, which skips primitive separators. The interpreter follows the 2025 algorithm.

| Minimal program | Node | Lean / ECMA-262 (2025) |
| --- | --- | --- |
| [Primitive split separator](../repros/split-primitive-separator.js): `["a1b".split(1), getterCalls]` | `[["a","b"],0]` | `[["a","b"],1]` |

## Node oracle discrepancies

V8 implements array iterators natively rather than as the generators of [CreateArrayIterator, §23.1.5.1](https://tc39.es/ecma262/2025/multipage/indexed-collections.html#sec-createarrayiterator). Two consequences differ from ECMA-262 (2025): an exception from the element's Get completes the generator ([GeneratorStart, §27.5.3.1](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-generatorstart)), so later `next` calls return done; and `next` called from a getter during `next` finds the generator executing and throws a TypeError ([GeneratorValidate, §27.5.3.2](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html#sec-generatorvalidate)). The interpreter follows those algorithms, and the differential corpus leaves these cases out.

| Minimal program | Node | Lean / ECMA-262 (2025) |
| --- | --- | --- |
| [Throwing element getter](../repros/array-iterator-throwing-get.js): `next()` after the throw | `{value: 3, done: false}` | `{value: undefined, done: true}` |
| [Re-entrant `next`](../repros/array-iterator-reentrant-next.js): `[outer value, inner result]` | `[0, 2]` | `[0, "TypeError"]` |

Run `node reproduce.mjs` to execute the minimal examples; [reproductions.json](reproductions.json) records their exact outcomes.

## Corpus and implementation validation

| Differential corpus | Pass | Fail | Unsupported | Out of fuel |
| --- | ---: | ---: | ---: | ---: |
| iterators | 134 | 0 | 0 | 0 |
| descriptors | 131 | 0 | 0 | 0 |
| root | 124 | 0 | 4 | 0 |
| builtins | 185 | 0 | 0 | 0 |
| builtins-primitive | 218 | 0 | 0 | 0 |
| classes | 151 | 0 | 0 | 0 |

`lake build`, `npm run check`, all seventeen frontend tests, all three test262 runner checks, the typing tests (`test/types/run.mjs`, `test/types/Import.lean`), `test/Descriptors.lean`, the built-in unsupported-boundary checks, the primitive boundary and quoting checks, and the JSON/import Lean checks pass. The root corpus's four unsupported cases match the descriptors report.

The iterators corpus covers user iterables in classes and object literals consumed by for-of, spread, destructuring binding and assignment, parameters, `catch` bindings, Array.from, Object.fromEntries and the Map and Set constructors; `return` on `break`, `return`, `continue` to an outer label, body exceptions and destructuring that does not exhaust the iterator, including `return` methods that throw or return non-objects, and no `return` when `next`, `done` or `value` throws; Map and Set with SameValueZero keys, insertion order, deletion, re-insertion and `clear` during iteration and `forEach`, the Set methods with set-like arguments, and `Map.groupBy`/`Object.groupBy`; symbol-keyed property order, copying and integrity, the well-known symbols the built-ins consult (@@iterator, @@toStringTag, @@hasInstance, @@toPrimitive, @@isConcatSpreadable, @@species, @@unscopables), function names from symbol keys, `Symbol.for`/`keyFor`, Symbol wrappers, and the TypeErrors of ToString and ToNumber on symbols. Built-in iterator loops that call ECMAScript code are bounded by the fuel of the built-in's call, so a `forEach` that keeps re-adding an element runs out of fuel instead of diverging.
