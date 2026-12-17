# TypeScript as a Lean frontend: sorting

Question: can a Lean file import ordinary TypeScript and prove theorems about it, with the TypeScript left as it is? First step of [TypeScript as a Lean frontend](../../ideas/typescript-frontend.md).

Two sorts in plain TypeScript, runnable with Node, each imported by a Lean file with `import_ts` and proved correct:

- [Examples/sort.ts](Examples/sort.ts), a recursive insertion sort, and [Examples/Sort.lean](Examples/Sort.lean): `sort_perm`, `sort(xs)` is a rearrangement of `xs`; `sort_sorted`, if no element of `xs` is NaN, `sort(xs)` is sorted by JavaScript's `<=`; `sort_with_nan_unsorted`, without that condition the theorem is false, since `sort([1, NaN, 0])` is `[0, NaN, 1]`, which Node confirms.
- [Examples/mergeSort.ts](Examples/mergeSort.ts), a textbook merge sort whose `merge` uses a `while` loop with `let` counters, `push` and `slice`, and [Examples/MergeSort.lean](Examples/MergeSort.lean): `mergeSort_perm` and `mergeSort_sorted`, the same two theorems. The loop is proved through an invariant: `result` is sorted and no greater than anything left in either input.

## How it works

- [frontend/ts2lean.ts](frontend/ts2lean.ts) type-checks the module with the TypeScript compiler (strict mode), then translates the subset into Lean definitions, or reports the first construct outside the subset at its TypeScript position. The subset: top-level functions over `number`, `boolean` and arrays, in any order; `const` and `let`, including array destructuring; `if`, `while`, `return`; `x++`, `x += e`, `x = e`, `xs.push(e)`; comparisons, `&&`, `||`, `!`, `?:`; array literals with spread; `.length`, indexing, `.slice`, `Math.floor(a / b)` on lengths and counters.
- `import_ts` ([TsFrontend/Import.lean](TsFrontend/Import.lean)) runs the translator and elaborates its output in a namespace named after the file, so `sort` in `sort.ts` is `sort.sort` in Lean.
- Statements become one Lean term. An assignment rebinds the variable with `let`; each branch of an `if` continues with the statements after it; a `while` loop becomes a recursive helper over the variables it reads and assigns (`merge`'s loop is `mergeSort.merge.loop_1`), whose termination measure the translator derives from the condition: for `i < left.length && j < right.length`, the distance `(left.length - i) + (right.length - j)`. Lean's own `while` is not used, because its loop is opaque to proofs.
- `number` is [JSNumber](TsFrontend/JSNumber.lean): NaN, the infinities and finite values as exact rationals, with JavaScript's comparisons; a literal like `0.1` becomes the exact value of the nearest double. Arithmetic on numbers is not modelled yet. Lengths, indices and counters that start at an integer literal are natural numbers, assuming they stay below 2^53, where doubles are exact.
- An `if` becomes a dependent `if h : …`, so the condition is a hypothesis in each branch, as TypeScript's narrowing is. Array accesses carry a bounds proof found from those hypotheses; `xs[0]` with no length check is rejected (TypeScript accepts it and returns `undefined` at run time). Recursive functions get the total size of their array arguments as termination measure.
- Arrays are values in Lean, so the translation is only faithful while a mutated array has one name: only arrays created by a literal in the same function can be pushed to, and they may only be read, spread, sliced or returned, never stored or passed on.

## Run

Needs Node 23.6 or later (the translator is TypeScript run directly by Node) and elan.

```sh
cd frontend && npm install && cd ..
lake build
node --input-type=module -e "import {mergeSort} from './Examples/mergeSort.ts'; console.log(mergeSort([3, 1, NaN, 2, 0]))"
```
