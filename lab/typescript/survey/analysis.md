# Interpreting the pinned survey

The [coverage report](reports/coverage.md) separates complete original modules, callable exports in those modules, and dependency-closure probes. Its ranked failures are measured first errors. Its exposure estimates identify source surfaces worth extending; they do not simulate extensions or prove that removing one blocker produces a checked link.

## Source compatibility is an independent gate

es-toolkit uses `.ts` import specifiers throughout its source tree. The frontend discovers its tsconfig and uses the project's import-extension setting, module resolution and libraries, and translates the module graph a file imports; `verify_ts` verifies a module against the verified modules it imports, which the survey verifies first. Stripping imports would change the program and invalidate the coverage claim. The [stage summary](reports/README.md) ranks the current first diagnostics and records accepted callable probes at every stage.

The frontend erases overload signatures and translates their implementation. Function discovery counts the implementation once and preserves its declaration dependencies in the probe. TypeScript's strict checking and the sound typing layer are distinct gates: sound-checker failures around absent array elements, mutable-array invariance, shadowing and library contracts remain meaningful even when the TypeScript compiler accepts the program.

## The first useful generator slice

Module-bound `const` arrows with expression or block bodies have generated models, contracts and deep semantic links. Primitive result signatures can be inferred. Function-valued expressions beyond this form and module constants need rules preserving initialization and closure identity. The current generator ranking in [the summary](reports/README.md) separates these declaration limits from the body features exposed after a declaration is admitted.

String section and ASCII case-conversion calls compose in receivers, concatenations and comparisons. String lengths can measure loops and recursive calls; Hamming distance exercises a string loop and a local export of its module arrow. The universal contracts of the unmodified `lowerFirst` and `upperFirst` functions specify the exact first-code-unit change and preservation of the suffix and length. Remaining string and collection methods need links to their deep built-ins, with the built-ins' supported domains reflected in termination preconditions. TheAlgorithms' merge sort also exercises a distinct allocation gap: its recursive divide allocates a fixed-capacity array and fills it through post-incremented writes in three loops. A generated model must represent initialization and write ownership rather than treating holes as valid elements.

## Generic collections need connected work across layers

For es-toolkit, a reusable extension should connect parametric readonly arrays, nested array results, header loops, and contracts for callbacks and built-ins. `chunk`, `partition`, `unzip` and `difference` test progressively richer properties: reconstruction and lengths, stable subsequences, dimensions and round trips, then SameValueZero membership with duplicate preservation. Their full API signatures also exercise overloads, predicates, mapped types and assertions. Erasing these annotations without representation proofs would bypass the sound typing layer.

The interpreter already has Map, Set, classes and closures. Their survey counts therefore point substantially to missing typing contracts, reusable program-logic specifications and generated models, rather than a need to reimplement those entire runtime features. Class methods additionally need a persistent representation invariant and compositional effects on their backing storage. Array-shrinking methods require invalidation of stale bounds facts; merely adding a method name to the library is insufficient.

## Byte codecs form a separate extension program

scure-base is a useful production counterweight to sorting and utility collections: its codecs expose round trips, canonicality, leading-zero preservation, length bounds and checksum validation. Its one source module exports many codec methods produced by factories, so those callable counts share implementations and declaration-closure probes. A method count is an API-surface count, not an independent implementation count.

scure-base's ambient `declare` declarations erase, and its project configuration resolves through the locked `@paulmillr/jsbt` package. Its callable probes encounter a regular-expression literal before translation reaches the byte/string conversion APIs. The deeper typed-array, closure and bitwise requirements are source-based estimates. Erasing an ambient declaration does not supply a runtime binding or justify an unchecked `any` in the sound typing layer.

Typed arrays require runtime semantics for buffers, conversions and aliased views, sound storage and method types, and byte-vector shallow representations. Factory closures and composed codecs require higher-order contracts. Radix conversion additionally needs carry/digit bounds, exact multiplication/division reasoning and nested-loop measures. Bech32 adds bounded bitwise arithmetic, prefix/case validation and a polynomial checksum invariant. A round-trip theorem does not establish collision resistance or arbitrary corruption detection.

## Numeric claims must match JavaScript

The reference Number model is binary64, so floating-point syntax is not by itself an unsupported-semantics diagnosis. The generator admits a narrower arithmetic language and models some lengths and counters as integers under explicit exactness obligations. Numeric exposure in the survey counts multiplication, division, remainder, shifts and non-safe-integer literals; it does not prove that a particular execution leaves the safe-integer range.

For shortest paths and dynamic programming, bounded integer inputs and path/value sums provide a concrete first specification whose Number arithmetic agrees with integer arithmetic. For the binary-search candidate, the signed `>> 1` midpoint needs a bound on the sum of endpoints, beyond the usual assertion that array indices are nonnegative. For general floating-point functions, prove properties of the actual binary64 result or give an explicit numerical-error specification.

## Candidate theorems are hypotheses to investigate

The pinned heap implementation provides a concrete counterexample: inserting `[0, 0, 1]` into `MinHeap` and extracting three times produces `[0, 1, 0]` under Node 26.12.1. Its sink-down condition tests child-value truthiness. A general extraction theorem needs a source correction as well as class/ownership support. The [candidate report](reports/candidates.md) records that evidence instead of presenting the intended heap invariant as an established property.

The Dijkstra implementation inserts `[child, weight]` rather than the accumulated distance into its priority queue. A conventional settled-vertex proof cannot simply be copied onto that code: investigate the actual label-correcting behavior and the queue's update policy. QuickSort's decrement-before-read partition scan and binary search's read-before-interval-test likewise need specifications of their actual boundary behavior. These candidates can expose algorithmic defects or missing preconditions as well as limitations of automatic link generation.
