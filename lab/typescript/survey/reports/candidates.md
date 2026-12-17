# Fifteen verification candidates

These are proposed functional specifications for unmodified pinned source. Stage diagnostics below come from the dependency probes. Requirements name semantic and proof ingredients, including capabilities the pipeline supports. Link generation alone does not establish these properties. The order emphasizes reusable proof machinery and informative invariants, rather than claiming all candidates are close to automatic verification.

## 1. thealgorithms: mergeSort

[Pinned source](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/merge_sort.ts#L18). Near-term reference algorithm; compare its merge implementation with the repository's verified merge sort.

Property: The output is a sorted permutation of the input under NoNaN; lengths and multiplicities are preserved for all inputs.

Needs: Array allocation at a computed capacity, indexed writes with post-increment, three sequential merge loops, initialized-prefix and partition invariants, recursive slice-size decrease, and frame proofs for fresh output. Keep the existing binary64 order, including signed zero and infinities.

Measured first blocker: typechecker / Type features and typing restrictions: type 'typeof Array' is not a function type

## 2. thealgorithms: QuickSort

[Pinned source](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/sorts/quick_sort.ts#L61). High-value ownership and partition benchmark; investigate the decrement-before-read scan at the left boundary before asserting total in-bounds access.

Property: In-place sorting preserves the multiset and the array outside the selected interval; partition establishes pivot separation.

Needs: Arrow/default-parameter declarations, Math.random host contract, indexed swaps, effectful comparisons, nested loops and interval recursion. Require valid interval bounds and NoNaN; model random pivot choice as a bounded result and prove every permitted pivot works.

Measured first blocker: typechecker / Bounds, narrowing and safe typing: 'pivot': type 'number | undefined' is not assignable to type 'number'

## 3. thealgorithms: binarySearchIterative

[Pinned source](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/search/binary_search.ts#L17). Small code with substantial numeric and interval obligations; its loop reads array[middle] before testing start <= end.

Property: Under sortedness, a valid search interval and NoNaN, a returned index contains the target and null means it is absent from the interval.

Needs: Arrow/default/union results, mutable argument variables, shifts and signed bounds, a shrinking interval measure, and bounds-aware short-circuit reads. The midpoint uses ToInt32 via >>, so bound start + end below 2^31 or prove the exact machine-number behavior.

Measured first blocker: typechecker / Bounds, narrowing and safe typing: operator cannot be applied to types 'number' and 'number | undefined'

## 4. thealgorithms: dijkstra

[Pinned source](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/graph/dijkstra.ts#L13). Longer-term integration target; joins module, heap and graph correctness.

Property: Distances equal shortest-path costs, with Infinity exactly for unreachable vertices, under valid vertices and nonnegative bounded integer edge weights.

Needs: Imports, PriorityQueue class invariants and key-index bijection, tuple/nested arrays, captured forEach callbacks, indexed mutation and a global progress argument. Bound path sums for exact Number addition. The code queues [child, weight], not [child, new_distance], so justify a label-correcting invariant or find a counterexample before using a settled-vertex Dijkstra proof.

Measured first blocker: typedFrontend / Classes and object invariants: classes are unsupported in typed code

## 5. thealgorithms: bellmanFord

[Pinned source](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/graph/bellman_ford.ts#L12). Strong optimality specification without a heap dependency.

Property: Return shortest distances or report a reachable negative cycle, with unreachable vertices represented by Infinity.

Needs: Nested tuple arrays, Array.fill allocation, arrow/union results, nested for/for-of loops, indexed writes and edge-relaxation invariants. Assume valid vertices and exact bounded integer path sums, and state reachable-negative-cycle behavior rather than rejecting cycles disconnected from the source.

Measured first blocker: typechecker / Type features and typing restrictions: type 'typeof Array' is not a function type

## 6. thealgorithms: knapsack

[Pinned source](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/dynamic_programming/knapsack.ts#L12). A dynamic-programming invariant and optimality benchmark; positive weights avoid the zero-capacity initialization corner case.

Property: The result is the maximum total value among subsets of the items whose total weight is at most capacity.

Needs: Array.fill/map initialization with a callback, nested arrays and indexed writes, nested loops, exceptions and Math.max. Use positive integer weights, nonnegative integer capacity, equal input lengths and exact bounded sums; prove each table cell is optimal for its item prefix and capacity.

Measured first blocker: typechecker / Declaration forms and explicit signatures: 'new' of 'Array' is unsupported in typed code

## 7. thealgorithms: MinHeap.insert

[Pinned source](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/data_structures/heap/heap.ts#L138). Foundational data-structure proof feeding priority queues and graph algorithms.

Property: Insertion preserves the heap-order representation invariant and adds exactly one element to the represented multiset.

Needs: Inherited methods and this, generic comparator contract, private/protected store fields, ownership of the backing array, push/swap effects, a parent-index decrease and a bubble-up path invariant. Specify comparator order laws explicitly and allow duplicate priorities.

Measured first blocker: typedFrontend / Classes and object invariants: classes are unsupported in typed code

## 8. thealgorithms: MinHeap.extract

[Pinned source](https://github.com/TheAlgorithms/TypeScript/blob/19b4ced86c99815f142d4a46a028f55487b8038a/data_structures/heap/heap.ts#L138). Confirmed bug-finding target: inserting [0, 0, 1] and extracting three times returns [0, 1, 0] at the pinned commit under Node 26.12.1. A universal heap theorem requires a source fix; empty extraction is also outside the proposed precondition.

Property: On a nonempty valid heap, return a minimal element and preserve heap order while removing exactly that occurrence.

Needs: Class/ownership support, pop and indexed swaps, shrinking-array typing, child-index bounds and sink-down invariants. The loop uses truthiness of child values rather than child-index bounds; check zero-valued children with executable counterexamples before attempting a universal theorem.

Measured first blocker: typedFrontend / Classes and object invariants: classes are unsupported in typed code

## 9. es-toolkit: chunk

[Pinned source](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/array/chunk.ts#L24). Best compact production target for generic arrays, length bounds and reconstruction.

Property: For positive integer size, flattening the chunks reconstructs the input; every nonfinal chunk has the requested size and the final chunk has size in 1..size for nonempty input.

Needs: Parametric readonly element arrays and nested results, Number.isInteger, Error/throw, Array allocation, Math.ceil, multiplication/division and header-loop scope. Prove slice-interval coverage and capacity/rounding bounds; include an empty-input branch and explicit resource limits.

Measured first blocker: typechecker / Type features and typing restrictions: type 'typeof Array' is not a function type

## 10. es-toolkit: sortedIndex

[Pinned source](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/compat/array/sortedIndex.ts#L53). Production binary-search invariant with a useful bounded numeric first theorem.

Property: For a sorted dense NoNaN number array, return the least valid insertion index preserving sortedness; the result lies in 0..length.

Needs: Module imports, overloads, ArrayLike/nullable types, type predicates and assertions, interval loops and >>> arithmetic. Separate the bounded numeric fast path from the general sortedIndexBy callback/order semantics, preserving null, undefined, NaN and Symbol handling when broadening the theorem.

Measured first blocker: typedFrontend / Built-ins and method contracts: type 'ArrayLike<T>' from the standard library is unsupported in typed code

## 11. es-toolkit: partition

[Pinned source](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/array/partition.ts#L56). A focused higher-order and stable-subsequence benchmark.

Property: The two outputs are stable complementary subsequences, jointly preserving every input occurrence exactly once and matching the callback's truthiness decisions.

Needs: Overloads/type predicates, parametric arrays, callback contracts, tuple results, two fresh accumulators and a header-loop invariant. Require a total deterministic predicate with no mutation of the input or captured relevant state for a pure extensional partition theorem; otherwise specify the actual callback trace.

Measured first blocker: generator / Declaration forms and explicit signatures: verification requires named function declarations, const arrows, classes, imports, interfaces and type aliases

## 12. es-toolkit: unzip

[Pinned source](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/array/unzip.ts#L17). Rich round-trip and matrix-bounds target that exercises realistic type-level APIs.

Property: On a rectangular nonempty matrix, double transpose reconstructs the matrix; ragged inputs are transposed with undefined padding and explicit output dimensions.

Needs: Constrained variadic tuple generics, mapped/indexed-access types and assertions, nested arrays, hole-filling allocation, multiple/nested loops, and initialized-cell plus dimension invariants. State the nonempty/rectangular assumptions precisely: an empty row width loses the number of rows on double transpose.

Measured first blocker: typedFrontend / Type features and typing restrictions: mapped types are unsupported in typed code

## 13. es-toolkit: difference

[Pinned source](https://github.com/toss/es-toolkit/blob/c70e15eab45a4b6e34a3c29041ded945266a20d7/src/array/difference.ts#L23). Compact benchmark for reusable collection and callback specifications.

Property: The result is the stable subsequence of the first array whose values are absent from the second under SameValueZero, preserving duplicates of retained values.

Needs: Generic readonly arrays, Set constructor/has specifications, Array.filter callback links, collection ownership and a subsequence invariant. Preserve NaN membership and +0/-0 equality instead of silently using strict equality or mathematical sets that discard duplicates.

Measured first blocker: typedFrontend / Map and Set: type 'Set<T>' from the standard library is unsupported in typed code

## 14. scure-base: base58.decode

[Pinned source](https://github.com/paulmillr/scure-base/blob/aa43a49a52dee13a9f431096cfba9b4f3b345dbc/index.ts#L856). Production byte-codec round trip with nontrivial representation and exact-integer bounds.

Property: decode(encode(bytes)) equals the original bytes, including every leading zero byte; valid canonical strings also satisfy encode(decode(text)) = text within documented resource bounds.

Needs: Ambient-declaration erasure with explicit TextDecoder host contracts, typed-array semantics and view ownership, codec object/factory closures, composed callback contracts, constrained/conditional types, alphabet validation, Array/Uint8Array built-ins and nested radix-conversion loops. Prove carry/digit bounds for grouped base-58 arithmetic and preserve leading-zero counts.

Measured first blocker: typedFrontend / Type features and typing restrictions: conditional types are unsupported in typed code

## 15. scure-base: bech32.decode

[Pinned source](https://github.com/paulmillr/scure-base/blob/aa43a49a52dee13a9f431096cfba9b4f3b345dbc/index.ts#L1258). Highest-value long-term codec target; supports a parallel Bech32m theorem with its distinct constant.

Property: Decode after encode recovers valid 5-bit words and the lowercase human-readable prefix, obeys length/case restrictions, and validates the BIP-173 checksum.

Needs: The byte-codec foundation plus bitwise Number rules, 30-bit polymod invariants, regular-expression/case-folding specifications, string methods, optional limits, overloaded generic signatures and factory-returned records. Checksum acceptance needs a polynomial theorem; do not infer cryptographic collision resistance or arbitrary corruption detection from a round-trip proof.

Measured first blocker: typedFrontend / Type features and typing restrictions: conditional types are unsupported in typed code
