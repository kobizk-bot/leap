# `Heap.extract` breaks the heap order when a child's value is `0`

Affected: `data_structures/heap/heap.ts` at commit `19b4ced86c99815f142d4a46a028f55487b8038a`, the abstract `Heap` and therefore `MinHeap`, `MaxHeap` and `PriorityQueue`.

## Reproduction

```ts
import { MinHeap, MaxHeap } from './heap'

const min = new MinHeap<number>()
for (const x of [0, 0, 1]) min.insert(x)
const out: number[] = []
while (!min.isEmpty()) out.push(min.extract())
console.log(out) // [0, 1, 0], expected [0, 0, 1]

const max = new MaxHeap<number>()
for (const x of [1, 0, -1]) max.insert(x)
const out2: number[] = []
while (!max.isEmpty()) out2.push(max.extract())
console.log(out2) // [1, -1, 0], expected [1, 0, -1]
```

After the first `extract` the min-heap's array is `[1, 0]`: the root `1` is above its smaller child `0`, and the next `extract` returns `1`.

## Cause

`sinkDown` decides whether the current node still has children by the values stored at the children's indices:

```ts
while (this.heap[leftChildIndex] || this.heap[rightChildIndex]) {
```

A child whose value is falsy is treated as missing: `0`, `-0` and `NaN` for numbers, and `''`, `false`, `null` or `undefined` for other element types. In the example, `extract` moves the last element `1` to the root of `[0, 0, 1]` and pops, leaving `[1, 0]`; `this.heap[1]` is `0`, `this.heap[2]` is `undefined`, so the loop body never runs and the root is not sunk.

`check()` does not notice the broken order, for the same reason: `_check` tests `this.heap[leftChildIndex] && !this.isRightlyPlaced(leftChildIndex, index)`, which skips a child whose value is falsy, so `check()` passes on `[1, 0]`.

## Fix

Test the child's index instead of its value:

```ts
while (leftChildIndex < this.size()) {
```

`getChildIndexToSwap` already handles a missing right child, through `rightChildIndex >= this.size()`. With this change the example extracts `[0, 0, 1]` and `[1, 0, -1]`. The same truthiness test in `_check` (`if (!this.heap[index]) return` and `this.heap[leftChildIndex] && ...`) would compare indices with `this.size()` in the same way.

A related point: `_check` compares with the strict comparator, so it throws for a valid heap with equal parent and child: after `insert(1)` twice, `check()` throws `Heap does not adhere to heap invariant`.

## How it was found

The heap was verified with leap's TypeScript verifier ([README](README.md#data-structures)). Its contract states the heap order as the class invariant and `sinkDown`'s postcondition. With the original loop condition, `#ts_check` finds the counterexample `{heap: [1, 0]}` to `sinkDown`'s postcondition, and a kernel-checked proof refutes the postcondition at that input. With the fix, every obligation is proved: the constructor establishes the invariant, `insert` and `extract` preserve it, `insert` adds its value to the multiset of elements, and `extract` removes and returns a smallest element.
