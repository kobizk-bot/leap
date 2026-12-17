# `dijkstra` keys its queue by edge weight, not distance, and can take exponential time

Affected: `graph/dijkstra.ts` at commit `19b4ced86c99815f142d4a46a028f55487b8038a`.

## Reproduction

```ts
import { dijkstra } from './dijkstra'
import { PriorityQueue } from '../data_structures/heap/heap'

const extracted: number[] = []
const extract = PriorityQueue.prototype.extract
PriorityQueue.prototype.extract = function () {
  const entry = extract.call(this)
  extracted.push(entry[0])
  return entry
}

console.log(dijkstra([[[1, 2], [2, 3]], [[3, 2]], [[3, 0]], []], 0)) // [0, 2, 3, 3]
console.log(extracted) // [0, 1, 3, 2, 3]: vertex 3 is extracted at distance 4, then again at 3
```

The distances are right, but vertex 3 leaves the queue before its distance is final and comes back later. On larger graphs this repeats at every level. The graph with stages `i = 1, …, k`, where stage `i` with `s = 2^(k - i)` adds vertices `p`, `q`, `y` and the edges `x → p` (weight `2s`), `p → y` (`2s`), `x → q` (`3s`) and `q → y` (`0`), `x` being the previous stage's `y` (vertex 0 for the first), has `3k + 1` vertices and `4k` edges. From vertex 0, `dijkstra` extracts `2^(k + 2) - 3` times: 4,093 extractions for `k = 10` (31 vertices, 40 edges), 65,533 for `k = 14` (43 vertices, 56 edges). The documented complexity is `O((V + E) log V)`.

## Cause

The loop relaxes an edge with

```ts
priorityQueue.increasePriority(child, [child, weight])
```

so the priority of `child` is the weight of the last edge that lowered its distance, not the distance itself. Dijkstra's algorithm extracts vertices in the order of their distances: the extracted vertex then has its final distance, and it is never lowered again, so each vertex leaves the queue once. Ordered by edge weights, a vertex can be extracted while a shorter path to it is still undiscovered. When that path lowers its distance, `increasePriority` finds no position for it (`extract` set its key to `-1`) and inserts it again, and everything reachable from it is relaxed again.

The results stay correct: every lowered distance puts its vertex back in the queue, so the loop only ends when no edge can lower a distance, and with non-negative weights it ends. It is a label-correcting search whose number of iterations is not bounded by the number of vertices. In the family above, stage `i` reaches `y` first through `p`, at a cost `s` higher than through `q`, because the priority `3s` of `q` exceeds the priority `2s` of `p` and of every edge after it. Each time the distance of a stage's `x` drops, its `y` is extracted twice, and so the extractions double from stage to stage.

## Fix

Key the queue by the new distance:

```ts
priorityQueue.increasePriority(child, [child, new_distance])
```

With this change the reproduction extracts `[0, 1, 2, 3]`, and the family extracts each of its `3k + 1` vertices once.

## How it was found

Dijkstra's algorithm and the `PriorityQueue` it uses were verified with leap's TypeScript verifier ([README](README.md#graphs)). The loop's measure, a `@decreases` tag, is twice the number of vertices without a distance plus the size of the queue: a vertex without a distance enters the queue once, and with the fix leaves it once, so every iteration lowers the measure. With the original call, the obligation that the function terminates (`dijkstra.returns`) is refuted: on the graph above the iteration that extracts vertex 2 inserts vertex 3 again without lowering the measure, and a kernel-checked proof shows that the model does not return there. With the fix, every obligation is proved, and the returned distances are the least costs of walks from the start, `Infinity` for the unreachable vertices, for non-negative integer weights whose sums are exact in binary64.
