/**
 * A heap is a complete binary tree
 * In a complete binary tree each level is filled before lower levels are added
 * Each level is filled from left to right
 *
 * In a (min|max) heap the value of every node is (less|greater) than that of its children
 *
 * The heap is often implemented using an array structure.
 * In the array implementation, the relationship between a parent index and its two children
 * are ((parentindex * 2) + 1) and ((parentindex * 2) + 2)
 *
 * @invariant forall(i, 2 * i + 1 < this.heap.length, this.heap[i][1] <= this.heap[2 * i + 1][1])
 * @invariant forall(i, 2 * i + 2 < this.heap.length, this.heap[i][1] <= this.heap[2 * i + 2][1])
 * @invariant forall(i, i < this.heap.length, !Number.isNaN(this.heap[i][1]))
 * @invariant forall(i, i < this.heap.length, exists(v, v < this.keys.length, same(this.heap[i][0], v)))
 * @invariant forall(v, v < this.keys.length, same(this.keys[v], -1) || exists(i, i < this.heap.length, same(this.keys[v], i)))
 * @invariant forall(v, v < this.keys.length, forall(i, i < this.heap.length, same(this.heap[i][0], v) === same(this.keys[v], i)))
 */
export class PriorityQueue {
  protected heap: [number, number][]
  // Maps from the n'th node to its index within the heap.
  private keys: number[]

  /**
   * @requires exists(n, n < 4294967295, same(num_keys, n))
   * @ensures this.heap.length === 0 && same(this.keys.length, num_keys)
   */
  constructor(num_keys: number) {
    this.heap = []
    this.keys = Array(num_keys).fill(-1)
  }

  /**
   * Maps from element to its index with keys.
   * @spec
   */
  private keys_index(a: [number, number]): number {
    return a[0]
  }

  /**
   * A comparison function. Returns true if a should be the parent of b.
   * @spec
   */
  protected compare(a: [number, number], b: [number, number]): boolean {
    return a[1] < b[1]
  }

  /**
   * Compares the value at parentIndex with the value at childIndex
   * In a maxHeap, the value at parentIndex should be larger than the value at childIndex
   * In a minHeap, the value at parentIndex should be smaller than the value at childIndex
   * @spec
   */
  private isRightlyPlaced(childIndex: number, parentIndex: number): boolean {
    return this.compare(this.heap[parentIndex], this.heap[childIndex])
  }

  /**
   * In a maxHeap, the index with the larger value is returned
   * In a minHeap, the index with the smaller value is returned
   * @spec
   */
  private getChildIndexToSwap(
    leftChildIndex: number,
    rightChildIndex: number
  ): number {
    if (rightChildIndex >= this.size()) {
      return leftChildIndex
    }
    return this.compare(this.heap[leftChildIndex], this.heap[rightChildIndex])
      ? leftChildIndex
      : rightChildIndex
  }

  /**
   * @requires this.heap.length < 4294967295 && !Number.isNaN(value[1])
   * @requires exists(v, v < this.keys.length, same(value[0], v) && same(this.keys[v], -1))
   * @ensures permutation(this.heap, [...old(this.heap), value])
   * @ensures this.keys.length === old(this.keys).length
   */
  public insert(value: [number, number]): void {
    this.keys[this.keys_index(value)] = this.size()
    this.heap.push(value)
    this.bubbleUp(this.heap.length - 1)
  }

  /**
   * @requires this.heap.length > 0
   * @ensures permutation([...this.heap, result], old(this.heap))
   * @ensures forall(i, i < this.heap.length, result[1] <= this.heap[i][1])
   * @ensures this.keys.length === old(this.keys).length
   */
  public extract(): [number, number] {
    // Unmark the highest priority element and set key to zero for the last element in the heap.
    this.keys[this.keys_index(this.heap[0])] = -1
    if (this.size() > 1) {
      this.keys[this.keys_index(this.heap[this.size() - 1])] = 0
    }
    const maxElement = this.heap[0]
    this.heap[0] = this.heap[this.size() - 1]
    this.heap.pop()
    this.sinkDown()
    return maxElement
  }

  /** @spec */
  public size(): number {
    return this.heap.length
  }

  /** @spec */
  public isEmpty(): boolean {
    return this.size() === 0
  }

  /** @spec */
  protected swap(a: number, b: number): void {
    const akey = this.keys_index(this.heap[a])
    const bkey = this.keys_index(this.heap[b])
    ;[this.keys[akey], this.keys[bkey]] = [this.keys[bkey], this.keys[akey]]
    ;[this.heap[a], this.heap[b]] = [this.heap[b], this.heap[a]]
  }

  /**
   * Restores the heap order after `this.heap[index]` may have become smaller than its ancestors.
   * @noinvariant
   * @requires 0 <= index && index < this.heap.length
   * @requires forall(i, 2 * i + 1 < this.heap.length && 2 * i + 1 !== index, this.heap[i][1] <= this.heap[2 * i + 1][1])
   * @requires forall(i, 2 * i + 2 < this.heap.length && 2 * i + 2 !== index, this.heap[i][1] <= this.heap[2 * i + 2][1])
   * @requires forall(p, 2 * p + 1 === index || 2 * p + 2 === index, forall(c, c < this.heap.length && (c === 2 * index + 1 || c === 2 * index + 2), this.heap[p][1] <= this.heap[c][1]))
   * @requires forall(i, i < this.heap.length, !Number.isNaN(this.heap[i][1]))
   * @requires forall(i, i < this.heap.length, exists(v, v < this.keys.length, same(this.heap[i][0], v)))
   * @requires forall(v, v < this.keys.length, same(this.keys[v], -1) || exists(i, i < this.heap.length, same(this.keys[v], i)))
   * @requires forall(v, v < this.keys.length, forall(i, i < this.heap.length, same(this.heap[i][0], v) === same(this.keys[v], i)))
   * @ensures forall(i, 2 * i + 1 < this.heap.length, this.heap[i][1] <= this.heap[2 * i + 1][1])
   * @ensures forall(i, 2 * i + 2 < this.heap.length, this.heap[i][1] <= this.heap[2 * i + 2][1])
   * @ensures forall(i, i < this.heap.length, !Number.isNaN(this.heap[i][1]))
   * @ensures forall(i, i < this.heap.length, exists(v, v < this.keys.length, same(this.heap[i][0], v)))
   * @ensures forall(v, v < this.keys.length, same(this.keys[v], -1) || exists(i, i < this.heap.length, same(this.keys[v], i)))
   * @ensures forall(v, v < this.keys.length, forall(i, i < this.heap.length, same(this.heap[i][0], v) === same(this.keys[v], i)))
   * @ensures permutation(this.heap, old(this.heap))
   * @ensures this.keys.length === old(this.keys).length
   */
  protected bubbleUp(index: number): void {
    let parentIndex = 0

    /**
     * @invariant 0 <= index && index < this.heap.length
     * @invariant forall(i, 2 * i + 1 < this.heap.length && 2 * i + 1 !== index, this.heap[i][1] <= this.heap[2 * i + 1][1])
     * @invariant forall(i, 2 * i + 2 < this.heap.length && 2 * i + 2 !== index, this.heap[i][1] <= this.heap[2 * i + 2][1])
     * @invariant forall(p, 2 * p + 1 === index || 2 * p + 2 === index, forall(c, c < this.heap.length && (c === 2 * index + 1 || c === 2 * index + 2), this.heap[p][1] <= this.heap[c][1]))
     * @invariant forall(i, i < this.heap.length, !Number.isNaN(this.heap[i][1]))
     * @invariant forall(i, i < this.heap.length, exists(v, v < this.keys.length, same(this.heap[i][0], v)))
     * @invariant forall(v, v < this.keys.length, same(this.keys[v], -1) || exists(i, i < this.heap.length, same(this.keys[v], i)))
     * @invariant forall(v, v < this.keys.length, forall(i, i < this.heap.length, same(this.heap[i][0], v) === same(this.keys[v], i)))
     * @invariant permutation(this.heap, old(this.heap))
     * @invariant this.keys.length === old(this.keys).length
     */
    while (index > 0) {
      parentIndex = Math.floor((index - 1) / 2)
      if (this.isRightlyPlaced(index, parentIndex)) break
      this.swap(parentIndex, index)
      index = parentIndex
    }
  }

  /**
   * Restores the heap order after `this.heap[0]` may have become larger than its descendants.
   * @noinvariant
   * @requires forall(i, 2 * i + 1 < this.heap.length && i !== 0, this.heap[i][1] <= this.heap[2 * i + 1][1])
   * @requires forall(i, 2 * i + 2 < this.heap.length && i !== 0, this.heap[i][1] <= this.heap[2 * i + 2][1])
   * @requires forall(i, i < this.heap.length, !Number.isNaN(this.heap[i][1]))
   * @requires forall(i, i < this.heap.length, exists(v, v < this.keys.length, same(this.heap[i][0], v)))
   * @requires forall(v, v < this.keys.length, same(this.keys[v], -1) || exists(i, i < this.heap.length, same(this.keys[v], i)))
   * @requires forall(v, v < this.keys.length, forall(i, i < this.heap.length, same(this.heap[i][0], v) === same(this.keys[v], i)))
   * @ensures forall(i, 2 * i + 1 < this.heap.length, this.heap[i][1] <= this.heap[2 * i + 1][1])
   * @ensures forall(i, 2 * i + 2 < this.heap.length, this.heap[i][1] <= this.heap[2 * i + 2][1])
   * @ensures forall(i, i < this.heap.length, !Number.isNaN(this.heap[i][1]))
   * @ensures forall(i, i < this.heap.length, exists(v, v < this.keys.length, same(this.heap[i][0], v)))
   * @ensures forall(v, v < this.keys.length, same(this.keys[v], -1) || exists(i, i < this.heap.length, same(this.keys[v], i)))
   * @ensures forall(v, v < this.keys.length, forall(i, i < this.heap.length, same(this.heap[i][0], v) === same(this.keys[v], i)))
   * @ensures permutation(this.heap, old(this.heap))
   * @ensures this.keys.length === old(this.keys).length
   */
  private sinkDown(): void {
    let index = 0
    let leftChildIndex = this.getLeftChildIndex(index)
    let rightChildIndex = this.getRightChildIndex(index)
    let childIndexToSwap = 0

    /**
     * @decreases this.heap.length - index
     * @invariant 0 <= index && (index < this.heap.length || this.heap.length === 0)
     * @invariant leftChildIndex === 2 * index + 1 && rightChildIndex === 2 * index + 2
     * @invariant forall(i, 2 * i + 1 < this.heap.length && i !== index, this.heap[i][1] <= this.heap[2 * i + 1][1])
     * @invariant forall(i, 2 * i + 2 < this.heap.length && i !== index, this.heap[i][1] <= this.heap[2 * i + 2][1])
     * @invariant forall(p, 2 * p + 1 === index || 2 * p + 2 === index, forall(c, c < this.heap.length && (c === 2 * index + 1 || c === 2 * index + 2), this.heap[p][1] <= this.heap[c][1]))
     * @invariant forall(i, i < this.heap.length, !Number.isNaN(this.heap[i][1]))
     * @invariant forall(i, i < this.heap.length, exists(v, v < this.keys.length, same(this.heap[i][0], v)))
     * @invariant forall(v, v < this.keys.length, same(this.keys[v], -1) || exists(i, i < this.heap.length, same(this.keys[v], i)))
     * @invariant forall(v, v < this.keys.length, forall(i, i < this.heap.length, same(this.heap[i][0], v) === same(this.keys[v], i)))
     * @invariant permutation(this.heap, old(this.heap))
     * @invariant this.keys.length === old(this.keys).length
     */
    while (leftChildIndex < this.size()) {
      childIndexToSwap = this.getChildIndexToSwap(
        leftChildIndex,
        rightChildIndex
      )
      if (this.isRightlyPlaced(childIndexToSwap, index)) break
      this.swap(childIndexToSwap, index)
      index = childIndexToSwap
      leftChildIndex = this.getLeftChildIndex(index)
      rightChildIndex = this.getRightChildIndex(index)
    }
  }

  /** @spec */
  private getLeftChildIndex(index: number): number {
    return index * 2 + 1
  }

  /** @spec */
  private getRightChildIndex(index: number): number {
    return index * 2 + 2
  }

  /**
   * @requires 0 <= idx && idx < this.keys.length && same(value[0], idx) && !Number.isNaN(value[1]) && this.heap.length < 4294967295
   * @ensures same(old(this.keys[idx]), -1) ? permutation(this.heap, [...old(this.heap), value]) : exists(k, k < old(this.heap).length && same(old(this.heap)[k][0], idx), old(this.heap)[k][1] < value[1] ? permutation(this.heap, old(this.heap)) : permutation([...this.heap, old(this.heap)[k]], [...old(this.heap), value]))
   * @ensures this.keys.length === old(this.keys).length
   */
  public increasePriority(idx: number, value: [number, number]): void {
    if (this.keys[idx] === -1) {
      // If the key does not exist, insert the value.
      this.insert(value)
      return
    }
    const key = this.keys[idx]
    if (this.compare(this.heap[key], value)) {
      // Do not do anything if the value in the heap already has a higher priority.
      return
    }
    // Increase the priority and bubble it up the heap.
    this.heap[key] = value
    this.bubbleUp(key)
  }
}

/**
 * @function dijkstra
 * @description Compute the shortest path from a source node to all other nodes. The input graph is in adjacency list form. It is a multidimensional array of edges. graph[i] holds the edges for the i'th node. Each edge is a 2-tuple where the 0'th item is the destination node, and the 1'th item is the edge weight.
 * @Complexity_Analysis
 * Time complexity: O((V+E)*log(V)). For fully connected graphs, it is O(E*log(V)).
 * Space Complexity: O(V)
 * @param {[number, number][][]} graph - The graph in adjacency list form
 * @param {number} start - The source node
 * @return {number[]} - The shortest path to each node
 * @see https://en.wikipedia.org/wiki/Dijkstra%27s_algorithm
 * @requires 0 <= start && start < graph.length && graph.length < 4294967295
 * @requires exists(W, graph.length * W <= 9007199254740991, forall(u, u < graph.length, forall(j, j < graph[u].length, exists(v, v < graph.length, same(graph[u][j][0], v)) && exists(w, w <= W, same(graph[u][j][1], w)))))
 */
export function dijkstra(
  graph: [number, number][][],
  start: number
): number[] {
  // We use a priority queue to make sure we always visit the closest node. The
  // queue makes comparisons based on path weights.
  const priorityQueue = new PriorityQueue(graph.length)
  priorityQueue.insert([start, 0])
  // We save the shortest distance to each node in `distances`. If a node is
  // unreachable from the start node, its distance is Infinity.
  const distances = Array(graph.length).fill(Infinity)
  distances[start] = 0

  /** @decreases 2 * distances.filter(d => d === Infinity).length + priorityQueue.size() */
  while (priorityQueue.size() > 0) {
    const node = priorityQueue.extract()[0]
    for (const [child, weight] of graph[node]) {
      const new_distance = distances[node] + weight
      if (new_distance < distances[child]) {
        // Found a new shortest path to child node. Record its distance and add child to the queue.
        // If the child already exists in the queue, the priority will be updated. This will make sure the queue will be at most size V (number of vertices).
        priorityQueue.increasePriority(child, [child, new_distance])
        distances[child] = new_distance
      }
    }
  }

  return distances
}
