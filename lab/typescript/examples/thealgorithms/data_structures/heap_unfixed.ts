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
 */
/**
 * @invariant forall(i, 2 * i + 1 < this.heap.length, this.heap[i] <= this.heap[2 * i + 1])
 * @invariant forall(i, 2 * i + 2 < this.heap.length, this.heap[i] <= this.heap[2 * i + 2])
 * @invariant forall(i, i < this.heap.length, !Number.isNaN(this.heap[i]))
 */
export class MinHeap {
  protected heap: number[]

  constructor() {
    this.heap = []
  }

  /**
   * A comparison function. Returns true if a should be the parent of b.
   * @spec
   */
  protected compare(a: number, b: number): boolean {
    return a < b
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
   * @requires this.heap.length < 4294967295 && !Number.isNaN(value)
   * @ensures permutation(this.heap, [...old(this.heap), value])
   */
  public insert(value: number): void {
    this.heap.push(value)
    this.bubbleUp(this.heap.length - 1)
  }

  /**
   * @requires this.heap.length > 0
   * @ensures permutation([...this.heap, result], old(this.heap))
   * @ensures forall(i, i < this.heap.length, result <= this.heap[i])
   */
  public extract(): number {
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
    ;[this.heap[a], this.heap[b]] = [this.heap[b], this.heap[a]]
  }

  /**
   * Restores the heap order after `this.heap[index]` may have become smaller than its ancestors.
   * @noinvariant
   * @requires index < this.heap.length
   * @requires forall(i, 2 * i + 1 < this.heap.length && 2 * i + 1 !== index, this.heap[i] <= this.heap[2 * i + 1])
   * @requires forall(i, 2 * i + 2 < this.heap.length && 2 * i + 2 !== index, this.heap[i] <= this.heap[2 * i + 2])
   * @requires forall(p, 2 * p + 1 === index || 2 * p + 2 === index, forall(c, c < this.heap.length && (c === 2 * index + 1 || c === 2 * index + 2), this.heap[p] <= this.heap[c]))
   * @requires forall(i, i < this.heap.length, !Number.isNaN(this.heap[i]))
   * @ensures forall(i, 2 * i + 1 < this.heap.length, this.heap[i] <= this.heap[2 * i + 1])
   * @ensures forall(i, 2 * i + 2 < this.heap.length, this.heap[i] <= this.heap[2 * i + 2])
   * @ensures forall(i, i < this.heap.length, !Number.isNaN(this.heap[i]))
   * @ensures permutation(this.heap, old(this.heap))
   */
  protected bubbleUp(index: number): void {
    let parentIndex = 0

    /**
     * @invariant index < this.heap.length
     * @invariant forall(i, 2 * i + 1 < this.heap.length && 2 * i + 1 !== index, this.heap[i] <= this.heap[2 * i + 1])
     * @invariant forall(i, 2 * i + 2 < this.heap.length && 2 * i + 2 !== index, this.heap[i] <= this.heap[2 * i + 2])
     * @invariant forall(p, 2 * p + 1 === index || 2 * p + 2 === index, forall(c, c < this.heap.length && (c === 2 * index + 1 || c === 2 * index + 2), this.heap[p] <= this.heap[c]))
     * @invariant forall(i, i < this.heap.length, !Number.isNaN(this.heap[i]))
     * @invariant permutation(this.heap, old(this.heap))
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
   * @requires forall(i, 2 * i + 1 < this.heap.length && i !== 0, this.heap[i] <= this.heap[2 * i + 1])
   * @requires forall(i, 2 * i + 2 < this.heap.length && i !== 0, this.heap[i] <= this.heap[2 * i + 2])
   * @requires forall(i, i < this.heap.length, !Number.isNaN(this.heap[i]))
   * @ensures forall(i, 2 * i + 1 < this.heap.length, this.heap[i] <= this.heap[2 * i + 1])
   * @ensures forall(i, 2 * i + 2 < this.heap.length, this.heap[i] <= this.heap[2 * i + 2])
   * @ensures forall(i, i < this.heap.length, !Number.isNaN(this.heap[i]))
   * @ensures permutation(this.heap, old(this.heap))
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
     * @invariant forall(i, 2 * i + 1 < this.heap.length && i !== index, this.heap[i] <= this.heap[2 * i + 1])
     * @invariant forall(i, 2 * i + 2 < this.heap.length && i !== index, this.heap[i] <= this.heap[2 * i + 2])
     * @invariant forall(p, 2 * p + 1 === index || 2 * p + 2 === index, forall(c, c < this.heap.length && (c === 2 * index + 1 || c === 2 * index + 2), this.heap[p] <= this.heap[c]))
     * @invariant forall(i, i < this.heap.length, !Number.isNaN(this.heap[i]))
     * @invariant permutation(this.heap, old(this.heap))
     */
    while (this.heap[leftChildIndex] || this.heap[rightChildIndex]) {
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
}
