/**
 * This is an array-based implementation of a Queue.
 * A Queue is a data structure that follows the FIFO (First In First Out) principle.
 * It means that the first element that was added to the queue will be the first one to be removed.
 * The time complexity of the operations is O(n).
 */
import { Queue } from './queue'
export class ArrayQueue implements Queue<number> {
  private queue: number[] = []

  /**
   * Returns the number of items in the queue.
   *
   * @returns {number} The number of items in the queue.
   * @spec
   */
  length(): number {
    return this.queue.length
  }

  /**
   * Checks if the queue is empty.
   *
   * @returns {boolean} Whether the queue is empty or not.
   * @spec
   */
  isEmpty(): boolean {
    return this.queue.length === 0
  }

  /**
   * Adds an item to the queue.
   *
   * @param item The item being added to the queue.
   * @requires this.queue.length < 4294967295
   * @ensures same(this.queue, [...old(this.queue), item])
   */
  enqueue(item: number): void {
    this.queue.push(item)
  }

  /**
   * Removes an item from the queue and returns it.
   *
   * @throws Queue Underflow if the queue is empty.
   * @returns The item that was removed from the queue.
   * @requires this.queue.length > 0
   * @ensures same([result, ...this.queue], old(this.queue))
   */
  dequeue(): number {
    if (this.isEmpty()) {
      throw new Error('Queue Underflow')
    }

    return this.queue.shift() as number
  }

  /**
   * Returns the item at the front of the queue.
   *
   * @returns The item at the front of the queue or null if the queue is empty.
   * @ensures this.queue.length === 0 ? result === null : result !== null && same(result, this.queue[0])
   */
  peek(): number | null {
    if (this.isEmpty()) {
      return null
    }

    return this.queue[0]
  }
}
