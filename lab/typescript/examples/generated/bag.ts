/** @invariant this.count === this.items.length */
export class Bag {
  private items: number[] = []
  private count = 0

  /** @ensures this.items.length === 0 */
  constructor() {}

  /**
   * @requires this.items.length < 4294967295
   * @ensures same(this.items, [...old(this.items), x])
   */
  add(x: number): void {
    this.items.push(x)
    this.count = this.count + 1
  }

  /** @spec */
  get size(): number {
    return this.items.length
  }

  /** @spec */
  isEmpty(): boolean {
    return this.size === 0
  }
}

/**
 * @requires b.size < 4294967294
 * @ensures b.size === old(b.size) + 2
 */
export function addTwice(b: Bag, x: number): void {
  b.add(x)
  b.add(x)
}

/** @ensures result === 2 */
export function twoItems(): number {
  const b = new Bag()
  addTwice(b, 1)
  return b.size
}
