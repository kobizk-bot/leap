/** @invariant this.count >= 0 */
export class Counter {
  private count = 0
  private on = true
  private seen: number[] = []
  private step: number

  /** @ensures this.count === 0 && this.on && this.seen.length === 0 && same(this.step, step) */
  constructor(step: number) {
    this.step = step
  }

  /**
   * @requires this.count < 9007199254740991 && this.seen.length < 4294967295
   * @ensures this.count === old(this.count) + 1 && same(this.seen, [...old(this.seen), this.step])
   */
  tick(): void {
    this.count = this.count + 1
    this.seen.push(this.step)
  }
}

export class Edges {
  private edges: [number, number][] = []
  private total = 0.5

  /**
   * @requires this.edges.length < 4294967295
   * @ensures this.edges.length === old(this.edges).length + 1
   */
  add(e: [number, number]): void {
    this.edges.push(e)
  }

  /** @spec */
  size(): number {
    return this.edges.length
  }
}
