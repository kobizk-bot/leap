export class Dice {
  private rolls: number[] = []

  /**
   * @requires this.rolls.length < 4294967295
   * @ensures same(this.rolls, [...old(this.rolls), result])
   */
  roll(): number {
    const r = Math.random()
    this.rolls.push(r)
    return r
  }

  /** @spec */
  count(): number {
    return this.rolls.length
  }
}

/** @ensures result === 0 || result !== 0 */
export function pick(): number {
  return Math.random()
}
