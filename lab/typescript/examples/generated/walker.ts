interface Position {
  x: number
  y: number
}

/** @invariant this.moves >= 0 */
export class Walker {
  private at: Position = { x: 0, y: 0 }
  private moves = 0

  /**
   * @requires this.moves < 9007199254740991
   * @ensures same(this.at.y, old(this.at.y)) && this.moves === old(this.moves) + 1
   */
  stepX(dx: number): void {
    this.at.x = this.at.x + dx
    this.moves = this.moves + 1
  }

  /** @spec */
  get x(): number {
    return this.at.x
  }
}
