/** @requires xs.length > 0
 * @ensures result === xs.length
 */
export function positive(xs: number[]): number { return xs.length; }

/** @ensures result === xs.length */
export function nested(xs: number[]): number {
  let total = 0;
  /** @invariant i <= xs.length && total === i */
  for (let i = 0; i < xs.length; i++) {
    let count = 0;
    /** @invariant j <= 1 && count === j */
    for (let j = 0; j < 1; j++) {
      if (xs.length > 0) {
        const n = positive(xs);
      }
      count += 1;
    }
    total += count;
  }
  return total;
}
