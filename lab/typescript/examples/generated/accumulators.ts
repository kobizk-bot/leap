/** @ensures result === xs.length * 3 */
export function accumulators(xs: number[]): number {
  const left: number[] = [];
  const right: number[] = [];
  let i = 0;
  let count = 0;
  let total: number = 0;
  /** @invariant i <= xs.length && left.length === i && right.length === i && count === i */
  while (i < xs.length) {
    left.push(xs[i]);
    right.push(xs[i]);
    total += xs[i];
    count += 1;
    i += 1;
  }
  return left.length + right.length + count;
}
