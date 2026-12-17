/**
 * @requires forall(i, i < xs.length, pred(xs[i]))
 * @ensures result === xs.length
 */
export function countAll(xs: readonly number[], pred: (x: number) => boolean): number {
  let n = 0;
  /** @invariant i <= xs.length && n === i */
  for (let i = 0; i < xs.length; i++) {
    if (pred(xs[i])) {
      n += 1;
    }
  }
  return n;
}

/**
 * @requires forall(i, i < xs.length, xs[i] > bound)
 * @ensures result === xs.length
 */
export function countAbove(xs: readonly number[], bound: number): number {
  return countAll(xs, x => x > bound);
}
