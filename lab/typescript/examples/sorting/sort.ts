import { insert, isSorted } from './insert.ts';

/**
 * @ensures permutation(result, xs)
 * @ensures !forall(i, i < xs.length, !Number.isNaN(xs[i])) || isSorted(result)
 */
export function sort(xs: number[]): number[] {
  if (xs.length === 0) return [];
  const [head, ...tail] = xs;
  return insert(head, sort(tail));
}
