/** @ensures same(result, xs.toReversed()) */
export function reverse(xs: number[]): number[] {
  if (xs.length === 0) return [];
  const [head, ...tail] = xs;
  return [...reverse(tail), head];
}
