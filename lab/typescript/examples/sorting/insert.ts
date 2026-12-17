/** @spec */
export function isSorted(xs: number[]): boolean {
  if (xs.length === 0) return true;
  const [head, ...tail] = xs;
  return isSortedFrom(head, tail);
}

/** @spec */
function isSortedFrom(x: number, xs: number[]): boolean {
  if (xs.length === 0) return true;
  const [head, ...tail] = xs;
  if (x <= head) return isSortedFrom(head, tail);
  return false;
}

/**
 * @requires xs.length < 4294967295
 * @ensures permutation(result, [x, ...xs])
 * @ensures !(!Number.isNaN(x) && forall(i, i < xs.length, !Number.isNaN(xs[i])) && isSorted(xs)) || isSorted(result)
 */
export function insert(x: number, xs: number[]): number[] {
  if (xs.length === 0) return [x];
  const [head, ...tail] = xs;
  return x <= head ? [x, ...xs] : [head, ...insert(x, tail)];
}
