/**
 * @ensures permutation(result, xs)
 * @ensures !forall(i, i < xs.length, !Number.isNaN(xs[i])) || isSorted(result)
 */
export function mergeSort(xs: number[]): number[] {
  if (xs.length <= 1) return xs;
  const mid = Math.floor(xs.length / 2);
  const left = mergeSort(xs.slice(0, mid));
  const right = mergeSort(xs.slice(mid));
  return merge(left, right);
}

/** @spec */
function isSorted(xs: number[]): boolean {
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
 * @requires left.length + right.length <= 4294967295
 * @ensures permutation(result, [...left, ...right])
 * @ensures !(forall(i, i < left.length, !Number.isNaN(left[i])) && forall(i, i < right.length, !Number.isNaN(right[i])) && isSorted(left) && isSorted(right)) || isSorted(result)
 */
function merge(left: number[], right: number[]): number[] {
  const result: number[] = [];
  let i = 0;
  let j = 0;
  /**
   * @decreases left.length - i + (right.length - j)
   * @invariant permutation([...result, ...left.slice(i), ...right.slice(j)], [...left, ...right])
   * @invariant !(forall(k, k < left.length, !Number.isNaN(left[k])) && forall(k, k < right.length, !Number.isNaN(right[k])) && isSorted(left) && isSorted(right)) || (isSorted(result) && forall(a, a < result.length, forall(b, i <= b && b < left.length, result[a] <= left[b]) && forall(b, j <= b && b < right.length, result[a] <= right[b])))
   */
  while (i < left.length && j < right.length) {
    if (left[i] <= right[j]) {
      result.push(left[i]);
      i++;
    } else {
      result.push(right[j]);
      j++;
    }
  }
  return [...result, ...left.slice(i), ...right.slice(j)];
}
