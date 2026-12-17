/**
 * The numeric fast path of es-toolkit's sortedIndex.
 * @requires array.length <= 2147483647
 * @requires !Number.isNaN(value) && forall(k, k < array.length, !Number.isNaN(array[k]))
 * @requires forall(p, p < array.length, forall(q, p < q && q < array.length, array[p] <= array[q]))
 * @ensures 0 <= result && result <= array.length
 * @ensures forall(k, k < array.length && k < result, array[k] < value)
 * @ensures forall(k, k < array.length && result <= k, value <= array[k])
 */
export function sortedIndex(array: number[], value: number): number {
  let low = 0;
  let high = array.length;
  /**
   * @invariant 0 <= low && low <= high && high <= array.length
   * @invariant forall(k, k < array.length && k < low, array[k] < value)
   * @invariant forall(k, k < array.length && high <= k, value <= array[k])
   */
  while (low < high) {
    const mid = (low + high) >>> 1;
    const compute = array[mid];
    if (compute < value) {
      low = mid + 1;
    } else {
      high = mid;
    }
  }
  return high;
}
