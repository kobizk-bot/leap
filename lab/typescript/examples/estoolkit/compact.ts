/**
 * Removes falsey values (false, null, 0, -0, 0n, '', undefined, NaN) from an array.
 *
 * @param arr - The input array to remove falsey values.
 * @returns A new array with all falsey values removed.
 *
 * @example
 * compact([0, -0, 0n, 1, false, 2, '', 3, null, undefined, 4, NaN, 5]);
 * Returns: [1, 2, 3, 4, 5]
 *
 * @ensures same(result, arr.filter(x => x !== 0 && !Number.isNaN(x)))
 */
export function compact(arr: readonly number[]): number[] {
  const result: number[] = [];

  /** @invariant i <= arr.length && same(result, arr.slice(0, i).filter(x => x !== 0 && !Number.isNaN(x))) */
  for (let i = 0; i < arr.length; i++) {
    const item = arr[i];
    if (item) {
      result.push(item);
    }
  }

  return result;
}
