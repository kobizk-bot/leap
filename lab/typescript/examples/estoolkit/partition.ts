/**
 * Splits an array into two groups based on a predicate function.
 *
 * This function takes an array and a predicate function. It returns a tuple of two arrays:
 * the first array contains elements for which the predicate function returns true, and
 * the second array contains elements for which the predicate function returns false.
 *
 * @param arr - The array to partition.
 * @param isInTruthy - A predicate function that determines
 * whether an element should be placed in the truthy array. An element is placed in the truthy
 * array when the function returns a truthy value. The function is called with each
 * element of the array and its index.
 * @returns A tuple containing two arrays: the first array contains elements for
 * which the predicate returned a truthy value, and the second array contains elements for which the
 * predicate returned a falsy value.
 *
 * @example
 * const array = [1, 2, 3, 4, 5];
 * const isEven = x => x % 2 === 0;
 * const [even, odd] = partition(array, isEven);
 * // even will be [2, 4], and odd will be [1, 3, 5]
 *
 * @ensures same(result[0], arr.filter((x, i) => isInTruthy(x, i, arr)))
 * @ensures same(result[1], arr.filter((x, i) => !isInTruthy(x, i, arr)))
 */
export function partition(
  arr: readonly number[],
  isInTruthy: (value: number, index: number, array: readonly number[]) => boolean
): [truthy: number[], falsy: number[]] {
  const truthy: number[] = [];
  const falsy: number[] = [];

  /**
   * @invariant i <= arr.length && truthy.length + falsy.length === i &&
   *   same(truthy, arr.slice(0, i).filter((x, j) => isInTruthy(x, j, arr))) &&
   *   same(falsy, arr.slice(0, i).filter((x, j) => !isInTruthy(x, j, arr)))
   */
  for (let i = 0; i < arr.length; i++) {
    const item = arr[i];
    if (isInTruthy(item, i, arr)) {
      truthy.push(item);
    } else {
      falsy.push(item);
    }
  }

  return [truthy, falsy];
}
