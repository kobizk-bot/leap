/**
 * Creates a duplicate-free version of an array.
 *
 * This function takes an array and returns a new array containing only the unique values
 * from the original array, preserving the order of first occurrence.
 *
 * @param arr - The array to process.
 * @returns A new array with only unique values from the original array.
 *
 * @example
 * const array = [1, 2, 2, 3, 4, 4, 5];
 * const result = uniq(array);
 * // result will be [1, 2, 3, 4, 5]
 *
 * @ensures forall(i, i < arr.length, result.includes(arr[i]))
 * @ensures forall(i, i < result.length, arr.includes(result[i]))
 * @ensures forall(i, i < result.length, !result.slice(0, i).includes(result[i]))
 */
export function uniq(arr: readonly number[]): number[] {
  const result: number[] = [];

  /**
   * @invariant i <= arr.length && result.length <= i && forall(j, j < i, result.includes(arr[j])) &&
   *   forall(j, j < result.length, arr.includes(result[j])) &&
   *   forall(j, j < result.length, !result.slice(0, j).includes(result[j]))
   */
  for (let i = 0; i < arr.length; i++) {
    const item = arr[i] === 0 ? 0 : arr[i];
    if (!result.includes(item)) {
      result.push(item);
    }
  }

  return result;
}
