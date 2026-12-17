/**
 * Removes elements from the beginning of an array until the predicate returns false.
 *
 * This function iterates over an array and drops elements from the start until the provided
 * predicate function returns false. It then returns a new array with the remaining elements.
 *
 * @param arr - The array from which to drop elements.
 * @param canContinueDropping - A predicate function that determines
 * whether to continue dropping elements. The function is called with each element, and dropping
 * continues as long as it returns true.
 * @returns A new array with the elements remaining after the predicate returns false.
 *
 * @example
 * const array = [1, 2, 3, 4, 5];
 * const result = dropWhile(array, x => x < 3);
 * // result will be [3, 4, 5] since elements less than 3 are dropped.
 *
 * @ensures same(result, arr.slice(arr.length - result.length))
 * @ensures forall(j, j < arr.length - result.length, canContinueDropping(arr[j], j, arr))
 * @ensures result.length === 0 || !canContinueDropping(arr[arr.length - result.length], arr.length - result.length, arr)
 */
export function dropWhile(
  arr: readonly number[],
  canContinueDropping: (item: number, index: number, arr: readonly number[]) => boolean
): number[] {
  const dropEndIndex = arr.findIndex((item, index) => !canContinueDropping(item, index, arr));

  if (dropEndIndex === -1) {
    return [];
  }

  return arr.slice(dropEndIndex);
}
