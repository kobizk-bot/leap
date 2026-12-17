/**
 * @function quickSort
 * @description is an algorithm based on divide and conquer approach in which an array is split into sub-arrays and these sub arrays are recursively sorted to get final array
 * @see [Quick Sort](https://www.javatpoint.com/quick-sort)
 * @example QuickSort([8, 3, 5, 1, 4, 2]) = [1, 2, 3, 4, 5, 8]
 */

/**
 * @requires 0 <= left && left <= right && right < array.length
 * @ensures left <= result && result <= right
 * @ensures permutation(array, old(array))
 * @ensures forall(k, k < array.length, (left <= k && k <= right) || same(array[k], old(array)[k]))
 * @ensures forall(k, left <= k && k < result, !(array[k] > array[result]))
 * @ensures forall(k, result < k && k <= right, !(array[k] < array[result]))
 */
export function partition(
  array: number[],
  left: number,
  right: number
): number {
  const pivotIndex = choosePivot(left, right)
  const pivot = array[pivotIndex]
  ;[array[pivotIndex], array[right]] = [array[right], array[pivotIndex]]
  let i = left - 1
  let j = right

  /**
   * @invariant left - 1 <= i && i <= right && left - 1 <= j && j <= right && (left <= i || j === right)
   * @invariant permutation(array, old(array))
   * @invariant forall(k, k < array.length, (left <= k && k <= right) || same(array[k], old(array)[k]))
   * @invariant same(array[right], pivot)
   * @invariant forall(k, left <= k && k < i, !(array[k] > pivot))
   * @invariant forall(k, j < k && k < right, !(array[k] < pivot))
   * @invariant !(i < j) || ((i < left || !(array[i] > pivot)) && !(array[j] < pivot))
   * @invariant i < j || !(array[i] < pivot)
   */
  while (i < j) {
    i++
    /**
     * @invariant left <= snapshot(i) && snapshot(i) <= i && i <= right && right < array.length && same(array[right], pivot)
     * @invariant forall(k, snapshot(i) <= k && k < i, array[k] < pivot)
     * @decreases right - i
     */
    while (array[i] < pivot) i++
    j--
    /**
     * @invariant left - 1 <= j && j <= snapshot(j) && snapshot(j) < array.length
     * @invariant forall(k, j < k && k <= snapshot(j), array[k] > pivot)
     */
    while (j > left && array[j] > pivot) j--

    if (i < j) {
      ;[array[i], array[j]] = [array[j], array[i]]
    }
  }

  ;[array[right], array[i]] = [array[i], array[right]]
  return i
}

/**
 * @function choosePivot
 * @description Chooses a pivot element randomly within the subarray.
 * @param {number} left - The left index of the subarray.
 * @param {number} right - The right index of the subarray.
 * @returns {number} - The index of the chosen pivot element.
 * @requires Number.isSafeInteger(left) && Number.isSafeInteger(right) && 0 <= left && left <= right
 * @requires (left !== 0 || same(left, 0)) && (right !== 0 || same(right, 0))
 * @ensures Number.isSafeInteger(result) && left <= result && result <= right && (result !== 0 || same(result, 0))
 */
function choosePivot(left: number, right: number): number {
  return Math.floor(Math.random() * (right - left + 1)) + left
}

/**
 * Quicksort implementation
 *
 * @param {number[]} array
 * @param {number} left
 * @param {number} right
 * @returns {number[]}
 * @complexity_analysis
 * Space complexity - O(nlogn)
 * Time complexity
 *      Best case   -   O(nlogn)
 *                      When pivot element lies in the middle of the list
 *      Worst case  -   O(n^2)
 *                      When pivot element lies on the extreme ends
 *      Average case -  O(nlogn)
 *                      When the above two cases are not met
 * @requires 0 <= left && right < array.length && (array.length <= 1 || left <= right)
 * @decreases right - left
 * @ensures permutation(result, old(array))
 * @ensures same(result, array)
 * @ensures forall(k, k < array.length, (left <= k && k <= right) || same(array[k], old(array)[k]))
 * @ensures !forall(k, left <= k && k <= right, !Number.isNaN(old(array)[k])) || forall(a, left <= a && a <= right, forall(b, a < b && b <= right, result[a] <= result[b]))
 */
export function QuickSort(
  array: number[],
  left: number,
  right: number
): number[] {
  if (array.length > 1) {
    const index = partition(array, left, right)

    if (left < index - 1) {
      QuickSort(array, left, index - 1)
    }

    if (index + 1 < right) {
      QuickSort(array, index + 1, right)
    }
  }

  return array
}
