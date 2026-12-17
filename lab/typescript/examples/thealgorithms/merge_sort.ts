/**
 * @function mergeSort
 * @description keeps on dividing the list into equal halves until it can no more be divided. By definition, if it is only one element in the list, it is sorted.
 * @see [Merge Sort](https://www.javatpoint.com/merge-sort)
 * @example MergeSort([8, 3, 5, 1, 4, 2]) = [1, 2, 3, 4, 5, 8]
 * @Complexity_Analysis
 * Space complexity - O(n)
 * Time complexity
 *      Best case   -   O(nlogn)
 *      Worst case  -   O(nlogn)
 *      Average case -  O(nlogn)
 *
 * Merge Sort is a recursive algorithm and time complexity can be expressed as following recurrence relation.
 * T(n) = 2T(n/2) + O(n)
 * The solution of the above recurrence is O(nLogn).
 * @ensures permutation(result, array)
 * @ensures !forall(i, i < array.length, !Number.isNaN(array[i])) || forall(a, a < result.length, forall(b, a < b && b < result.length, result[a] <= result[b]))
 */

export function mergeSort(array: number[]): number[] {
  if (array.length <= 1) return array.slice(0)

  const midIndex = Math.floor(array.length / 2)
  const left = array.slice(0, midIndex)
  const right = array.slice(midIndex)

  return merge(mergeSort(left), mergeSort(right))
}

/**
 * @requires left.length + right.length <= 4294967295
 * @ensures permutation(result, [...left, ...right])
 * @ensures !(forall(i, i < left.length, !Number.isNaN(left[i])) && forall(i, i < right.length, !Number.isNaN(right[i])) && forall(a, a < left.length, forall(b, a < b && b < left.length, left[a] <= left[b])) && forall(a, a < right.length, forall(b, a < b && b < right.length, right[a] <= right[b]))) || forall(a, a < result.length, forall(b, a < b && b < result.length, result[a] <= result[b]))
 */
function merge(left: number[], right: number[]): number[] {
  const result: number[] = []
  let leftIndex = 0
  let rightIndex = 0

  /**
   * @decreases left.length - leftIndex + (right.length - rightIndex)
   * @invariant permutation([...result, ...left.slice(leftIndex), ...right.slice(rightIndex)], [...left, ...right])
   * @invariant !(forall(i, i < left.length, !Number.isNaN(left[i])) && forall(i, i < right.length, !Number.isNaN(right[i])) && forall(a, a < left.length, forall(b, a < b && b < left.length, left[a] <= left[b])) && forall(a, a < right.length, forall(b, a < b && b < right.length, right[a] <= right[b]))) || (forall(a, a < result.length, forall(b, a < b && b < result.length, result[a] <= result[b])) && forall(a, a < result.length, forall(b, leftIndex <= b && b < left.length, result[a] <= left[b]) && forall(b, rightIndex <= b && b < right.length, result[a] <= right[b])))
   */
  while (leftIndex < left.length && rightIndex < right.length) {
    if (left[leftIndex] < right[rightIndex]) {
      result.push(left[leftIndex])
      leftIndex++
    } else {
      result.push(right[rightIndex])
      rightIndex++
    }
  }
  return [...result, ...left.slice(leftIndex), ...right.slice(rightIndex)]
}
