/**
 * @function bubbleSort
 * @description Bubble sort algorithm is simple and easy. In bubble sort every pair of adjacent value is compared and swap if the first value is greater than the second one. By this with every iteration the greatest value goes to the right side making it ascending order.This algorithm is not suitable for large data sets as its average and worst-case time complexity is quite high.
 * @Complexity_Analysis
 * Space complexity - O(1)
 * Time complexity
 *      Best case   -   O(n^2)
 *                      The best case occurs when an array is already sorted.
 *      Worst case  -   O(n^2)
 *                      The worst case occurs when an array is reverse sorted.
 *      Average case -  O(n^2)
 *                      The average case occurs when an array is reverse sorted.
 *
 * @param {number[]} arr - The input array
 * @return {number[]} - The sorted array.
 * @see [Bubble Sort](https://www.freecodecamp.org/news/bubble-sort)
 * @example bubbleSort([8, 3, 5, 1, 4, 2]) = [1, 2, 3, 4, 5, 8]
 * @requires forall(i, i < arr.length, !Number.isNaN(arr[i]))
 * @ensures same(result, arr)
 * @ensures permutation(result, old(arr))
 * @ensures forall(a, a < result.length, forall(b, a < b && b < result.length, result[a] <= result[b]))
 */

export function bubbleSort(arr: number[]): number[] {
  /**
   * @invariant i <= arr.length && permutation(arr, old(arr))
   * @invariant forall(k, k < arr.length, !Number.isNaN(arr[k]))
   * @invariant forall(p, p < arr.length, forall(q, p < q && q < arr.length && arr.length - i <= q, arr[p] <= arr[q]))
   */
  for (let i = 0; i < arr.length; i++) {
    /**
     * @invariant 0 <= i && i < arr.length && 0 <= j && j + 1 <= arr.length && permutation(arr, old(arr))
     * @invariant forall(k, k < arr.length, !Number.isNaN(arr[k]))
     * @invariant forall(p, p < arr.length, forall(q, p < q && q < arr.length && arr.length - i <= q, arr[p] <= arr[q]))
     * @invariant j + i + 1 > arr.length || forall(p, p < j, arr[p] <= arr[j])
     * @invariant forall(q, q < arr.length && q + i + 1 === arr.length && q <= j, forall(p, p < q, arr[p] <= arr[q]))
     */
    for (let j = 0; j < arr.length - 1; j++) {
      //iterating till the 2nd last element of array
      if (arr[j] > arr[j + 1]) {
        //current indexed number > next indexed number
        const temp: number = arr[j] //swapping two numbers
        arr[j] = arr[j + 1]
        arr[j + 1] = temp
      }
    }
  }
  return arr
}
