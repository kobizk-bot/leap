/**
 * @function linearSearch
 * @description linear search is the simplest search possible in a array
 *  it has a linear cost, if the value is present in the array, then the index of the first occurence will be returned
 *  if it's not present, the return it will be -1
 * @param {number[]} array - list of numbers
 * @param {number} target - target number to search for
 * @return {number} - index of the target number in the list, or -1 if not found
 * @see https://en.wikipedia.org/wiki/Linear_search\
 * @example linearSearch([1,2,3,5], 3) => 2
 * @example linearSearch([1,5,6], 2) => -1
 * @ensures (result === -1 && forall(k, k < array.length, array[k] !== target)) || exists(k, k < array.length, result === k && array[k] === target && forall(m, m < k, array[m] !== target))
 */
export function linearSearch(array: number[], target: number): number {
  const absent: number = 0
  let result = absent - 1
  let i = 0
  /** @invariant i <= array.length && result === -1 && forall(k, k < i, array[k] !== target) */
  for (; i < array.length; i++) {
    if (array[i] === target) {
      result = i
      break
    }
  }
  return result
}
