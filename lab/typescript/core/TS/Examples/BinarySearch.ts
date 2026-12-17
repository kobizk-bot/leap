export const binarySearchIterative = (array: number[], target: number): number => {
  let lo = 0
  let hi = array.length - 1
  while (lo <= hi) {
    const mid = Math.floor((lo + hi) / 2)
    const x = array[mid]
    if (x === target) return mid
    if (target < x) hi = mid - 1
    else lo = mid + 1
  }
  return -1
}
