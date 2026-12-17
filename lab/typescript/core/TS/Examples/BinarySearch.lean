import TS.Monad

/-!
# Binary search

```ts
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
```
-/

namespace TS.Examples

def binarySearch (array : Array Int) (target : Int) : M Int := do
  let mut lo := 0
  let mut hi := length array - 1
  while lo ≤ hi do
    let mid := (← chk (lo + hi)) / 2
    let x ← read array mid
    if x = target then return mid
    if target < x then hi := mid - 1 else lo := mid + 1
  return -1

end TS.Examples
