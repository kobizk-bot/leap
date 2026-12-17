import TS.Lower
import TS.Print
import TS.Examples.BinarySearchSyntax

/-!
# Lowering binary search

`binarySearchSyntax` lowered to JavaScript, with all passes and with each pass left out.
-/

namespace TS.Examples
open TS.Lower

def binarySearchHints : Hints :=
  { name := "binarySearchIterative", vars := ["array", "target", "lo", "hi", "mid", "x"] }

def lowerBinarySearch (use : List String) : Except String JS.Module :=
  lower binarySearchHints use [.int, .array .int] (binarySearchSyntax (Δ := []))

def allPasses : List String := passes.map (·.1)

def showLowered (use : List String) : String :=
  match lowerBinarySearch use with
  | .ok m => Print.module m
  | .error e => "error: " ++ e

/-- info: export const binarySearchIterative = (array, target) => {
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
-/
#guard_msgs in
#eval IO.print (showLowered allPasses)

#eval IO.print (showLowered [])

#eval do
  for (n, _) in passes do
    IO.println s!"--- without {n}"
    IO.print (showLowered (allPasses.erase n))

end TS.Examples
