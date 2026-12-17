import JS.Verify
import JS.Verify.Lib

/-!
# `calculateMean`

The mean of a nonempty array is the sum of its elements by `reduce`, divided by the length. The postcondition states it with the contract's `reduce`, Lean's `Array.foldl`; the automation proves it, with `reduceI_eq` turning the model's `reduce`, whose callback ignores the index, into it.
-/

namespace TheAlgorithms

verify_ts "../thealgorithms/calculate_mean.ts"

end TheAlgorithms
