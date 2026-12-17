import JS.Verify
import JS.Verify.Lib

/-!
# The knapsack recurrence

`knapsack_spec.ts` states the 0-1 knapsack recurrence as the `@spec` function `best`, which the
contract of `knapsack` names.
-/

namespace TheAlgorithms

verify_ts "../thealgorithms/dynamic_programming/knapsack_spec.ts"

end TheAlgorithms
