import JS.Verify
import JS.Verify.Lib

/-!
# `partition`

`partition` calls its predicate on each element and pushes it to `truthy` or `falsy`. The postconditions say that the two results are the filters of the array by the predicate and by its negation, so they are complementary stable subsequences. The loop invariant keeps both results equal to the filters of the prefix `arr.slice(0, i)`; the automation proves its step with the index-step rules.
-/

namespace EsToolkit

verify_ts "../estoolkit/partition.ts"

end EsToolkit
