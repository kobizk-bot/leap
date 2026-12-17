import JS.Verify
import JS.Verify.Lib

/-!
# `takeWhile`

`takeWhile` calls its predicate on each element with its index and the array, and stops at the first element the predicate rejects. The postconditions say that the result is a prefix of the array, that the predicate accepts every element of it, and that it ends at the end of the array or at a rejected element. The automation proves all obligations: the index-step rules and the range extension `ts_range` give the loop invariant's step, and the generated exit, at a false test or at the `break` at a rejected element, gives the last postcondition.
-/

namespace EsToolkit

verify_ts "../estoolkit/takeWhile.ts"

end EsToolkit
