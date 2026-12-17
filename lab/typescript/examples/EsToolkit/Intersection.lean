import JS.Verify
import JS.Verify.Lib

/-!
# `intersection`

`intersection` filters the first array by an arrow function that captures the second array and calls `includes` on it. Every obligation of its contract is automatic: the result is that filter and a subsequence of the first array, and the second array includes each of its elements.
-/

namespace EsToolkit

verify_ts "../estoolkit/intersection.ts"

end EsToolkit
