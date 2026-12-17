import JS.Verify
import JS.Verify.Lib

/-!
# `sum`

`verify_ts` generates the model of es-toolkit's `sum`, its link to the reference semantics, and the obligations of its contract: the sum of an empty array is `0`, which the loop's invariant carries.
-/

namespace EsToolkit

verify_ts "../estoolkit/sum.ts"

end EsToolkit
