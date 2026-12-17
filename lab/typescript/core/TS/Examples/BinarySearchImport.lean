import TS.Examples.BinarySearchLower
import JS.Import

/-!
# The round trip of binary search

Compares the lowered binary search with the syntax `import_js` reads from `BinarySearch.ts`. This
file needs node and `npm ci` in `typescript/parse`, so the library does not import it; check it
with `lake env lean`.
-/

namespace TS.Examples

import_js "BinarySearch.ts"

deriving instance BEq for JS.Expr, JS.ChainLink, JS.ArrayElem, JS.PropDef, JS.Class,
  JS.ClassElem, JS.PropName, JS.Pattern, JS.Function, JS.Stmt, JS.ForInit

#guard match lowerBinarySearch allPasses with
  | .ok m => m.body == BinarySearch.module.body && m.exports == BinarySearch.module.exports
  | .error _ => false

end TS.Examples
