import JS.Types.Import

open JS JS.Types

import_typed_js "../../../examples/sorting/sort.ts"
import_js "../../../examples/sorting/sort.ts"

/-- The typed import carries the same modules, resolving their requests alike, as the untyped one. -/
example : sort.typedProgram.program.modules.map (fun pm => (pm.module, pm.resolved)) =
    sort.program.modules.map (fun pm => (pm.module, pm.resolved)) := rfl

/-- The declared type of `insert` in `insert.ts`, the module `sort.ts` imports, at the path of its
function node. -/
example : (sort.typedProgram.modules[1]?).map (·.types.lookup [2, 1]) =
    some (some (.fn [] .unknown [.number, .array .number false] none (.array .number false))) := rfl
