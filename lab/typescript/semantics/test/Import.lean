import JS.Import

import_js "programs/bool_true.js"
import_js "programs/exports.ts"
import_js "programs/destructure_object.js"
import_js "programs/try_catch_finally.js"
import_js "programs/template.js"
import_js "programs/negative_zero.js"

example : bool_true.module.exports = [("main", "main")] := by decide

example : bool_true.module.body =
    [.funDecl "main" (.mk (some "main") [] none [.return (some (.bool true))] .normal)] := rfl

example : exports.module.exports = [("flag", "a"), ("b", "b"), ("main", "main")] := by decide

example : negative_zero.module.body =
    [.funDecl "main" (.mk (some "main") [] none
      [.return (some (.unary .neg (.num ⟨0⟩)))] .normal)] := rfl

import_js "programs/modules/reexport_rename.js"

example : reexport_rename.program.modules.map (·.file) =
    ["reexport_rename.js", "reexport_rename/mid.js", "reexport_rename/lib.js"] := by decide

example : reexport_rename.program.modules.map (·.resolved) =
    [[("./reexport_rename/mid.js", 1)], [("./lib.js", 2)], []] := by decide

example : (reexport_rename.program.modules.map (·.module.indirectExports)) =
    [[], [⟨"y", "./lib.js", .name "x"⟩, ⟨"z", "./lib.js", .name "x"⟩], []] := by decide

example : reexport_rename.module.imports =
    [⟨"./reexport_rename/mid.js", .name "y", "y"⟩, ⟨"./reexport_rename/mid.js", .name "z", "z"⟩] := by decide
