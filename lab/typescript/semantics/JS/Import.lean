import JS.Json
import JS.ToExpr

namespace JS

open Lean Elab Command

elab "frontend_path%" : term => do
  let file ← IO.FS.realPath (System.FilePath.mk (← getFileName))
  return toExpr (file.parent.getD ".").toString

private def translatorPath : System.FilePath :=
  System.FilePath.mk frontend_path% / ".." / ".." / "parse" / "ts2ast.ts"

/-- Imports a JavaScript or TypeScript module with the modules it imports, as closed syntax
definitions: `<stem>.program : Program`, the module graph with the file's module as its entry, and
`<stem>.module : Module`, the entry module, which `<stem>.program` refers to. The source path is
relative to the Lean file containing the command. -/
elab "import_js " path:str : command => withRef path do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := dir / path.getString
  let some stem := file.fileStem | throwError "not a file name: {file}"
  let out ← IO.Process.output { cmd := "node", args := #[translatorPath.toString, file.toString] }
  if out.exitCode != 0 then throwError "{out.stderr.trimAsciiEnd}"
  let json ← ofExcept (Json.parse out.stdout)
  let program ← ofExcept (Program.ofJson json)
  let some entry := program.modules.head? | throwError "a program without modules"
  let base := (← getCurrNamespace) ++ Name.mkSimple stem
  let define (name : Name) (type value : Lean.Expr) : CommandElabM Unit :=
    liftCoreM <| addAndCompile <| Declaration.defnDecl {
      name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  define (base ++ `module) (mkConst ``Module) (toExpr entry.module)
  let modules := program.modules.zipIdx.map fun (pm, i) =>
    let module := if i = 0 then mkConst (base ++ `module) else toExpr pm.module
    mkApp3 (mkConst ``ProgramModule.mk) (toExpr pm.file) module (toExpr pm.resolved)
  define (base ++ `program) (mkConst ``Program)
    (mkApp (mkConst ``Program.mk) (← liftTermElabM (Meta.mkListLit (mkConst ``ProgramModule) modules)))

end JS
