import Lean
import TsFrontend.JSNumber

open Lean Elab Command

namespace TsFrontend

/-- Proves the bounds of an array access in translated TypeScript, from the facts that guard it.
The string is the access's position in the TypeScript source. -/
macro "ts_bound " pos:str : tactic =>
  let msg := Syntax.mkStrLit s!"{pos.getString}: cannot show that this array access is in bounds"
  `(tactic| first | get_elem_tactic | grind | fail $msg)

/-- Proves that a recursive call in translated TypeScript decreases the termination measure. -/
macro "ts_decreasing" : tactic => `(tactic| (simp_wf; grind))

/-- Gives every node the position of `ref`, so that errors in translated code point at the
`import_ts` command rather than into text the user never sees. -/
partial def withPositionOf (ref : Syntax) : Syntax → Syntax
  | .node _ kind args => .node (SourceInfo.fromRef ref) kind (args.map (withPositionOf ref))
  | .atom _ val => .atom (SourceInfo.fromRef ref) val
  | .ident _ raw val pre => .ident (SourceInfo.fromRef ref) raw val pre
  | .missing => .missing

/-- `import_ts "file.ts"` translates a TypeScript module, relative to the current file, into
Lean definitions in a namespace named after the module, so `f` in `sort.ts` is `sort.f`. -/
elab tk:"import_ts " path:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let file := dir / path.getString
  let some stem := file.fileStem | throwError "not a file name: {file}"
  let out ← IO.Process.output { cmd := "node", args := #["frontend/ts2lean.ts", file.toString, stem] }
  if out.exitCode != 0 then
    throwErrorAt path "{out.stderr.trimAsciiEnd}"
  let input := Parser.mkInputContext out.stdout s!"<{file}>"
  let mut state : Parser.ModuleParserState := {}
  let mut messages : MessageLog := {}
  repeat
    let (stx, state', messages') := Parser.parseCommand input { env := ← getEnv, options := ← getOptions } state messages
    state := state'
    messages := messages'
    if messages.hasErrors then
      let errors ← messages.toList.mapM (·.toString)
      throwErrorAt tk "translated code does not parse:\n{String.intercalate "\n" errors}\n{out.stdout}"
    if stx.isOfKind ``Parser.Command.eoi then break
    elabCommand (withPositionOf tk stx)

end TsFrontend
