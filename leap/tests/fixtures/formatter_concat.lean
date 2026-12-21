import Lean

open Lean PrettyPrinter Formatter

private def exercise : Formatter := do
  push "prefix"
  let before ← getStack
  concat do
    push .nil
    push "right"
    push .nil
    concat do
      push "left"
      push (.tag 7 .line)
    modify fun s => { s with leadWord := "word", leadWordIdent := true }
  let #[.text "prefix", .append (.append (.tag 7 .line) (.text "left"))
      (.append .nil (.text "right"))] := ← getStack
    | throwError "incorrect document or grouping"
  let #[.text "prefix"] := before | throwError "changed a saved stack"
  unless (← get).leadWord == "word" && (← get).leadWordIdent do
    throwError "lost formatter state"
  concat (pure ())
  let #[_, _, .nil] := ← getStack | throwError "missing empty document"
  concat (setStack #[])
  let #[.nil] := ← getStack | throwError "stack shortened by callback"
  let caught ← try
    concat do
      push "partial"
      throwError "stop formatting"
    pure false
  catch _ => pure true
  unless caught do throwError "swallowed a formatter error"
  let #[.nil, .text "partial"] := ← getStack | throwError "folded on error"

run_cmd Elab.Command.liftCoreM do
  let ctx : Formatter.Context := { options := ← getOptions, table := Parser.getTokenTable (← getEnv) }
  let _ ← (exercise ctx).run { stxTrav := .fromSyntax .missing }
