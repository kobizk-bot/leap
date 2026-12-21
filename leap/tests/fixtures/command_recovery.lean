import Lean.Elab.BuiltinCommand
import Lean.Elab.ElabRules
import Lean.Elab.Syntax

open Lean Elab Command

syntax (name := unhandledCommand) "unhandled" : command
unhandled

macro "badAtom" : command => pure ⟨Syntax.atom .none "a"⟩
badAtom

macro "badIdent" : command => pure ⟨mkIdent `x⟩
badIdent

macro "badMissing" : command => pure ⟨Syntax.missing⟩
badMissing

syntax (name := declinedCommand) "declined" : command
@[command_elab declinedCommand] def decline : CommandElab := fun _ => do
  IO.println "elaborator tried"
  throwUnsupportedSyntax
declined

syntax (name := declinedMacro) "declined_macro" : command
@[macro declinedMacro] def declineMacro : Macro := fun _ => do
  dbg_trace "macro tried"
  Macro.throwUnsupported
declined_macro

#check List
