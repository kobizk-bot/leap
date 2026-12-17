module

public meta import Lean.Parser.Command
import all Lean.ExtraModUses
meta import Lean.CoreM

/-! A quotation `` `(p| …) `` names its parser without exporting (`getQuotKind`), as a term and, before a syntax match
is compiled, as a pattern. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

open Lean

meta def dynQuotPatternProbe (s : Syntax) : Option Syntax :=
  match s with
  | `(Lean.Parser.Command.openDecl| $arg hiding $_*) => some arg
  | _ => none

@[expose] public meta def dynQuotTermProbe : MacroM Syntax :=
  `(Parser.Term.structInstField| x := 1)

/--
info: Init.Coe false false
Init.Coe true false
Init.Data.List.Basic false false
Init.Data.ToString.Macro false false
Init.Notation false false
Init.Notation true false
Lean.Parser.Command false true
Lean.Parser.Term.Basic false true
-/
#guard_msgs in
#eval dumpExtraModUses
