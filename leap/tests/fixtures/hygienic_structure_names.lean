import Lean
open Lean

/-! A hygienic structure's helpers are named as Lean's `++` names them: the suffix before the macro scopes. -/

macro "mk_hyg" : command => `(structure Hyg where
  a : Nat
  b : String)
mk_hyg

open Lean Elab Command in
run_cmd do
  let names := (← getEnv).constants.map₂.toList.map (toString ·.1)
  for helper in ["Hyg._sizeOf_1._@.", "Hyg._sizeOf_inst._@.", "Hyg.mk.inj._@.", "Hyg.mk.injEq._@.", "Hyg.mk.sizeOf_spec._@."] do
    unless names.any (·.startsWith helper) do
      throwError "no constant named {helper}…; the module's: {names}"
