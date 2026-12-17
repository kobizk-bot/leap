module
public import Mathlib.RingTheory.Adjoin.Basic
@[expose] public section

/-! `mkUnexpander`'s duplicate-antiquotation check visits a choice node's first alternative only
(`Syntax.topDown` with `firstChoiceOnly`): `{x}`, which parses as a choice whose alternatives each mention `x`, does
not count `x` twice, so the notation gets its unexpander (`Mathlib.RingTheory.Conductor`, whose compiled unexpander
records `Init.Prelude` for `Bool.or`'s `@[csimp]`). -/

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]

open Ideal Module Algebra RingHom

local notation:max R "<" x:max ">" => adjoin R ({x} : Set S)

/-- info: 1 unexpanders -/
#guard_msgs in
open Lean in
#eval show MetaM Unit from do
  let ns := (← getEnv).constants.map₂.toList.map (·.1) |>.filter (fun n => (n.toString.splitOn "unexpand").length > 1)
  logInfo m!"{ns.length} unexpanders"
