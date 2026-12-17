module
public import Mathlib.Logic.Equiv.Basic
public meta import Lean.Elab.Command
public section

/-! A module that does not import its sibling realizes the same congruence theorem again from Lean code
(`executeReservedNameAction`), with its own argument kinds entry, whatever the sibling built before it in the same
process realized. -/

open Lean in
run_meta executeReservedNameAction ``Function.Involutive.toPerm.congr_simp
