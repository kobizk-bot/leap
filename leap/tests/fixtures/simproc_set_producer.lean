module

public meta import Lean.Meta.Tactic.Simp.Simproc

public meta section

open Lean Meta

/-! A simproc set an importer adds to (Lean's `registerSimprocAttr`, as Mathlib's `field` set). -/

initialize simprocSetFixtureExt : Simp.SimprocExtension ←
  Simp.registerSimprocAttr `simproc_set_fixture "The simprocs of a test" none
