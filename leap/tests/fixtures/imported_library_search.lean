module
public import Mathlib.Logic.Equiv.Basic
public section

/-! `exact?` finds a lemma of an imported module, one of the dependency set's artifacts (`LazyDiscrTree` reads the
imports' `ModuleData.constants`). -/

theorem importedLibrarySearch {α β : Type} (e : α ≃ β) (x : α) : e.symm (e x) = x := by
  exact?
