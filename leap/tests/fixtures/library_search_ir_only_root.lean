module

public import CompPoly.Fields.Goldilocks.Bytes

public section

/-! `exact?` scans the constants of the modules whose data the build imports: the box module, imported for its IR
alone, has none (its `ModuleData` is the `.ir` part), so its lemma is no candidate and its constants, which the
environment does not have, are not processed. -/

theorem irOnlyLibrarySearch (n : Nat) : n + 0 = n := by
  exact?
