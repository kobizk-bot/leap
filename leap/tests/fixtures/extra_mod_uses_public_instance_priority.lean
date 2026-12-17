module

/-! A `public instance` with a named priority, outside a `public section`: `mkDefView` expands `low` under the
declaration's own visibility, so `liftMacroM` records its macro publicly. -/

public instance (priority := low) lowInhabited : Inhabited Nat := ⟨0⟩
