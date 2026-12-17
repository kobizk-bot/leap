module

public import CompPoly.Data.Bytes.Bias

@[expose] public section

/-! A `public meta` tactic elaborator whose generated declaration name contains `..` inside a component
must be looked up by its structural `Name`, not re-parsed from its dotted string, so `isMarkedMeta`
recognizes it and `extraModUses` does not record a spurious `meta := true` dependency. -/

theorem useDottedTactic : True = True := by
  dotted_tactic ..
