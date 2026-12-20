import Mix.A

/-! The two compilers make the same recursive specialisation of `List.mapM.loop` in `Mix.A`.
The converted caller uses it through the specialisation cache. -/

def mapSome (xs : List Nat) : Option (List Nat) := xs.mapM some
