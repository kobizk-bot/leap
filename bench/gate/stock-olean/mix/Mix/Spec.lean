import Mix.A

/-! The compiler reuses Mix.A's specialisation of outerMap. Importers can inline
mapSome and call that helper, which itself calls another helper from Mix.A. -/

def mapSome (xs : List Nat) := outerMap some xs
