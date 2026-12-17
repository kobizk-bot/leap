/-! The terms of a declaration's info trees are its elaboration's, their metavariables not instantiated: Lean's index
variable linter, which reads them as they are, finds no index or width that unification filled in afterwards (a
default argument's `n`, a binder's type hole), as stock's finds none. -/

set_option linter.indexVariables true

def infoTermsTail (xs : Vector α n) : Vector α (n - 1) :=
  (xs.extract 1).cast (by omega)

def infoTermsSize {n : Nat} (acc : Vector Nat n) : Nat := acc.size

theorem infoTermsHole {i : Nat} {acc} : infoTermsSize (n := i) acc = infoTermsSize acc := rfl
