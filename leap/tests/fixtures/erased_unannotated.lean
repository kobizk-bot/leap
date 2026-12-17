/-! An erased variable whose `let` has no type ascription: its carried binding's type is the metavariable the value
assigned, which `withErasedProj`'s `let_expr` instantiates (`instantiateMVarsIfMVarApp`). -/

def erasedUnannotated : Id Nat := do
  erased y := 5
  erased mut x := 1
  x := x + y
  pure 0

/-- info: 0 -/
#guard_msgs in
#eval erasedUnannotated
