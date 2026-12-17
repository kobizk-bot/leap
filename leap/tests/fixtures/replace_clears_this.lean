/-! `replace` clears the hypotheses its declaration's variables shadow (`getLetDeclVars`): an anonymous `replace : T
:= v` binds `this`, whatever its type. -/

example : Nat := by
  have : Nat := 0
  replace : Int := 0
  fail_if_success assumption
  replace : Nat := 0
  assumption
