import Lean

/-! A discrimination key names its constant so that the name reads back: a name with macro scopes whose prefix has a
digit-only component (`«2044».Foo._@…`, which `toString` leaves unescaped) keys its instances under itself. -/

open Lean Elab Command

namespace «2044»

#eval show CommandElabM Unit from do
  elabCommand (← `(
    structure Foo where
      x : Nat
    instance : Inhabited Foo := ⟨⟨0⟩⟩
    example : Inhabited Foo := inferInstance))

end «2044»
