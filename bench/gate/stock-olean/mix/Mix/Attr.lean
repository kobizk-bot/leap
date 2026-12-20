module

public meta import Lean

open Lean

/-! Adding a theorem forks the declaration name generator before the next attribute runs. -/

meta initialize registerBuiltinAttribute {
  name := `also_prove
  descr := "add a companion theorem"
  applicationTime := .afterCompilation
  add := fun decl _ _ => do
    addDecl <| .thmDecl {
      name := decl ++ `extra
      levelParams := []
      type := mkConst ``True
      value := mkConst ``True.intro
    }
}
