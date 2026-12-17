import Lean.Elab.Tactic.BuiltinTactic

open Lean Meta Elab Tactic

example : True := by
  run_tac do
    let dep ← mkAuxDeclName (kind := `dep)
    addDecl <| .defnDecl {
      name := dep, levelParams := [], type := .sort .zero
      value := mkConst ``True, hints := .abbrev, safety := .safe }
    let ty := mkConst dep
    let bad ← mkAuxDeclName (kind := `bad)
    let next ← mkAuxDeclName (kind := `next)
    withOptions (Elab.async.set · false) do
      let refused ← Tactic.tryCatch
        (do
          addDecl <| .thmDecl {
            name := bad, levelParams := [], type := ty, value := mkConst ``Nat.zero }
          pure false)
        (fun _ => pure true)
      unless refused do
        throwError "expected addDecl to return the kernel's refusal"
      let some (.thmInfo info) := (← getEnv).find? bad
        | throwError "the elaborator lost the preliminary theorem"
      unless info.value == mkConst ``Nat.zero do
        throwError "the elaborator lost the preliminary proof"
      addDecl <| .thmDecl {
        name := next, levelParams := [], type := ty, value := mkConst bad }
  trivial
