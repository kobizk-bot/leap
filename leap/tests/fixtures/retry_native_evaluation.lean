import Lean

open Lean Meta Elab Tactic

elab "retryNative" : tactic => do
  let saved ← saveState
  let .notTrue ← nativeEqTrue `test (mkConst ``Bool.false) | throwError "expected false"
  saved.restore
  let .success _ ← nativeEqTrue `test (mkConst ``Bool.true) | throwError "expected true"
  evalTactic (← `(tactic| trivial))

theorem retry_test : True := by retryNative

-- Both branches can survive as snapshots, but only the selected definition is published.
elab "retryDecl" first:num : tactic => do
  withOptions (Elab.async.set · false) do
    let name ← mkAuxDeclName (kind := `temp)
    let add (value : Name) := addDecl <| .defnDecl {
      name, levelParams := [], type := .sort .zero
      value := mkConst value, hints := .abbrev, safety := .safe }
    let initial ← saveState
    add ``False
    let earlier ← saveState
    initial.restore
    add ``True
    if first.getNat == 1 then earlier.restore
    let some (.defnInfo d) := (← getEnv).find? name | throwError "expected definition"
    let expected := if first.getNat == 1 then ``False else ``True
    unless d.value == mkConst expected do throwError "wrong definition"
    let refused ← Tactic.tryCatch (do add expected; pure false) (fun _ => pure true)
    unless refused do throwError "accepted a duplicate in the same branch"

example : True := by retryDecl 1; trivial
example : True := by retryDecl 2; trivial
