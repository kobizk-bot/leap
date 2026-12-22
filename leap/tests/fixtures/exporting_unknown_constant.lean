module

meta import Lean.Meta.Check

private def fpriv : Nat := 1
private def fprivFn : Nat → Nat := fun n => n

/--
error: Unknown constant `_private.CompPoly.0.fpriv`

Note: A private declaration `fpriv` (from the current module) exists but would need to be public to access here.
-/
#guard_msgs in
public def inferredPrivRef := (rfl : fpriv = 1)

/--
error: Unknown identifier `fpriv`

Note: A private declaration `fpriv` (from the current module) exists but would need to be public to access here.
-/
#guard_msgs in
public def explicitPrivRef : fpriv = 1 := rfl

section MetaBoundary
open Lean Meta

private meta def expectExportingError (expected : String) (act : MetaM Unit) : MetaM Unit := do
  let ref := Syntax.atom (.synthetic ⟨7⟩ ⟨14⟩) "marker"
  let msg ← withExporting (isExporting := true) <| withRef ref do
    try act; pure "success" catch e =>
      let .error atRef data := e | throw e
      unless atRef.getPos? == ref.getPos? do throwError "wrong exception reference"
      data.toString
  unless msg == expected do
    throwError "expected:\n{expected}\ngot:\n{msg}"

run_meta do
  let privMsg := "Unknown constant `_private.CompPoly.0.fpriv`\n\nNote: A private declaration `fpriv` (from the current module) exists but would need to be public to access here."
  let fnMsg := "Unknown constant `_private.CompPoly.0.fprivFn`\n\nNote: A private declaration `fprivFn` (from the current module) exists but would need to be public to access here."
  let e := mkConst ``fpriv
  expectExportingError privMsg (discard <| inferType e)
  expectExportingError privMsg (check e)
  expectExportingError fnMsg (discard <| whnf (mkApp (mkConst ``fprivFn) (mkNatLit 0)))
end MetaBoundary
