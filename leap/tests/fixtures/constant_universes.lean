import Lean.Elab.BuiltinCommand
import Lean.Meta.Check
import Lean.Meta.LetToHave

open Lean Meta MonadRecDepth

namespace UniverseArguments
axiom mono : Nat → Nat
axiom poly.{u} (α : Type u) : α → α

private def expectError (expected : String) (act : MetaM Unit) : MetaM Unit := do
  let ref := Syntax.atom (.synthetic ⟨7⟩ ⟨14⟩) "marker"
  let msg ← withRef ref do
    try act; pure "success" catch e =>
      let .error atRef data := e | throw e
      unless atRef.getPos? == ref.getPos? do throwError "wrong exception reference"
      data.toString
  unless msg == expected do
    throwError "expected {expected}, got {msg}"

run_meta do
  let nat := mkConst ``Nat
  let arg := mkNatLit 1
  let id := mkApp (mkConst ``poly [0]) nat
  guard (← inferType (mkApp id arg) <&> (· == nat))
  for showLevels in [true, false] do
    withOptions (fun o => o.setBool `pp.universes showLevels) do
      for (n, us, suffix) in [(``mono, [1], ".{1}"), (``poly, [], ""), (``poly, [0, 1], ".{0, 1}"), (`noSuchConstant, [], "")] do
        let head := mkConst n us
        let expected := if n == `noSuchConstant then
            "Unknown constant `noSuchConstant`"
          else
            s!"incorrect number of universe levels {n}" ++ (if showLevels then suffix else "")
        let f := if n == ``poly then mkApp head nat else head
        let app := mkApp f arg
        let body := mkApp f (mkBVar 0)
        for e in [head, mkMData {} head, app, mkLambda `x .default nat body] do
          expectError expected (discard <| inferType e)
          expectError expected (check e)
        expectError expected (discard <| letToHave (mkLet `x nat arg body))

-- Even a failed reduction can introduce levels mentioned by the error's telescope.
run_meta do
  let nat := mkConst ``Nat
  let head := mkConst ``mono [1]
  let arg := mkNatLit 1
  let app := mkApp head arg
  for showLevels in [true, false] do
    withOptions (fun o => o.setBool `pp.universes showLevels) do
      let message := fun (levelName : String) =>
        "incorrect number of universe levels UniverseArguments.mono" ++ (if showLevels then ".{" ++ levelName ++ "}" else "")
      expectError (message "1") (discard <| isDefEq app arg)
      expectError (message "1") (discard <| mkAppM' head #[arg])
      expectError "Unknown constant `noSuchConstant`" (discard <| whnf (mkApp (mkConst `noSuchConstant) arg))
      let t ← mkFreshExprMVar (mkSort 1)
      let x ← mkFreshExprMVar t
      expectError (message "1") (discard <| inferType (mkForall `x .default x (mkApp head (mkBVar 0))))
      let u : LMVarId := ⟨`u⟩
      expectError (message "u") (discard <| inferType (mkApp (mkConst ``mono [mkLevelMVar u]) arg))
      guard (!(← getMCtx).lDecls.contains u)
      guard ((← inferType (mkApp (mkConst ``mono) arg)) == nat)

-- An open application in a telescope consumes a frame for the head, even
-- with its type cached. A closed application can reuse its own cached type.
run_meta do
  let nat := mkConst ``Nat
  let head := mkConst ``poly [0]
  discard <| inferType (mkLambda `x .default nat head)
  let probe := fun (body : Expr) => do
    tryCatchRuntimeEx (do
      discard <| withRecDepth ((← getMaxRecDepth) - 2) <| inferType (mkLambda `x .default nat body)
      pure true) (fun ex => if ex.isMaxRecDepth then pure false else throw ex)
  guard (!(← probe (mkApp2 head nat (mkBVar 0))))
  let closed := mkApp2 head nat (mkNatLit 5)
  discard <| inferType closed
  guard (← probe closed)

end UniverseArguments
