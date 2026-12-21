import Lean.Elab.BuiltinCommand
import Lean.Meta.Check
import Lean.Meta.LetToHave

open Lean Meta MonadRecDepth

namespace UniverseArguments
axiom mono : Nat → Nat
axiom poly.{u} (α : Type u) : α → α

private def expectError (expected : String) (act : MetaM Unit) : MetaM Unit := do
  let msg ← try act; pure "success" catch e => e.toMessageData.toString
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

-- The head of an application consumes a recursion frame, including a cached constant.
run_meta do
  let nat := mkConst ``Nat
  let head := mkConst ``poly [0]
  discard <| inferType head
  let e := mkApp2 head nat (mkNatLit 5)
  let hit ← tryCatchRuntimeEx (do
    discard <| withRecDepth ((← getMaxRecDepth) - 1) <| inferType e
    pure true) (fun ex => if ex.isMaxRecDepth then pure false else throw ex)
  guard (!hit)

end UniverseArguments
