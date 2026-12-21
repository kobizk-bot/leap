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

-- A lazy printer can inspect the captured context after the telescope closes.
-- Both the context and subsequent calls must keep the original variable names.
run_meta do
  let nat := mkConst ``Nat
  let u ← mkFreshLevelMVar
  let v ← mkFreshLevelMVar
  let m ← mkFreshExprMVar (mkSort 1)
  let n ← mkFreshExprMVar (mkSort 1)
  assignLevelMVar u.mvarId! (.succ v)
  assignLevelMVar v.mvarId! (.succ .zero)
  m.mvarId!.assign n
  n.mvarId!.assign nat
  let bad := mkApp (mkConst ``mono [u]) (mkNatLit 0)
  let captured ← withOptions (fun o => o.setBool `pp.universes true) do
    try
      discard <| inferType (mkLambda `a .default m bad)
      pure MessageData.nil
    catch ex => pure ex.toMessageData
  let .withContext ctx _ := captured | throwError "expected a diagnostic context"
  let valid := fun (lctx : LocalContext) (mctx : MetavarContext) => Id.run do
    let some d := lctx.lastDecl | return false
    let some (.mvar t) := mctx.eAssignment.find? m.mvarId! | return false
    let some (.succ (.mvar w)) := mctx.lAssignment.find? u.mvarId! | return false
    return d.type.mvarId! == m.mvarId! && t == n.mvarId! && w == v.mvarId!
  let inspect := MessageData.withContext ctx (.lazy fun c => pure m!"{valid c.lctx c.mctx}")
  for _ in [:2] do
    guard ((← inspect.toString) == "true")
    guard (valid ctx.lctx ctx.mctx)
    guard ((← captured.toString) == "incorrect number of universe levels UniverseArguments.mono.{2}")
  guard ((← instantiateMVars m) == nat)
  guard ((← instantiateLevelMVars u) == .succ (.succ .zero))
  expectError "unexpected bound variable #2" (discard <| inferType (mkBVar 2))

-- Constructing the mismatch infers the argument's type again. Its lazy
-- message must still see the caller's assignments when it is printed.
run_meta do
  let nat := mkConst ``Nat
  let b := mkConst ``Bool
  let m ← mkFreshExprMVar (mkSort 1)
  let n ← mkFreshExprMVar (mkSort 1)
  m.mvarId!.assign n
  n.mvarId!.assign b
  let saved ← withLocalDeclD `g (← mkArrow nat m) fun g => do
    let a := mkApp g (mkNatLit 0)
    try
      discard <| mkAppM' (mkConst ``Nat.succ) #[a]
      pure MessageData.nil
    catch ex => pure ex.toMessageData
  for _ in [:2] do
    let text ← saved.toString
    guard (text == "Application type mismatch: The argument\n  g 0\nhas type\n  Bool\nbut is expected to have type\n  Nat\nin the application\n  Nat.succ (g 0)")
    guard ((← instantiateMVars m) == b)

-- An error raised at a subterm takes its reference from the subterm and
-- the rest of the reader from the call.
run_elab do
  let outer := Syntax.atom (.synthetic ⟨7⟩ ⟨9⟩) "marker"
  let inner := Syntax.ident (.synthetic ⟨15⟩ ⟨27⟩) "notInScope".toRawSubstring `notInScope []
  withRef outer <| withOptions (fun o => o.setBool `pp.universes true) do
    try
      discard <| Lean.Elab.Term.withoutErrToSorry <| Lean.Elab.Term.elabTerm inner none
      throwError "expected an unknown identifier"
    catch ex =>
      let .error ref data := ex | throw ex
      let .withContext ctx _ := data | throwError "no captured reader: {data}"
      guard (ref.getPos? == inner.getPos?)
      guard (ctx.opts.getBool `pp.universes false)
      guard ((← data.toString) == "Unknown identifier `notInScope`")

-- A lazy message can capture a term returned by inference. Formatting it
-- has its own metavariable state but the term keeps its caller's names.
run_meta do
  let nat := mkConst ``Nat
  let α ← mkFreshExprMVar (mkSort 1)
  let u ← mkFreshLevelMVar
  let type := mkApp2 (mkConst ``Prod [0, u]) α (mkSort u)
  let t ← withLocalDeclD `g (← mkArrow nat type) fun g =>
    inferType (mkApp g (mkNatLit 0))
  let m := α.mvarId!
  let l := u.mvarId!
  let valid := fun (e : Expr) => Id.run do
    let .app (.app _ (.mvar a)) (.sort (.mvar b)) := e | return false
    return a == m && b == l
  let saved ← addMessageContext <| .lazy fun _ => pure m!"{valid t}"
  m.assign nat
  assignLevelMVar l .zero
  for _ in [:2] do
    guard ((← saved.toString) == "true")
    guard (valid t)
    guard ((← instantiateMVars α) == nat)
    guard ((← instantiateLevelMVars u) == .zero)

-- A failed application has a private universe in its diagnostic. Neither
-- constructing the error nor formatting it can declare it in the caller.
axiom box.{u} (_ : Type u) : Nat

run_meta do
  let count := fun (m : MetavarContext) => m.lDecls.foldl (init := 0) fun n _ _ => n + 1
  let before ← getMCtx
  let saved ← try
    discard <| mkAppM ``box #[mkNatLit 0]
    pure MessageData.nil
  catch ex => pure ex.toMessageData
  let caught ← getMCtx
  guard (count caught == count before)
  for i in [:2] do
    guard (!(← saved.toString).isEmpty)
    discard <| inferType (mkApp (mkConst ``Nat.succ) (mkNatLit i))
    let after ← getMCtx
    guard (count after == count caught)
    guard (after.lmvarCounter == caught.lmvarCounter)

end UniverseArguments
