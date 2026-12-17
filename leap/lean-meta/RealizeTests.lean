module

import LeapMeta
public import Lean

public section

open Lean Meta

namespace Leap.RealizeTests

deriving instance TypeName for Nat

builtin_initialize ext : EnvExtension Nat ← registerEnvExtension (pure 0)
builtin_initialize calls : IO.Ref Nat ← IO.mkRef 0
builtin_initialize escapedExpr : IO.Ref (Option Expr) ← IO.mkRef none
builtin_initialize lateName : IO.Ref Name ← IO.mkRef .anonymous
builtin_initialize escapedPromise : IO.Ref (Option (IO.Promise Expr)) ← IO.mkRef none
builtin_initialize syncExt : EnvExtension Nat ← registerEnvExtension (pure 0) (asyncMode := .sync)
builtin_initialize asyncExt : EnvExtension Nat ← registerEnvExtension (pure 0) (asyncMode := .async .mainEnv)

builtin_initialize bootstrapRef : IO.Ref (IO.Ref Expr) ← IO.mkRef (← IO.mkRef (mkSort .zero))
builtin_initialize
  bootstrapRef.set (← IO.mkRef (mkSort .zero))

def bootstrapChild : BaseIO (IO.Ref Expr) := bootstrapRef.get

def asyncExtensions (env : Environment) : BaseIO Environment := do
  let res ← env.promiseChecked
  res.commitChecked (syncExt.setState res.asyncEnv 12)
  return ext.setState res.mainEnv 34

def checkAsyncExtensions (env : Environment) : IO Unit := do
  unless syncExt.getState env == 12 && ext.getState env == 34 do
    throw <| .userError "command boundary lost synchronous or local extension changes"
  unless asyncExt.getState (asyncDecl := `RealizeTests.missing) env == 0 do
    throw <| .userError "asynchronous extension fallback changed"

structure Result where
  value : Nat
  depth : Nat
  fresh : Bool
  expr : Expr
  level : Level
  deriving TypeName

structure ExprCell where
  ref : IO.Ref Expr
  deriving TypeName

structure Key where
  expr : Expr
  salt : Nat := 0
  deriving BEq, Hashable, TypeName

def action : MetaM Result := do
  calls.modify (· + 1)
  let fresh := (← getMCtx).decls.isEmpty && (← getLCtx).isEmpty
  let value := ext.getState (← getEnv)
  let depth := maxRecDepth.get (← getOptions)
  let _ ← inferType (mkSort .zero)
  let escaped ← instantiateMVars (← mkFreshExprMVar (mkSort .zero))
  escapedExpr.set (some escaped)
  if let some promise ← escapedPromise.get then promise.resolve escaped
  modifyEnv (ext.setState · 999)
  addDecl (.defnDecl { name := `RealizeTests.discarded, levelParams := [], type := mkSort (.succ .zero), value := mkSort .zero, hints := .opaque, safety := .safe })
  let _ ← mkFreshExprMVar (mkSort .zero)
  return { value, depth, fresh, expr := .fvar (← mkFreshFVarId), level := .mvar (← mkFreshLMVarId) }

def check (b : Bool) (msg : String) : MetaM Unit := unless b do throwError msg

def tasks : IO Unit := do
  let promise ← IO.Promise.new (α := Nat)
  let result := promise.result!.map (· + 1)
  let bound := result.bind (fun n => .pure (n + 1))
  promise.resolve 40
  promise.resolve 100
  unless bound.get == 42 do throw <| .userError "promise continuation or first resolution changed"
  let abandoned ← (do
    let promise ← IO.Promise.new (α := Nat)
    pure promise.result?)
  unless abandoned.get == none do throw <| .userError "dropped promise did not resolve to none"

def first (env : Environment) (c : Name) (key : Expr) : IO (Environment × Expr × Expr × Level) := do
  calls.set 0
  escapedPromise.set (some (← IO.Promise.new))
  let opts := maxRecDepth.set {} 123
  let env := ext.setState env 7
  let env ← env.enableRealizationsForConst opts c
  let env := ext.setState env 9
  let act : MetaM (Expr × Level) := do
    let _ ← mkFreshExprMVar (mkSort .zero)
    withLocalDeclD `caller (mkSort .zero) fun _ => do
      let size := (← getMCtx).decls.toList.length
      let r ← realizeValue c { expr := key : Key } action
      let some escaped ← escapedExpr.get | throwError "realization lost its IO effect"
      check (escaped.mvarId!.name != .anonymous) "realization lost its escaped expression"
      let cell ← realizeValue c { expr := key, salt := 4 : Key } (return { ref := ← IO.mkRef (mkSort .zero) : ExprCell })
      cell.ref.set key
      check (!(← getEnv).contains `RealizeTests.discarded) "realization leaked a declaration"
      check (r.value == 7 && r.depth == 123 && r.fresh) "wrong declaration-time realization context"
      check ((ext.getState (← getEnv)) == 9 && (← getMCtx).decls.toList.length == size) "realization modified caller state"
      let r' ← withOptions (maxRecDepth.set · 456) do
        modifyEnv (ext.setState · 99)
        realizeValue c { expr := key : Key } action
      check (r'.expr == r.expr && r'.level == r.level && (← calls.get) == 1) "realization cache missed"
      let nested ← realizeValue c { expr := key, salt := 1 : Key } do
        modifyEnv (ext.setState · 111)
        let _ ← mkFreshExprMVar (mkSort .zero)
        let value ← realizeValue c { expr := key, salt := 2 : Key } do
          check ((← getMCtx).decls.isEmpty && (← getLCtx).isEmpty) "nested realization inherited context"
          return ext.getState (← getEnv)
        check (ext.getState (← getEnv) == 111) "nested realization changed parent environment"
        return value
      check (nested == 7) "nested realization missed declaration-time state"
      let errors ← IO.mkRef 0
      for _ in [0:2] do
        let failed ← observing <| realizeValue c { expr := key, salt := 3 : Key } (do
          errors.modify (· + 1)
          throwError "cached realization failure" : MetaM Nat)
        check (match failed with | .error _ => true | .ok _ => false) "realization lost its exception"
      check ((← errors.get) == 1) "exception was not cached"
      return (r.expr, r.level)
  let ((expr, level), state) ← act.run'.toIO { fileName := "<realization-test>", fileMap := default } { env }
  return (state.env, key, expr, level)

def second (env : Environment) (c : Name) (key expr : Expr) (level : Level) : IO Unit := do
  let act : MetaM Unit := do
    let some escaped ← escapedExpr.get | throwError "realization lost its IO effect after reset"
    check (escaped.mvarId!.name != .anonymous) "escaped expression did not survive reset"
    let some promise ← escapedPromise.get | throwError "lost escaped promise"
    check (promise.result!.get.mvarId!.name != .anonymous) "promise result did not survive reset"
    let r ← realizeValue c { expr := key : Key } action
    let cell ← realizeValue c { expr := key, salt := 4 : Key } (return { ref := ← IO.mkRef (mkSort .zero) : ExprCell })
    check ((← cell.ref.get) == key) "cached mutable value lost its expression"
    check (r.value == 7 && r.depth == 123 && r.fresh) "saved realization context changed"
    check (r.expr == expr && r.level == level && (← calls.get) == 1) "cached variables did not survive declaration reset"
    let late ← instantiateMVars (← mkFreshExprMVar (mkSort .zero))
    lateName.set late.mvarId!.name
    cell.ref.set late
  discard <| act.run'.toIO { fileName := "<realization-test>", fileMap := default } { env }

def third (env : Environment) (c : Name) (key : Expr) : IO Unit := do
  let act : MetaM Unit := do
    let cell ← realizeValue c { expr := key, salt := 4 : Key } (return { ref := ← IO.mkRef (mkSort .zero) : ExprCell })
    check ((← cell.ref.get).mvarId!.name == (← lateName.get)) "late write to a cached reference did not survive reset"
  discard <| act.run'.toIO { fileName := "<realization-test>", fileMap := default } { env }

def imported (env : Environment) (c : Name) : IO Unit := do
  calls.set 0
  let env := ext.setState env 55
  let act : MetaM Unit := do
    check ((← getEnv).areRealizationsEnabledForConst c) "imported realizations are disabled"
    let r ← realizeValue c { expr := mkConst c : Key } action
    check (r.value == 0 && r.depth == 321 && r.fresh) "wrong post-import realization context"
    check (ext.getState (← getEnv) == 55) "imported realization modified caller state"
    discard <| realizeValue c { expr := mkConst c : Key } action
    check ((← calls.get) == 1) "imported realization cache missed"
  discard <| act.run'.toIO { fileName := "<realization-test>", fileMap := default } { env }

def importedBranch (env : Environment) : IO Unit := do
  let some imported := env.importEnv? | throw <| .userError "missing import environment"
  let act : MetaM Environment := do
    addDecl (.defnDecl { name := `RealizeTests.branch, levelParams := [], type := mkSort (.succ .zero), value := mkSort .zero, hints := .opaque, safety := .safe })
    check ((← getEnv).contains `RealizeTests.branch) "branch lost its added constant"
    check (!(← getEnv).isImportedConst `RealizeTests.branch) "new constant is classified as imported"
    return ← getEnv
  let (branch, _) ← act.run'.toIO { fileName := "<realization-test>", fileMap := default } { env := imported }
  unless branch.contains `RealizeTests.branch do throw <| .userError "saved branch lost its constant"
  unless !(env.contains `RealizeTests.branch) && !(imported.contains `RealizeTests.branch) do
    throw <| .userError "branch changed its parent environment"

end Leap.RealizeTests
