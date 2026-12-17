module
import all CompPoly.Bivariate.Bytes
import Lean.Elab.Command
public meta import Lean.Elab.Command
public section

set_option compiler.postponeCompile false in
def compilerFixtureImporter (x : Nat) : Nat := compilerFixtureProducer x

/-- info: 24 -/
#guard_msgs in
#eval compilerFixtureImporter 8

@[noinline] def compilerFixtureLocal (x : Nat) : Nat := x + 3

/-- info: evaluated both deferred definitions -/
#guard_msgs in
run_cmd do
  let imported ← unsafe Lean.evalConst (Nat → Nat) `compilerFixtureDirect (checkMeta := false)
  let localFn ← unsafe Lean.evalConst (Nat → Nat) `compilerFixtureLocal (checkMeta := false)
  unless imported 8 == 13 && localFn 8 == 11 do
    throwError "unexpected deferred evaluation result"
  Lean.logInfo "evaluated both deferred definitions"

@[noinline] def compilerFixtureEvaluated (x : Nat) : Nat := x + 7

/-- info: 15 -/
#guard_msgs in
#eval compilerFixtureEvaluated 8

run_cmd Lean.Elab.Command.liftCoreM do
  let decl := Lean.Declaration.defnDecl {
    name := `compilerFixtureUnusedLean
    levelParams := []
    type := Lean.mkConst ``Nat
    value := Lean.mkNatLit 42
    hints := .abbrev
    safety := .safe
  }
  Lean.addDecl decl
  Lean.compileDecl decl

#check compilerFixtureUnusedLean
