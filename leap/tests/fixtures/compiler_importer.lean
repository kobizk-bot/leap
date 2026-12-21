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

private def withOffset (flag : Bool) (n : Nat) : Nat → Nat :=
  fun k => compilerFixtureChoice flag k + n

#guard withOffset true 7 11 == 22

/-- info: 16 -/
#guard_msgs in
#eval withOffset false 6 11

/-- info: 19 -/
#guard_msgs in
#eval withOffset true 4 11

run_cmd do
  let f ← unsafe Lean.evalConst (Bool → Nat → Nat → Nat) ``withOffset (checkMeta := false)
  let g := f true 7
  let h := f false 2
  unless g 11 == 22 && h 11 == 12 && g 5 == 16 do
    throwError "incorrect captured function"
