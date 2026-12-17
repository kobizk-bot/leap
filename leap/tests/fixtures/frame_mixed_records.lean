module
public meta import Lean.Elab.Command
public section

open Lean Elab Command Meta

set_option warn.classDefReducibility false
set_option hygiene false

/-! Lean code that adds an extension entry and then runs native work that adds another entry to the same
extension, in one frame: an instance, a class and a matcher. Each frame's entries are the module's, each once, in
the order they were made. -/

class MixedFoo (α : Type) where
  val : Nat

def mixedFooNat : MixedFoo Nat := ⟨1⟩

run_cmd do
  liftTermElabM <| addInstance ``mixedFooNat .global 1000
  elabCommand (← `(instance mixedFooBool : MixedFoo Bool := ⟨2⟩))

example : MixedFoo Nat := inferInstance
example : MixedFoo Bool := inferInstance

/-- info: [mixedFooBool, mixedFooNat] -/
#guard_msgs in
run_cmd do
  let es := (instanceExtension.ext.getState (← getEnv)).newEntries
  let names := es.filterMap fun
    | .global e => e.globalName?.filter (·.toString.startsWith "mixedFoo")
    | .scoped _ e => e.globalName?.filter (·.toString.startsWith "mixedFoo")
  logInfo m!"{names}"

structure MixedBar (α : Type) where
  val : Nat

run_cmd do
  match addClass (← getEnv) ``MixedBar with
  | .ok env => setEnv env
  | .error e => throwError e
  elabCommand (← `(class MixedBaz (α : Type) where val : Nat))

instance : MixedBar Nat := ⟨1⟩
instance : MixedBaz Nat := ⟨1⟩

/-- info: [MixedBaz, MixedBar] -/
#guard_msgs in
run_cmd do
  let names := (classExtension.getEntries (← getEnv)).filterMap fun e =>
    if e.name.toString.startsWith "MixedBa" then some e.name else none
  logInfo m!"{names}"

def mixedPick : Nat → Nat
  | 0 => 1
  | _ => 2

run_cmd do
  let some info ← getMatcherInfo? ``mixedPick.match_1 | throwError "no matcher"
  let c ← getConstInfoDefn ``mixedPick.match_1
  liftCoreM <| addDecl <| .defnDecl { c with name := `mixedPickCopy.match_1 }
  Match.addMatcherInfo `mixedPickCopy.match_1 info
  elabCommand (← `(def mixedPick2 : Nat → Nat
    | 0 => 3
    | _ => 4))

/-- info: [mixedPickCopy.match_1] -/
#guard_msgs in
run_cmd do
  let names := (Match.Extension.extension.getEntries (← getEnv)).filterMap fun e =>
    if e.name.toString.startsWith "mixedPick" then some e.name else none
  logInfo m!"{names}"

/-- info: [mixedPickCopy.match_1] -/
#guard_msgs in
run_cmd do
  let mut names := #[]
  for n in [`mixedPick.match_1, `mixedPickCopy.match_1, `mixedPick2.match_1] do
    if (← getMatcherInfo? n).isSome then names := names.push n
  logInfo m!"{names}"


/--
info: fun s =>
  match s with
  | "a" => "b"
  | x => "c" : String → String
-/
#guard_msgs in
#check fun (s : String) => match s with
  | "a" => "b"
  | _ => "c"

/-! Instances of equal priority are tried newest first: the instance native work declares after the one Lean code
registers is the one found. -/

class MixedPick (α : Type) where
  v : Nat

def mixedPickA : MixedPick Nat := ⟨1⟩

run_cmd do
  liftTermElabM <| addInstance ``mixedPickA .global 1000
  elabCommand (← `(instance mixedPickB : MixedPick Nat := ⟨2⟩))

example : (inferInstance : MixedPick Nat).v = 2 := rfl

/-- info: 2 -/
#guard_msgs in
run_cmd do
  let v ← liftTermElabM do
    let inst ← synthInstance (mkApp (mkConst ``MixedPick) (mkConst ``Nat))
    whnf (mkApp2 (mkConst ``MixedPick.v) (mkConst ``Nat) inst)
  logInfo m!"{v}"
