module
public meta import Lean.Elab.Command
public section

open Lean Meta Elab Command

/-! Lean's environments are values. Lean code that replays the module's inductive type into the kernel environment right after import (`Environment.importEnv?`), as Lean's `Kernel.Environment.replay` does (Lean's test issue12819), gets an environment with the type, constructor and recursors equal to the module's, the nested inductive's auxiliary recursor included; a definition added there is that environment's, and the environment after import and the module's environment stay as they were. An inductive type Lean code adds, drops with its environment and adds again is the type of the name, its recursor included; its nested auxiliary recursor is the kernel environment's alone, as for any inductive type `addDecl` adds. -/

inductive Nested where
  | c : List Nested → Nested

meta def sameConstant : Option ConstantInfo → Option ConstantInfo → Bool
  | some (.inductInfo a), some (.inductInfo b) => a == b
  | some (.ctorInfo a), some (.ctorInfo b) => a == b
  | some (.recInfo a), some (.recInfo b) => a == b
  | _, _ => false

run_meta do
  let env ← getEnv
  let some importEnv := env.importEnv? | throwError "no environment after import"
  let some (.inductInfo i) := env.find? ``Nested | throwError "no inductive type Nested"
  let some c := env.find? ``Nested.c | throwError "no constructor Nested.c"
  let types : List InductiveType := [{ name := ``Nested, type := i.type, ctors := [{ name := ``Nested.c, type := c.type }] }]
  let .ok replayed := importEnv.toKernelEnv.addDeclCore 0 0 (.inductDecl i.levelParams i.numParams types false) none
    | throwError "the environment after import refused the module's inductive type"
  unless [``Nested, ``Nested.c, ``Nested.rec, ``Nested.rec_1].all fun n => sameConstant (replayed.find? n) (env.find? n) do
    throwError "the replayed constants are not the module's"
  if (importEnv.find? ``Nested).isSome || (importEnv.toKernelEnv.find? ``Nested.rec_1).isSome then
    throwError "the environment after import has the module's constants"
  let value := mkApp (mkConst ``Nested.c) (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Nested))
  let decl : Declaration := .defnDecl { name := `replayedOnly, levelParams := [], type := mkConst ``Nested, value, hints := .opaque, safety := .safe }
  let .ok replayed' := replayed.addDeclCore 0 0 decl none | throwError "the replayed environment refused a definition"
  unless (replayed'.find? `replayedOnly).isSome && (replayed'.find? ``Nested.rec_1).isSome do
    throwError "the replayed environment lacks its definition"
  if (replayed.find? `replayedOnly).isSome || (← getEnv).contains `replayedOnly then
    throwError "a definition added to the replayed environment is not its own"

meta def addReadded : CoreM Unit := withOptions (Elab.async.set · false) do
  let type := mkConst `Readded
  let ctor := mkForall `xs .default (mkApp (mkConst ``List [Level.zero]) type) type
  let decl : Declaration := .inductDecl [] 0 [{ name := `Readded, type := mkSort Level.one, ctors := [{ name := `Readded.mk, type := ctor }] }] false
  let env ← getEnv
  addDecl decl
  setEnv env
  addDecl decl

run_meta addReadded

noncomputable def readdedEmpty : Readded := Readded.mk []
#check @Readded.rec

run_meta do
  let env ← getEnv
  unless env.contains `Readded.rec && !env.contains `Readded.rec_1 && (env.toKernelEnv.find? `Readded.rec_1).isSome do
    throwError "the readded type's auxiliary recursor is not the kernel environment's alone"
