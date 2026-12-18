import Lean

/-! `addDecl` of an inductive declaration checks each type and then its constructors for metavariables, free variables
and `_nested` names before any other check, whatever its parameter count, as stock's `environment::add_inductive`
does. -/

open Lean

def tryAdd (tag : String) (n : Nat) (types : List InductiveType) : CoreM Unit := do
  match (← getEnv).addDeclCore 0 0 (.inductDecl [] n types false) none with
  | .ok _ => IO.println s!"{tag}: accepted"
  | .error e => IO.println s!"{tag}: {(← (e.toMessageData {}).toString).replace " \n" "\n"}"

def ty (name : Name) (ctors : List (Name × Expr)) : InductiveType :=
  { name, type := mkSort 1, ctors := ctors.map fun (n, t) => { name := n, type := t } }

/-- info: mvarType: (kernel) declaration has metavariables 'A' -/
#guard_msgs in
#eval tryAdd "mvarType" 0 [{ name := `A, type := mkMVar ⟨`m⟩, ctors := [] }]

/-- info: levelMVarType: (kernel) declaration has metavariables 'A' -/
#guard_msgs in
#eval tryAdd "levelMVarType" 0 [{ name := `A, type := mkSort (.mvar ⟨`u⟩), ctors := [] }]

/--
info: fvarType: (kernel) declaration has free variables 'A', expression:
  f
-/
#guard_msgs in
#eval tryAdd "fvarType" 0 [{ name := `A, type := mkFVar ⟨`f⟩, ctors := [] }]

/-- info: mvarCtor: (kernel) declaration has metavariables 'A.mk' -/
#guard_msgs in
#eval tryAdd "mvarCtor" 0 [ty `A [(`A.mk, mkMVar ⟨`m⟩)]]

/--
info: fvarCtor: (kernel) declaration has free variables 'A.mk', expression:
  f
-/
#guard_msgs in
#eval tryAdd "fvarCtor" 0 [ty `A [(`A.mk, mkFVar ⟨`f⟩)]]

/-- info: mvarAndFvar: (kernel) declaration has metavariables 'A.mk' -/
#guard_msgs in
#eval tryAdd "mvarAndFvar" 0 [ty `A [(`A.mk, mkApp (mkFVar ⟨`f⟩) (mkMVar ⟨`m⟩))]]

/--
info: fvarTypeMvarCtor: (kernel) declaration has free variables 'A', expression:
  g
-/
#guard_msgs in
#eval tryAdd "fvarTypeMvarCtor" 0 [{ name := `A, type := mkFVar ⟨`g⟩, ctors := [{ name := `A.mk, type := mkMVar ⟨`m⟩ }] }]

/-- info: secondTypeMvar: (kernel) declaration has metavariables 'B' -/
#guard_msgs in
#eval tryAdd "secondTypeMvar" 0 [ty `A [(`A.mk, mkConst `A)], { name := `B, type := mkMVar ⟨`m⟩, ctors := [] }]

/--
info: ctorFvarSecondTypeMvar: (kernel) declaration has free variables 'A.mk', expression:
  f
-/
#guard_msgs in
#eval tryAdd "ctorFvarSecondTypeMvar" 0 [ty `A [(`A.mk, mkFVar ⟨`f⟩)], { name := `B, type := mkMVar ⟨`m⟩, ctors := [] }]

/-- info: nestedThenFvar: (kernel) invalid declaration 'A.mk', it uses the reserved prefix '_nested' -/
#guard_msgs in
#eval tryAdd "nestedThenFvar" 0 [ty `A [(`A.mk, mkConst `_nested.Foo_1), (`A.mk2, mkFVar ⟨`f⟩)]]

/--
info: fvarAfterOcc: (kernel) declaration has free variables 'A.mk', expression:
  Type → A f
-/
#guard_msgs in
#eval tryAdd "fvarAfterOcc" 1 [{ name := `A, type := .forallE `x (mkSort 1) (mkSort 1) .default, ctors := [{ name := `A.mk, type := .forallE `x (mkSort 1) (.app (mkConst `A) (mkFVar ⟨`f⟩)) .default }] }]

/-- info: badOccThenMvarCtor2: (kernel) declaration has metavariables 'A.mk2' -/
#guard_msgs in
#eval tryAdd "badOccThenMvarCtor2" 1 [{ name := `A, type := .forallE `x (mkSort 1) (mkSort 1) .default, ctors := [{ name := `A.mk, type := mkConst `A }, { name := `A.mk2, type := mkMVar ⟨`m⟩ }] }]

/-- info: nestedProj: (kernel) invalid declaration 'A.mk', it uses the reserved prefix '_nested' -/
#guard_msgs in
#eval tryAdd "nestedProj" 0 [ty `A [(`A.mk, .proj `_nested.Foo_1 0 (mkSort 0))]]

/-- info: wideMvarCtor: (kernel) declaration has metavariables 'A.mk' -/
#guard_msgs in
#eval tryAdd "wideMvarCtor" 4294967296 [ty `A [(`A.mk, mkMVar ⟨`m⟩)]]

/--
info: wideFvarType: (kernel) declaration has free variables 'A', expression:
  g
-/
#guard_msgs in
#eval tryAdd "wideFvarType" 4294967296 [{ name := `A, type := mkFVar ⟨`g⟩, ctors := [] }]

/-- info: wideNested: (kernel) invalid declaration 'A.mk', it uses the reserved prefix '_nested' -/
#guard_msgs in
#eval tryAdd "wideNested" 4294967296 [ty `A [(`A.mk, mkConst `_nested.Foo_1)]]

/-- info: control: accepted -/
#guard_msgs in
#eval tryAdd "control" 0 [ty `A [(`A.mk, mkConst `A)]]

/-- info: addDecl mvar: (kernel) declaration has metavariables 'C.mk' -/
#guard_msgs in
#eval show CoreM Unit from withoutModifyingEnv do
  try addDecl (.inductDecl [] 0 [ty `C [(`C.mk, mkMVar ⟨`m⟩)]] false)
  catch e => IO.println s!"addDecl mvar: {← e.toMessageData.toString}"

/--
info: addDecl fvar: (kernel) declaration has free variables 'C.mk', expression:
  f
-/
#guard_msgs in
#eval show CoreM Unit from withoutModifyingEnv do
  try addDecl (.inductDecl [] 0 [ty `C [(`C.mk, mkFVar ⟨`f⟩)]] false)
  catch e => IO.println s!"addDecl fvar: {(← e.toMessageData.toString).replace " \n" "\n"}"

/-- info: addDecl nested: (kernel) invalid declaration 'C.mk', it uses the reserved prefix '_nested' -/
#guard_msgs in
#eval show CoreM Unit from withoutModifyingEnv do
  try addDecl (.inductDecl [] 0 [ty `C [(`C.mk, mkConst `_nested.Foo_1)]] false)
  catch e => IO.println s!"addDecl nested: {← e.toMessageData.toString}"

/-- info: addDecl wide mvar: (kernel) declaration has metavariables 'C.mk' -/
#guard_msgs in
#eval show CoreM Unit from withoutModifyingEnv do
  try addDecl (.inductDecl [] 4294967296 [ty `C [(`C.mk, mkMVar ⟨`m⟩)]] false)
  catch e => IO.println s!"addDecl wide mvar: {← e.toMessageData.toString}"
