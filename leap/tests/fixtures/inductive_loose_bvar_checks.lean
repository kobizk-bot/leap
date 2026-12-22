import Lean

/-! `addDecl` of an inductive declaration refuses a type or constructor with loose bound variables before any other
check but the metavariable and free-variable ones, whatever its parameter count, as Lean 4.37's
`environment::add_inductive` does. -/

open Lean

def tryAdd (tag : String) (n : Nat) (types : List InductiveType) : CoreM Unit := do
  match (← getEnv).addDeclCore 0 0 (.inductDecl [] n types false) none with
  | .ok _ => IO.println s!"{tag}: accepted"
  | .error e => IO.println s!"{tag}: {(← (e.toMessageData {}).toString).replace " \n" "\n"}"

def ty (name : Name) (ctors : List (Name × Expr)) : InductiveType :=
  { name, type := mkSort 1, ctors := ctors.map fun (n, t) => { name := n, type := t } }

/-- info: looseCtor: (kernel) type checker does not support loose bound variables, replace them with free variables before invoking it -/
#guard_msgs in
#eval tryAdd "looseCtor" 0 [ty `A [(`A.mk, mkBVar 3)]]

/-- info: looseTypeFvarCtor: (kernel) type checker does not support loose bound variables, replace them with free variables before invoking it -/
#guard_msgs in
#eval tryAdd "looseTypeFvarCtor" 0 [{ name := `A, type := mkBVar 0, ctors := [{ name := `A.mk, type := mkFVar ⟨`f⟩ }] }]
