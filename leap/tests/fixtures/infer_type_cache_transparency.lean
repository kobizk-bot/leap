import Lean

open Lean Meta

def T := Nat → Nat
def x : T := fun n => n + 1

-- Inferred while `T` unfolds.
def n1 : Nat := x 1

attribute [irreducible] T

-- `check` infers at transparency `all`, where `T` unfolds.
run_meta do
  Meta.check (.app (mkConst ``x) (mkNatLit 1))

-- `inferType` at `default` reuses neither type: `T` does not unfold.
/--
error: function expected
  x 1
-/
#guard_msgs in
run_meta do
  let _ ← Meta.inferType (.app (mkConst ``x) (mkNatLit 1))
